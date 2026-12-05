module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CayleyModel
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hyperbolic Barycenter on `ℍⁿ`

Geometric and measure-theoretic foundations of the Besson–Courtois–Gallot (1995) barycenter on real
hyperbolic space `ℍⁿ` (`TauCeti.hyperboloid V` and `TauCeti.UpperHalfSpace E`):

1. **Hyperboloid tangent inner product, pure boosts, and Busemann functions**:
   `TauCeti.HyperboloidTangent`, `TauCeti.lorentzPureBoost`, `TauCeti.busemann`,
   `TauCeti.busemannGrad`, `TauCeti.hypGeodesic`, and exact geodesic derivatives.
2. **Barycenter of boundary probability measures**: `TauCeti.HasNoHeavyAtom`,
   `TauCeti.barycenterPotential`, coercivity via Fatou's lemma, strict geodesic convexity,
   existence and uniqueness (`TauCeti.existsUnique_barycenter`), `TauCeti.barycenter`,
   `O⁺(V)`-equivariance (`TauCeti.barycenter_map_smul`), and the upper-half-space height bound
   `TauCeti.measure_stereoToSphere_closedBall_ge_of_barycenter`.

Visual measures, the BCG natural map, smoothness (`C^∞`), and the sharp BCG Jacobian inequality
are developed in `BarycenterDerivative.lean` and `BarycenterInequality.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace TauCeti

/-! ### 1. Hyperboloid tangent inner product, pure boosts, and Busemann functions -/

section HyperboloidGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem continuous_smul_sphere_const (g : OrthochronousLorentz V) :
    Continuous (fun θ : Metric.sphere (0 : V) 1 ↦ g • θ) :=
  OrthochronousLorentz.continuous_smul_sphere.comp (continuous_const.prodMk continuous_id)

theorem mem_tangent_of_lorentzForm_eq_zero {p : hyperboloid V} {v : ℝ × V}
    (h : lorentzForm (p : ℝ × V) v = 0) : v ∈ Hyperboloid.tangent p :=
  (Hyperboloid.mem_tangent p v).mpr (by rw [lorentzForm_apply] at h; linarith)

/-- The tangent space `T_p ℍⁿ` as a real inner product space under `lorentzForm`. -/
@[ext]
structure HyperboloidTangent (p : hyperboloid V) where
  /-- Underlying vector in `Hyperboloid.tangent p`. -/
  val : Hyperboloid.tangent p

namespace HyperboloidTangent

variable {p : hyperboloid V}

instance : Zero (HyperboloidTangent p) := ⟨⟨0⟩⟩

instance : Add (HyperboloidTangent p) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

instance : Neg (HyperboloidTangent p) := ⟨fun u ↦ ⟨-u.val⟩⟩

instance : Sub (HyperboloidTangent p) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

instance : SMul ℝ (HyperboloidTangent p) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

instance : AddCommGroup (HyperboloidTangent p) where
  add_assoc u v w := by ext1; exact add_assoc u.val v.val w.val
  zero_add u := by ext1; exact zero_add u.val
  add_zero u := by ext1; exact add_zero u.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext1; exact neg_add_cancel u.val
  add_comm u v := by ext1; exact add_comm u.val v.val
  sub_eq_add_neg u v := by ext1; exact sub_eq_add_neg u.val v.val

instance : Module ℝ (HyperboloidTangent p) where
  one_smul u := by ext1; exact one_smul ℝ u.val
  mul_smul c d u := by ext1; exact mul_smul c d u.val
  smul_zero c := by ext1; exact smul_zero c
  smul_add c u v := by ext1; exact smul_add c u.val v.val
  add_smul c d u := by ext1; exact add_smul c d u.val
  zero_smul u := by ext1; exact zero_smul ℝ u.val

variable (p) in
/-- `InnerProductSpace.Core` on `HyperboloidTangent p` given by `lorentzForm`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℝ (HyperboloidTangent p) where
  inner u v := lorentzForm (u.val : ℝ × V) (v.val : ℝ × V)
  conj_inner_symm u v := by simp only [starRingEnd_apply, star_trivial]; exact lorentzForm_comm _ _
  re_inner_nonneg u := by
    by_cases hu : u.val = 0
    · simp [hu]
    · exact (Hyperboloid.lorentzForm_self_pos p u.val hu).le
  add_left u v w := by
    change lorentzForm ((u.val : ℝ × V) + (v.val : ℝ × V)) (w.val : ℝ × V) = _; simp
  smul_left u v r := by
    change lorentzForm (r • (u.val : ℝ × V)) (v.val : ℝ × V) = _; simp
  definite u hu := by
    ext1; by_contra hne; exact (Hyperboloid.lorentzForm_self_pos p u.val hne).ne' hu

instance : NormedAddCommGroup (HyperboloidTangent p) := (core p).toNormedAddCommGroup

instance : InnerProductSpace ℝ (HyperboloidTangent p) := InnerProductSpace.ofCore (core p).toCore

theorem inner_def (u v : HyperboloidTangent p) :
    ⟪u, v⟫_ℝ = lorentzForm (u.val : ℝ × V) (v.val : ℝ × V) := rfl

theorem norm_sq_eq (u : HyperboloidTangent p) :
    ‖u‖ ^ 2 = lorentzForm (u.val : ℝ × V) (u.val : ℝ × V) := by
  rw [← real_inner_self_eq_norm_sq, inner_def]

variable (p) in
/-- Spatial projection identifies `HyperboloidTangent p` linearly with `V`. -/
def toModelEquiv : HyperboloidTangent p ≃ₗ[ℝ] V where
  toFun u := Hyperboloid.tangentEquiv p u.val
  invFun v := ⟨(Hyperboloid.tangentEquiv p).symm v⟩
  left_inv u := by ext1; exact (Hyperboloid.tangentEquiv p).symm_apply_apply u.val
  right_inv v := (Hyperboloid.tangentEquiv p).apply_symm_apply v
  map_add' u v := map_add (Hyperboloid.tangentEquiv p) u.val v.val
  map_smul' c u := map_smul (Hyperboloid.tangentEquiv p) c u.val

@[simp] theorem toModelEquiv_apply (u : HyperboloidTangent p) :
    toModelEquiv p u = (u.val : ℝ × V).2 := Hyperboloid.tangentEquiv_apply p u.val

@[simp] theorem val_toModelEquiv_symm (v : V) :
    ((toModelEquiv p).symm v).val = (Hyperboloid.tangentEquiv p).symm v := rfl

instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (HyperboloidTangent p) :=
  (toModelEquiv p).symm.finiteDimensional

theorem finrank_eq (p : hyperboloid V) :
    Module.finrank ℝ (HyperboloidTangent p) = Module.finrank ℝ V := (toModelEquiv p).finrank_eq

/-- Cast linear isometry equivalence along an equality `p = q` of basepoints. -/
def cast {p q : hyperboloid V} (h : p = q) :
    HyperboloidTangent p ≃ₗᵢ[ℝ] HyperboloidTangent q where
  toFun u := ⟨⟨u.val.1, h ▸ u.val.2⟩⟩
  invFun w := ⟨⟨w.val.1, h.symm ▸ w.val.2⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' _ := by subst h; rfl

@[simp] theorem coe_cast {p q : hyperboloid V} (h : p = q) (u : HyperboloidTangent p) :
    ((cast h u).val : ℝ × V) = (u.val : ℝ × V) := rfl

/-- Induced linear isometry equivalence on tangent spaces for `g : OrthochronousLorentz V`. -/
def lorentzMap (g : OrthochronousLorentz V) (p : hyperboloid V) :
    HyperboloidTangent p ≃ₗᵢ[ℝ] HyperboloidTangent (g • p) where
  toFun u := ⟨⟨g (u.val : ℝ × V), mem_tangent_of_lorentzForm_eq_zero <| by
    rw [OrthochronousLorentz.coe_smul_hyperboloid, g.lorentzForm_map]
    exact Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p u.val.property⟩⟩
  invFun w := ⟨⟨g⁻¹ (w.val : ℝ × V), mem_tangent_of_lorentzForm_eq_zero <| by
    have hp : (p : ℝ × V) = g⁻¹ (g (p : ℝ × V)) := (g.inv_apply_apply _).symm
    rw [hp, g⁻¹.lorentzForm_map]
    exact Hyperboloid.lorentzForm_eq_zero_of_mem_tangent (g • p) w.val.property⟩⟩
  left_inv u := by ext1; apply Subtype.ext; exact g.inv_apply_apply _
  right_inv w := by ext1; apply Subtype.ext; exact g.apply_inv_apply _
  map_add' _ _ := by ext1; apply Subtype.ext; exact map_add g.toCLM _ _
  map_smul' _ _ := by ext1; apply Subtype.ext; exact map_smul g.toCLM _ _
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [norm_sq_eq, norm_sq_eq]; exact g.lorentzForm_map _ _)

@[simp] theorem coe_lorentzMap (g : OrthochronousLorentz V) (p : hyperboloid V)
    (u : HyperboloidTangent p) : ((lorentzMap g p u).val : ℝ × V) = g (u.val : ℝ × V) := rfl

end HyperboloidTangent

variable (V) in
/-- The standard basepoint `(1, 0)` on `hyperboloid V`. -/
def hyperboloidBasePoint : hyperboloid V :=
  ⟨(1, 0), mem_hyperboloid.mpr ⟨zero_lt_one, by
    have h := lorentzForm_self ((1 : ℝ), (0 : V)); simp [lorentzForm_apply] at h; exact h.symm⟩⟩

@[simp] theorem coe_hyperboloidBasePoint : (hyperboloidBasePoint V : ℝ × V) = (1, 0) := rfl

private theorem cosh_dist_basePoint (p : hyperboloid V) :
    Real.cosh (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p) = (p : ℝ × V).1 := by
  rw [Hyperboloid.cosh_hyperboloidDist]; simp [lorentzForm_apply]

private theorem sinh_dist_basePoint (p : hyperboloid V) :
    Real.sinh (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p) = ‖(p : ℝ × V).2‖ := by
  have hcs := Real.cosh_sq_sub_sinh_sq (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p)
  rw [cosh_dist_basePoint p] at hcs
  exact (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (Hyperboloid.hyperboloidDist_nonneg _ _))
    (norm_nonneg _)).mp (by linarith [Hyperboloid.time_sq p])

/-- Spatial reflection `(p₀, p') ↦ (p₀, -p')` on `hyperboloid V`. -/
def hyperboloidSpatialNeg (p : hyperboloid V) : hyperboloid V :=
  ⟨((p : ℝ × V).1, -(p : ℝ × V).2), mem_hyperboloid.mpr ⟨Hyperboloid.time_pos p, by
    have h1 := lorentzForm_self ((p : ℝ × V).1, -(p : ℝ × V).2)
    have h2 := Hyperboloid.lorentzForm_self_eq_neg_one p
    rw [lorentzForm_apply, inner_neg_left, inner_neg_right, neg_neg] at h1
    rw [lorentzForm_apply] at h2; linarith⟩⟩

/-- Continuous linear map underlying the pure Lorentz boost sending `(1, 0)` to `p`. -/
def lorentzPureBoostCLM (p : hyperboloid V) : (ℝ × V) →L[ℝ] (ℝ × V) :=
  ((p : ℝ × V).1 • ContinuousLinearMap.fst ℝ ℝ V +
    (innerSL ℝ (p : ℝ × V).2).comp (ContinuousLinearMap.snd ℝ ℝ V)).prod
    (ContinuousLinearMap.snd ℝ ℝ V +
      ((((p : ℝ × V).1 + 1)⁻¹ • (innerSL ℝ (p : ℝ × V).2).comp (ContinuousLinearMap.snd ℝ ℝ V)) +
        ContinuousLinearMap.fst ℝ ℝ V).smulRight (p : ℝ × V).2)

theorem lorentzPureBoostCLM_apply (p : hyperboloid V) (v : ℝ × V) :
    lorentzPureBoostCLM p v =
      ((p : ℝ × V).1 * v.1 + ⟪(p : ℝ × V).2, v.2⟫_ℝ,
        v.2 + (((p : ℝ × V).1 + 1)⁻¹ * ⟪(p : ℝ × V).2, v.2⟫_ℝ + v.1) • (p : ℝ × V).2) := by
  simp [lorentzPureBoostCLM]

theorem lorentzPureBoostCLM_lorentzForm_diag (p : hyperboloid V) (v : ℝ × V) :
    lorentzForm (lorentzPureBoostCLM p v) (lorentzPureBoostCLM p v) = lorentzForm v v := by
  set p₀ := (p : ℝ × V).1; set p' := (p : ℝ × V).2
  have hp1_ne : p₀ + 1 ≠ 0 := by linarith [Hyperboloid.time_pos p]
  have hp_sq : ‖p'‖ ^ 2 = p₀ ^ 2 - 1 := by linarith [Hyperboloid.time_sq p]
  set α : ℝ := (p₀ + 1)⁻¹ * ⟪p', v.2⟫_ℝ + v.1
  rw [lorentzPureBoostCLM_apply, lorentzForm_apply, lorentzForm_apply]
  have hnorm : ⟪v.2 + α • p', v.2 + α • p'⟫_ℝ =
      ⟪v.2, v.2⟫_ℝ + 2 * α * ⟪p', v.2⟫_ℝ + α ^ 2 * ‖p'‖ ^ 2 := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_comm v.2 p', real_inner_self_eq_norm_sq]; ring
  rw [hnorm, hp_sq]; dsimp only [α]; field_simp [hp1_ne]; ring

theorem lorentzPureBoostCLM_comp_neg (p : hyperboloid V) (v : ℝ × V) :
    lorentzPureBoostCLM (hyperboloidSpatialNeg p) (lorentzPureBoostCLM p v) = v := by
  have hp1_ne : (p : ℝ × V).1 + 1 ≠ 0 := by linarith [Hyperboloid.time_pos p]
  have hp_sq : ⟪(p : ℝ × V).2, (p : ℝ × V).2⟫_ℝ = (p : ℝ × V).1 ^ 2 - 1 := by
    rw [real_inner_self_eq_norm_sq]; linarith [Hyperboloid.time_sq p]
  rw [lorentzPureBoostCLM_apply, lorentzPureBoostCLM_apply]; apply Prod.ext
  · change (p : ℝ × V).1 * ((p : ℝ × V).1 * v.1 + ⟪(p : ℝ × V).2, v.2⟫_ℝ) +
      ⟪-(p : ℝ × V).2, v.2 + (((p : ℝ × V).1 + 1)⁻¹ * ⟪(p : ℝ × V).2, v.2⟫_ℝ + v.1) •
        (p : ℝ × V).2⟫_ℝ = v.1
    rw [inner_neg_left, inner_add_right, inner_smul_right, hp_sq]; field_simp [hp1_ne]; ring
  · change v.2 + (((p : ℝ × V).1 + 1)⁻¹ * ⟪(p : ℝ × V).2, v.2⟫_ℝ + v.1) • (p : ℝ × V).2 +
      (((p : ℝ × V).1 + 1)⁻¹ * ⟪-(p : ℝ × V).2, v.2 + (((p : ℝ × V).1 + 1)⁻¹ *
        ⟪(p : ℝ × V).2, v.2⟫_ℝ + v.1) • (p : ℝ × V).2⟫_ℝ +
          ((p : ℝ × V).1 * v.1 + ⟪(p : ℝ × V).2, v.2⟫_ℝ)) • -(p : ℝ × V).2 = v.2
    rw [inner_neg_left, inner_add_right, inner_smul_right, hp_sq, smul_neg, ← sub_eq_add_neg,
      add_sub_assoc, ← sub_smul,
      show (((p : ℝ × V).1 + 1)⁻¹ * ⟪(p : ℝ × V).2, v.2⟫_ℝ + v.1) -
        (((p : ℝ × V).1 + 1)⁻¹ * -(⟪(p : ℝ × V).2, v.2⟫_ℝ +
          (((p : ℝ × V).1 + 1)⁻¹ * ⟪(p : ℝ × V).2, v.2⟫_ℝ + v.1) * ((p : ℝ × V).1 ^ 2 - 1)) +
          ((p : ℝ × V).1 * v.1 + ⟪(p : ℝ × V).2, v.2⟫_ℝ)) = 0 by field_simp [hp1_ne]; ring,
      zero_smul, add_zero]

/-- Explicit pure Lorentz boost in `O⁺(V)` carrying `hyperboloidBasePoint V = (1, 0)` to `p`. -/
def lorentzPureBoost (p : hyperboloid V) : OrthochronousLorentz V where
  toEquiv :=
    { toFun := lorentzPureBoostCLM p
      invFun := lorentzPureBoostCLM (hyperboloidSpatialNeg p)
      left_inv := lorentzPureBoostCLM_comp_neg p
      right_inv := fun v ↦ by
        have hneg : hyperboloidSpatialNeg (hyperboloidSpatialNeg p) = p := by
          apply Subtype.ext; apply Prod.ext <;> simp [hyperboloidSpatialNeg]
        simpa only [hneg] using lorentzPureBoostCLM_comp_neg (hyperboloidSpatialNeg p) v
      map_add' := map_add _
      map_smul' := map_smul _
      continuous_toFun := (lorentzPureBoostCLM p).continuous
      continuous_invFun := (lorentzPureBoostCLM (hyperboloidSpatialNeg p)).continuous }
  lorentzForm_map' := fun u v ↦ by
    have h1 := lorentzPureBoostCLM_lorentzForm_diag p (u + v)
    have h2 := lorentzPureBoostCLM_lorentzForm_diag p u
    have h3 := lorentzPureBoostCLM_lorentzForm_diag p v
    change lorentzForm (lorentzPureBoostCLM p u) (lorentzPureBoostCLM p v) = lorentzForm u v
    rw [map_add] at h1
    simp only [map_add, add_apply, lorentzForm_comm (lorentzPureBoostCLM p v),
      lorentzForm_comm v u] at h1; linarith
  future_pos' := by
    change 0 < (lorentzPureBoostCLM p (1, 0)).1
    rw [lorentzPureBoostCLM_apply]; simpa using Hyperboloid.time_pos p

@[simp] theorem lorentzPureBoost_smul_basePoint (p : hyperboloid V) :
    lorentzPureBoost p • hyperboloidBasePoint V = p := by
  apply Subtype.ext; change lorentzPureBoostCLM p (1, 0) = (p : ℝ × V)
  rw [lorentzPureBoostCLM_apply]; apply Prod.ext <;> simp

/-- For any boundary point `θ ∈ S(V)` and `p ∈ hyperboloid V`, `-⟪p, (1, θ)⟫_L > 0`. -/
theorem neg_lorentzForm_lightlike_pos (θ : Metric.sphere (0 : V) 1) (p : hyperboloid V) :
    0 < -lorentzForm (p : ℝ × V) (1, (θ : V)) := by
  rw [lorentzForm_apply, mul_one, neg_sub]
  have hcs : ⟪(p : ℝ × V).2, (θ : V)⟫_ℝ ≤ ‖(p : ℝ × V).2‖ := by
    simpa [norm_eq_of_mem_sphere θ] using real_inner_le_norm (p : ℝ × V).2 (θ : V)
  nlinarith [Hyperboloid.time_sq p, Hyperboloid.time_pos p, norm_nonneg (p : ℝ × V).2]

/-- The hyperboloid Busemann function `busemann θ p = log (-⟪p, (1, θ)⟫_L)`. -/
def busemann (θ : Metric.sphere (0 : V) 1) (p : hyperboloid V) : ℝ :=
  Real.log (-lorentzForm (p : ℝ × V) (1, (θ : V)))

theorem busemann_def (θ : Metric.sphere (0 : V) 1) (p : hyperboloid V) :
    busemann θ p = Real.log (-lorentzForm (p : ℝ × V) (1, (θ : V))) := rfl

@[simp] theorem busemann_basePoint (θ : Metric.sphere (0 : V) 1) :
    busemann θ (hyperboloidBasePoint V) = 0 := by simp [busemann, lorentzForm_apply]

theorem continuous_busemann :
    Continuous (fun x : Metric.sphere (0 : V) 1 × hyperboloid V ↦ busemann x.1 x.2) :=
  Continuous.log ((lorentzForm (E := V)).continuous₂.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)))).neg
    fun x ↦ (neg_lorentzForm_lightlike_pos x.1 x.2).ne'

/-- Exact `O⁺(V)`-transformation law of the Busemann function. -/
theorem busemann_smul (g : OrthochronousLorentz V) (θ : Metric.sphere (0 : V) 1)
    (p : hyperboloid V) :
    busemann (g • θ) (g • p) = busemann θ p - Real.log (g (1, (θ : V))).1 := by
  unfold busemann
  have ht_pos : 0 < (g (1, (θ : V))).1 := g.lightlike_time_pos θ
  have hform : -lorentzForm ((g • p : hyperboloid V) : ℝ × V)
      (1, ((g • θ : Metric.sphere (0 : V) 1) : V)) =
      ((g (1, (θ : V))).1)⁻¹ * (-lorentzForm (p : ℝ × V) (1, (θ : V))) := by
    rw [OrthochronousLorentz.coe_smul_hyperboloid, g.lightlike_smul_sphere θ, map_smul, smul_eq_mul,
      g.lorentzForm_map]; ring
  rw [hform, Real.log_mul (inv_ne_zero ht_pos.ne') (neg_lorentzForm_lightlike_pos θ p).ne',
    Real.log_inv]; ring

/-- The Busemann function is bounded in absolute value by the distance to `(1, 0)`. -/
theorem abs_busemann_le_hyperboloidDist (θ : Metric.sphere (0 : V) 1) (p : hyperboloid V) :
    |busemann θ p| ≤ Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p := by
  set d := Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p
  have hcs : |⟪(p : ℝ × V).2, (θ : V)⟫_ℝ| ≤ ‖(p : ℝ × V).2‖ := by
    simpa [norm_eq_of_mem_sphere θ] using abs_real_inner_le_norm (p : ℝ × V).2 (θ : V)
  have hval : -lorentzForm (p : ℝ × V) (1, (θ : V)) = Real.cosh d - ⟪(p : ℝ × V).2, (θ : V)⟫_ℝ := by
    rw [lorentzForm_apply, mul_one, neg_sub, cosh_dist_basePoint p]
  have hexp_neg : Real.exp (-d) = Real.cosh d - Real.sinh d := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hexp_pos : Real.exp d = Real.cosh d + Real.sinh d := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hlo : Real.exp (-d) ≤ -lorentzForm (p : ℝ × V) (1, (θ : V)) := by
    rw [hval, hexp_neg, sinh_dist_basePoint p]; linarith [le_abs_self ⟪(p : ℝ × V).2, (θ : V)⟫_ℝ]
  have hhi : -lorentzForm (p : ℝ × V) (1, (θ : V)) ≤ Real.exp d := by
    rw [hval, hexp_pos, sinh_dist_basePoint p]; linarith [neg_abs_le ⟪(p : ℝ × V).2, (θ : V)⟫_ℝ]
  rw [busemann, abs_le]
  exact ⟨by rw [← Real.log_exp (-d)]; exact Real.log_le_log (Real.exp_pos _) hlo,
    by rw [← Real.log_exp d]; exact Real.log_le_log (neg_lorentzForm_lightlike_pos θ p) hhi⟩

/-- The gradient of `busemann θ` at `p`, as an element of `HyperboloidTangent p`. -/
def busemannGrad (θ : Metric.sphere (0 : V) 1) (p : hyperboloid V) : HyperboloidTangent p :=
  ⟨⟨(p : ℝ × V) - (-lorentzForm (p : ℝ × V) (1, (θ : V)))⁻¹ • ((1 : ℝ), (θ : V)),
    mem_tangent_of_lorentzForm_eq_zero <| by
      set a := -lorentzForm (p : ℝ × V) (1, (θ : V))
      have ha : 0 < a := neg_lorentzForm_lightlike_pos θ p
      have hla : lorentzForm (p : ℝ × V) (1, (θ : V)) = -a := by dsimp only [a]; ring
      simp only [map_sub, map_smul, Hyperboloid.lorentzForm_self_eq_neg_one, smul_eq_mul, hla,
        mul_neg, inv_mul_cancel₀ ha.ne', sub_self]⟩⟩

@[simp] theorem coe_busemannGrad (θ : Metric.sphere (0 : V) 1) (p : hyperboloid V) :
    ((busemannGrad θ p).val : ℝ × V) =
      (p : ℝ × V) - (-lorentzForm (p : ℝ × V) (1, (θ : V)))⁻¹ • ((1 : ℝ), (θ : V)) := rfl

theorem coe_busemannGrad_basePoint (θ : Metric.sphere (0 : V) 1) :
    ((busemannGrad θ (hyperboloidBasePoint V)).val : ℝ × V) = (0, -(θ : V)) := by
  apply Prod.ext <;> simp [busemannGrad, lorentzForm_apply]

theorem inner_busemannGrad (θ : Metric.sphere (0 : V) 1) (p : hyperboloid V)
    (u : HyperboloidTangent p) :
    ⟪u, busemannGrad θ p⟫_ℝ =
      -lorentzForm (u.val : ℝ × V) (1, (θ : V)) / (-lorentzForm (p : ℝ × V) (1, (θ : V))) := by
  rw [HyperboloidTangent.inner_def, coe_busemannGrad, map_sub, map_smul, smul_eq_mul]
  have hpu : lorentzForm (u.val : ℝ × V) (p : ℝ × V) = 0 := by
    rw [lorentzForm_comm]; exact Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p u.val.property
  rw [hpu, zero_sub, div_eq_inv_mul]; ring

theorem continuous_coe_busemannGrad (p : hyperboloid V) :
    Continuous (fun θ : Metric.sphere (0 : V) 1 ↦ ((busemannGrad θ p).val : ℝ × V)) := by
  have hden : Continuous (fun θ : Metric.sphere (0 : V) 1 ↦
      -lorentzForm (p : ℝ × V) (1, (θ : V))) :=
    ((lorentzForm (p : ℝ × V)).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).neg
  have heq : (fun θ : Metric.sphere (0 : V) 1 ↦ ((busemannGrad θ p).val : ℝ × V)) =
      fun θ : Metric.sphere (0 : V) 1 ↦
        (p : ℝ × V) - (-lorentzForm (p : ℝ × V) (1, (θ : V)))⁻¹ • ((1 : ℝ), (θ : V)) :=
    funext fun θ ↦ coe_busemannGrad θ p
  rw [heq]
  exact continuous_const.sub ((hden.inv₀ fun θ ↦ (neg_lorentzForm_lightlike_pos θ p).ne').smul
    (continuous_const.prodMk continuous_subtype_val))

theorem continuous_inner_busemannGrad (p : hyperboloid V) (u : HyperboloidTangent p) :
    Continuous (fun θ : Metric.sphere (0 : V) 1 ↦ ⟪u, busemannGrad θ p⟫_ℝ) :=
  (lorentzForm (u.val : ℝ × V)).continuous.comp (continuous_coe_busemannGrad p)

@[simp] theorem norm_busemannGrad (θ : Metric.sphere (0 : V) 1) (p : hyperboloid V) :
    ‖busemannGrad θ p‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, HyperboloidTangent.norm_sq_eq, coe_busemannGrad]
  set a := -lorentzForm (p : ℝ × V) (1, (θ : V))
  have ha : 0 < a := neg_lorentzForm_lightlike_pos θ p
  have hla : lorentzForm (p : ℝ × V) (1, (θ : V)) = -a := by dsimp only [a]; ring
  have hlight : lorentzForm ((1 : ℝ), (θ : V)) (1, (θ : V)) = 0 := by
    rw [lorentzForm_apply, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ]; ring
  simp only [map_sub, map_smul, sub_apply, smul_apply, Hyperboloid.lorentzForm_self_eq_neg_one,
    hlight, smul_eq_mul, mul_zero, sub_zero, lorentzForm_comm (1, (θ : V)) (p : ℝ × V), hla]
  field_simp [ha.ne']; ring

theorem busemannGrad_injective (p : hyperboloid V) :
    Function.Injective (fun θ : Metric.sphere (0 : V) 1 ↦ busemannGrad θ p) := by
  intro θ₁ θ₂ h
  have hval := congrArg (fun u : HyperboloidTangent p ↦ (u.val : ℝ × V)) h
  simp only [coe_busemannGrad, sub_right_inj] at hval
  have h1 : (-lorentzForm (p : ℝ × V) (1, (θ₁ : V)))⁻¹ =
      (-lorentzForm (p : ℝ × V) (1, (θ₂ : V)))⁻¹ := by simpa using congrArg Prod.fst hval
  have h2 := congrArg Prod.snd hval; simp only [Prod.smul_snd, h1] at h2
  exact Subtype.ext (smul_right_injective V
    (inv_ne_zero (neg_lorentzForm_lightlike_pos θ₂ p).ne') h2)

/-- `O⁺(V)`-equivariance of the Busemann gradient. -/
theorem busemannGrad_smul (g : OrthochronousLorentz V) (θ : Metric.sphere (0 : V) 1)
    (p : hyperboloid V) :
    busemannGrad (g • θ) (g • p) = HyperboloidTangent.lorentzMap g p (busemannGrad θ p) := by
  ext1; apply Subtype.ext
  rw [coe_busemannGrad, HyperboloidTangent.coe_lorentzMap, coe_busemannGrad, map_sub, map_smul,
    OrthochronousLorentz.coe_smul_hyperboloid, g.lightlike_smul_sphere θ, map_smul, smul_eq_mul,
    g.lorentzForm_map, smul_smul]
  congr 2; field_simp [(g.lightlike_time_pos θ).ne', (neg_lorentzForm_lightlike_pos θ p).ne']

/-- Unit-speed geodesic `t ↦ cosh t • p + sinh t • u` on `hyperboloid V`. -/
def hypGeodesic (p : hyperboloid V) (u : HyperboloidTangent p) (hu : ‖u‖ = 1) (t : ℝ) :
    hyperboloid V :=
  ⟨Real.cosh t • (p : ℝ × V) + Real.sinh t • (u.val : ℝ × V), mem_hyperboloid.mpr <| by
    have hpu : lorentzForm (p : ℝ × V) (u.val : ℝ × V) = 0 :=
      Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p u.val.property
    have huu : lorentzForm (u.val : ℝ × V) (u.val : ℝ × V) = 1 := by
      rw [← HyperboloidTangent.norm_sq_eq, hu, one_pow]
    have hmink : minkowskiNormSq
        (Real.cosh t • (p : ℝ × V) + Real.sinh t • (u.val : ℝ × V)) = 1 := by
      have hform : lorentzForm (Real.cosh t • (p : ℝ × V) + Real.sinh t • (u.val : ℝ × V))
          (Real.cosh t • (p : ℝ × V) + Real.sinh t • (u.val : ℝ × V)) = -1 := by
        simp only [map_add, map_smul, add_apply, smul_apply,
          Hyperboloid.lorentzForm_self_eq_neg_one, hpu, lorentzForm_comm (u.val : ℝ × V), huu,
          smul_eq_mul, mul_zero, add_zero, zero_add]
        nlinarith [Real.cosh_sq_sub_sinh_sq t]
      rw [lorentzForm_self] at hform; linarith
    refine ⟨?_, hmink⟩
    have hu1_sq : ((u.val : ℝ × V).1) ^ 2 < ((p : ℝ × V).1) ^ 2 := by
      have hcs := real_inner_mul_inner_self_le (p : ℝ × V).2 (u.val : ℝ × V).2
      rw [(Hyperboloid.mem_tangent p _).mp u.val.property, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at hcs
      have hu_norm : ‖(u.val : ℝ × V).2‖ ^ 2 - (u.val : ℝ × V).1 ^ 2 = 1 := by
        rw [lorentzForm_apply, real_inner_self_eq_norm_sq, ← sq] at huu; exact huu
      nlinarith [Hyperboloid.time_sq p]
    have hprod : (Real.sinh t * (u.val : ℝ × V).1) ^ 2 < (Real.cosh t * (p : ℝ × V).1) ^ 2 := by
      rw [mul_pow, mul_pow]
      nlinarith [Real.cosh_sq_sub_sinh_sq t, sq_nonneg (Real.sinh t),
        sq_nonneg ((u.val : ℝ × V).1), sq_nonneg (Real.cosh t), sq_nonneg ((p : ℝ × V).1)]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [mul_pos (Real.cosh_pos t) (Hyperboloid.time_pos p)]⟩

@[simp] theorem hypGeodesic_zero (p : hyperboloid V) (u : HyperboloidTangent p) (hu : ‖u‖ = 1) :
    hypGeodesic p u hu 0 = p := by apply Subtype.ext; simp [hypGeodesic]

/-- Joining distinct points `p ≠ q` by a unit-speed geodesic. -/
theorem exists_hypGeodesic_connecting {p q : hyperboloid V} (hpq : p ≠ q) :
    ∃ (u : HyperboloidTangent p) (hu : ‖u‖ = 1),
      hypGeodesic p u hu (Hyperboloid.hyperboloidDist p q) = q := by
  set d := Hyperboloid.hyperboloidDist p q
  have hd_pos : 0 < d := lt_of_le_of_ne (Hyperboloid.hyperboloidDist_nonneg p q)
    fun h ↦ hpq ((Hyperboloid.hyperboloidDist_eq_zero_iff p q).mp h.symm)
  have hsinh_pos : 0 < Real.sinh d := Real.sinh_pos_iff.mpr hd_pos
  have hcosh : Real.cosh d = -lorentzForm (p : ℝ × V) (q : ℝ × V) :=
    Hyperboloid.cosh_hyperboloidDist p q
  let v : ℝ × V := (Real.sinh d)⁻¹ • ((q : ℝ × V) - Real.cosh d • (p : ℝ × V))
  have hv_mem : v ∈ Hyperboloid.tangent p := mem_tangent_of_lorentzForm_eq_zero <| by
    simp only [v, map_smul, map_sub, Hyperboloid.lorentzForm_self_eq_neg_one, smul_eq_mul]
    rw [hcosh]; ring
  let u : HyperboloidTangent p := ⟨⟨v, hv_mem⟩⟩
  have hu : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, HyperboloidTangent.norm_sq_eq]; change lorentzForm v v = 1
    simp only [v, map_smul, map_sub, smul_apply, sub_apply, Hyperboloid.lorentzForm_self_eq_neg_one,
      lorentzForm_comm (q : ℝ × V) (p : ℝ × V), smul_eq_mul,
      show lorentzForm (p : ℝ × V) (q : ℝ × V) = -Real.cosh d by linarith]
    have hcs := Real.cosh_sq_sub_sinh_sq d; field_simp [hsinh_pos.ne']; nlinarith
  refine ⟨u, hu, Subtype.ext ?_⟩
  change Real.cosh d • (p : ℝ × V) + Real.sinh d • v = (q : ℝ × V)
  simp only [v, smul_smul, mul_inv_cancel₀ hsinh_pos.ne', one_smul, add_sub_cancel]

/-- First and second derivatives of `t ↦ busemann θ (hypGeodesic p u hu t)` along a unit-speed
geodesic, with uniform bounds `|f'(t)| ≤ 1` and `0 ≤ f''(t) ≤ 1`. -/
theorem hasDerivAt_busemann_hypGeodesic (θ : Metric.sphere (0 : V) 1) (p : hyperboloid V)
    (u : HyperboloidTangent p) (hu : ‖u‖ = 1) (t : ℝ) :
    let a := -lorentzForm (p : ℝ × V) (1, (θ : V))
    let b := -lorentzForm (u.val : ℝ × V) (1, (θ : V))
    let f' : ℝ → ℝ := fun s ↦
      (a * Real.sinh s + b * Real.cosh s) / (a * Real.cosh s + b * Real.sinh s)
    let f'' : ℝ → ℝ := fun s ↦ (a ^ 2 - b ^ 2) / (a * Real.cosh s + b * Real.sinh s) ^ 2
    HasDerivAt (fun s ↦ busemann θ (hypGeodesic p u hu s)) (f' t) t ∧
    HasDerivAt f' (f'' t) t ∧ |f' t| ≤ 1 ∧ 0 ≤ f'' t ∧ f'' t ≤ 1 := by
  set a := -lorentzForm (p : ℝ × V) (1, (θ : V)); set b := -lorentzForm (u.val : ℝ × V) (1, (θ : V))
  have ha_pos : 0 < a := neg_lorentzForm_lightlike_pos θ p
  have hab_sq : b ^ 2 ≤ a ^ 2 := by
    have hcs : |b / a| ≤ 1 := by
      rw [← inner_busemannGrad θ p u]
      have h := abs_real_inner_le_norm u (busemannGrad θ p)
      rwa [hu, norm_busemannGrad, mul_one] at h
    have h1 : (b / a) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (b / a)]
    rwa [div_pow, div_le_one (sq_pos_of_pos ha_pos)] at h1
  have hden_eq : ∀ s : ℝ, -lorentzForm (hypGeodesic p u hu s : ℝ × V) (1, (θ : V)) =
      a * Real.cosh s + b * Real.sinh s := fun s ↦ by
    change -lorentzForm (Real.cosh s • (p : ℝ × V) + Real.sinh s • (u.val : ℝ × V))
      (1, (θ : V)) = _
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, a, b]; ring
  have hden_pos : ∀ s : ℝ, 0 < a * Real.cosh s + b * Real.sinh s := fun s ↦
    hden_eq s ▸ neg_lorentzForm_lightlike_pos θ (hypGeodesic p u hu s)
  have hnum_d : HasDerivAt (fun s ↦ a * Real.cosh s + b * Real.sinh s)
      (a * Real.sinh t + b * Real.cosh t) t :=
    ((Real.hasDerivAt_cosh t).const_mul a).add ((Real.hasDerivAt_sinh t).const_mul b)
  have hden_d : HasDerivAt (fun s ↦ a * Real.sinh s + b * Real.cosh s)
      (a * Real.cosh t + b * Real.sinh t) t :=
    ((Real.hasDerivAt_sinh t).const_mul a).add ((Real.hasDerivAt_cosh t).const_mul b)
  have h1 : HasDerivAt (fun s ↦ busemann θ (hypGeodesic p u hu s))
      ((a * Real.sinh t + b * Real.cosh t) / (a * Real.cosh t + b * Real.sinh t)) t := by
    rw [show (fun s ↦ busemann θ (hypGeodesic p u hu s)) =
      fun s ↦ Real.log (a * Real.cosh s + b * Real.sinh s) from
      funext fun s ↦ by rw [busemann, hden_eq s]]
    exact hnum_d.log (hden_pos t).ne'
  have h2 : HasDerivAt
      (fun s ↦ (a * Real.sinh s + b * Real.cosh s) / (a * Real.cosh s + b * Real.sinh s))
      ((a ^ 2 - b ^ 2) / (a * Real.cosh t + b * Real.sinh t) ^ 2) t :=
    (hden_d.div hnum_d (hden_pos t).ne').congr_deriv
      (by congr 1; nlinarith [Real.cosh_sq_sub_sinh_sq t])
  set q1 := (a * Real.sinh t + b * Real.cosh t) / (a * Real.cosh t + b * Real.sinh t)
  have hsq_id : q1 ^ 2 + (a ^ 2 - b ^ 2) / (a * Real.cosh t + b * Real.sinh t) ^ 2 = 1 := by
    have hcs_id := Real.cosh_sq_sub_sinh_sq t; dsimp only [q1]
    rw [div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (hden_pos t).ne')]
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hf''_nonneg : 0 ≤ (a ^ 2 - b ^ 2) / (a * Real.cosh t + b * Real.sinh t) ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  have hf'_abs : |q1| ≤ 1 := by
    have hsq : |q1| ^ 2 ≤ 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg q1]
  exact ⟨h1, h2, hf'_abs, hf''_nonneg, by nlinarith [sq_nonneg q1]⟩

end HyperboloidGeometry

/-! ### 2. Barycenter of probability measures on the boundary sphere -/

section Barycenter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem isCompact_univ_sphere : IsCompact (Set.univ : Set (Metric.sphere (0 : V) 1)) := by
  simpa using (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : V) 1))

/-- A Borel measure on `S(V)` has no heavy atom if every singleton has measure `< 1/2`. -/
def HasNoHeavyAtom (σ : Measure (Metric.sphere (0 : V) 1)) : Prop :=
  ∀ θ : Metric.sphere (0 : V) 1, σ {θ} < (1 / 2 : ℝ≥0∞)

/-- The barycenter potential `p ↦ ∫ B_θ(p) dσ(θ)`. -/
def barycenterPotential (σ : Measure (Metric.sphere (0 : V) 1)) (p : hyperboloid V) : ℝ :=
  ∫ θ, busemann θ p ∂σ

omit [FiniteDimensional ℝ V] in
theorem integrable_busemann (σ : Measure (Metric.sphere (0 : V) 1)) [IsFiniteMeasure σ]
    (p : hyperboloid V) : Integrable (fun θ ↦ busemann θ p) σ :=
  Integrable.of_bound
    (continuous_busemann.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p)
    (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using abs_busemann_le_hyperboloidDist θ p)

theorem integrable_coe_busemannGrad (σ : Measure (Metric.sphere (0 : V) 1)) [IsFiniteMeasure σ]
    (p : hyperboloid V) : Integrable (fun θ ↦ ((busemannGrad θ p).val : ℝ × V)) σ := by
  obtain ⟨C, hC⟩ := isCompact_univ_sphere.exists_bound_of_continuousOn
    (continuous_coe_busemannGrad p).continuousOn
  exact Integrable.of_bound (continuous_coe_busemannGrad p).aestronglyMeasurable C
    (ae_of_all _ fun θ ↦ hC θ (Set.mem_univ _))

omit [FiniteDimensional ℝ V] in
theorem continuous_barycenterPotential (σ : Measure (Metric.sphere (0 : V) 1))
    [IsFiniteMeasure σ] : Continuous (barycenterPotential σ) := by
  rw [continuous_iff_continuousAt]; intro p₀
  have hle_log : ∀ (θ : Metric.sphere (0 : V) 1) (p : hyperboloid V),
      |busemann θ p| ≤ Real.log (2 * (p : ℝ × V).1) := fun θ p ↦ by
    have hp := Hyperboloid.time_pos p; have hsq := Hyperboloid.time_sq p
    have hlt : ‖(p : ℝ × V).2‖ < (p : ℝ × V).1 := by nlinarith [norm_nonneg (p : ℝ × V).2]
    have hcs : |⟪(p : ℝ × V).2, (θ : V)⟫_ℝ| ≤ ‖(p : ℝ × V).2‖ := by
      simpa [norm_eq_of_mem_sphere θ] using abs_real_inner_le_norm (p : ℝ × V).2 (θ : V)
    have hval : -lorentzForm (p : ℝ × V) (1, (θ : V)) =
        (p : ℝ × V).1 - ⟪(p : ℝ × V).2, (θ : V)⟫_ℝ := by rw [lorentzForm_apply, mul_one, neg_sub]
    have hhi : -lorentzForm (p : ℝ × V) (1, (θ : V)) ≤ 2 * (p : ℝ × V).1 := by
      linarith [neg_abs_le ⟪(p : ℝ × V).2, (θ : V)⟫_ℝ]
    have hlo : (2 * (p : ℝ × V).1)⁻¹ ≤ -lorentzForm (p : ℝ × V) (1, (θ : V)) := by
      rw [inv_le_iff_one_le_mul₀' (by positivity)]
      have h1 : (p : ℝ × V).1 - ‖(p : ℝ × V).2‖ ≤ -lorentzForm (p : ℝ × V) (1, (θ : V)) := by
        linarith [le_abs_self ⟪(p : ℝ × V).2, (θ : V)⟫_ℝ]
      nlinarith [neg_lorentzForm_lightlike_pos θ p]
    rw [busemann, abs_le]
    exact ⟨by rw [← Real.log_inv]; exact Real.log_le_log (by positivity) hlo,
      Real.log_le_log (neg_lorentzForm_lightlike_pos θ p) hhi⟩
  refine continuousAt_of_dominated (bound := fun _ ↦ Real.log (2 * ((p₀ : ℝ × V).1 + 1)))
    (Eventually.of_forall fun p ↦
      (continuous_busemann.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ?_ (integrable_const _) (ae_of_all _ fun θ ↦
      (continuous_busemann.comp (continuous_const.prodMk continuous_id)).continuousAt)
  filter_upwards [(isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const).mem_nhds
    (show (p₀ : ℝ × V).1 < (p₀ : ℝ × V).1 + 1 by linarith)] with p hp
  have hp' : (p : ℝ × V).1 < (p₀ : ℝ × V).1 + 1 := hp
  exact ae_of_all _ fun θ ↦ by
    rw [Real.norm_eq_abs]
    exact (hle_log θ p).trans (Real.log_le_log (by linarith [Hyperboloid.time_pos p]) (by linarith))

/-- **Coercivity of the barycenter potential** for probability measures without heavy atoms. -/
theorem coercive_barycenterPotential {σ : Measure (Metric.sphere (0 : V) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) (M : ℝ) :
    ∃ R : ℝ, ∀ p : hyperboloid V,
      R ≤ Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p →
      M ≤ barycenterPotential σ p := by
  by_contra hnot; push Not at hnot
  choose seq hseq_dist hseq_lt using fun k : ℕ ↦ hnot (k + 1 : ℝ)
  have hd_pos : ∀ k, 0 < Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) (seq k) := fun k ↦
    lt_of_lt_of_le (by positivity) (hseq_dist k)
  have hnorm_pos : ∀ k, 0 < ‖(seq k : ℝ × V).2‖ := fun k ↦ by
    rw [← sinh_dist_basePoint (seq k)]; exact Real.sinh_pos_iff.mpr (hd_pos k)
  let u : ℕ → Metric.sphere (0 : V) 1 := fun k ↦
    ⟨‖(seq k : ℝ × V).2‖⁻¹ • (seq k : ℝ × V).2, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hnorm_pos k)), inv_mul_cancel₀ (hnorm_pos k).ne']⟩
  obtain ⟨θ₀, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ_sphere.tendsto_subseq
    (fun k ↦ Set.mem_univ (u k))
  let d : ℕ → ℝ := fun k ↦ Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) (seq (φ k))
  have hd_pos' : ∀ k, 0 < d k := fun k ↦ hd_pos (φ k)
  have hd_tend : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by
      have h2 : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
      exact (by linarith : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1).trans (hseq_dist (φ k)))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let g : ℕ → Metric.sphere (0 : V) 1 → ℝ := fun k θ ↦ busemann θ (seq (φ k)) / d k + 1
  have hg_nonneg : ∀ k θ, 0 ≤ g k θ := fun k θ ↦ by
    have h1 := abs_busemann_le_hyperboloidDist θ (seq (φ k))
    have h3 : -1 ≤ busemann θ (seq (φ k)) / d k := by
      rw [le_div_iff₀ (hd_pos' k)]; linarith [neg_abs_le (busemann θ (seq (φ k)))]
    dsimp only [g]; linarith
  have hliminf_ge : ∀ θ : Metric.sphere (0 : V) 1, θ ≠ θ₀ →
      (2 : ℝ≥0∞) ≤ liminf (fun k ↦ ENNReal.ofReal (g k θ)) atTop := by
    intro θ hne
    have hinner_lt : ⟪(θ₀ : V), (θ : V)⟫_ℝ < 1 := by
      by_contra hge; push Not at hge
      have hsq : ‖(θ₀ : V) - (θ : V)‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere θ₀, norm_eq_of_mem_sphere θ]; linarith
      exact hne (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))).symm)
    set δ := 1 - ⟪(θ₀ : V), (θ : V)⟫_ℝ; have hδ_pos : 0 < δ := sub_pos.mpr hinner_lt
    have hcont_d : Continuous (fun w : Metric.sphere (0 : V) 1 ↦ 1 - ⟪(w : V), (θ : V)⟫_ℝ) :=
      continuous_const.sub (continuous_subtype_val.inner continuous_const)
    have hev1 : ∀ᶠ k in atTop, δ / 2 < 1 - ⟪(u (φ k) : V), (θ : V)⟫_ℝ :=
      (hcont_d.continuousAt.tendsto.comp hφ_tend).eventually (lt_mem_nhds (half_lt_self hδ_pos))
    have hbus_ge : ∀ᶠ k in atTop, d k + Real.log (δ / 4) ≤ busemann θ (seq (φ k)) := by
      filter_upwards [hev1] with k hk
      have hdot : ⟪(seq (φ k) : ℝ × V).2, (θ : V)⟫_ℝ =
          Real.sinh (d k) * ⟪(u (φ k) : V), (θ : V)⟫_ℝ := by
        dsimp only [u]; rw [inner_smul_left, RCLike.conj_to_real, sinh_dist_basePoint (seq (φ k)),
          ← mul_assoc, mul_inv_cancel₀ (hnorm_pos (φ k)).ne', one_mul]
      have hform : -lorentzForm (seq (φ k) : ℝ × V) (1, (θ : V)) =
          Real.exp (d k) / 2 * (1 - ⟪(u (φ k) : V), (θ : V)⟫_ℝ) +
            Real.exp (-(d k)) / 2 * (1 + ⟪(u (φ k) : V), (θ : V)⟫_ℝ) := by
        rw [lorentzForm_apply, mul_one, neg_sub, ← cosh_dist_basePoint (seq (φ k)), hdot,
          Real.cosh_eq, Real.sinh_eq]; ring
      have hterm2 : 0 ≤ Real.exp (-(d k)) / 2 * (1 + ⟪(u (φ k) : V), (θ : V)⟫_ℝ) := by
        have hle : |⟪(u (φ k) : V), (θ : V)⟫_ℝ| ≤ 1 := by
          simpa [norm_eq_of_mem_sphere (u (φ k)), norm_eq_of_mem_sphere θ] using
            abs_real_inner_le_norm (u (φ k) : V) (θ : V)
        exact mul_nonneg (by positivity) (by linarith [neg_abs_le ⟪(u (φ k) : V), (θ : V)⟫_ℝ])
      have hlb : Real.exp (d k) * (δ / 4) ≤ -lorentzForm (seq (φ k) : ℝ × V) (1, (θ : V)) := by
        rw [hform]; nlinarith [Real.exp_pos (d k)]
      rw [busemann, ← Real.log_exp (d k), ← Real.log_mul (Real.exp_pos _).ne' (by positivity)]
      exact Real.log_le_log (by positivity) hlb
    have htend_lb : Tendsto (fun k ↦ (d k + Real.log (δ / 4)) / d k + 1) atTop (𝓝 2) := by
      rw [show (fun k ↦ (d k + Real.log (δ / 4)) / d k + 1) =
        fun k ↦ 2 + Real.log (δ / 4) / d k from
        funext fun k ↦ by field_simp [(hd_pos' k).ne']; ring]
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hd_tend)
    have hlim_lb :
        liminf (fun k ↦ ENNReal.ofReal ((d k + Real.log (δ / 4)) / d k + 1)) atTop = 2 := by
      have h2 := (ENNReal.continuous_ofReal.tendsto 2).comp htend_lb
      rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] at h2; exact h2.liminf_eq
    have hev_le : ∀ᶠ k in atTop,
        ENNReal.ofReal ((d k + Real.log (δ / 4)) / d k + 1) ≤ ENNReal.ofReal (g k θ) := by
      filter_upwards [hbus_ge] with k hk
      exact ENNReal.ofReal_le_ofReal
        (add_le_add (div_le_div_of_nonneg_right hk (hd_pos' k).le) le_rfl)
    exact hlim_lb ▸ Filter.liminf_le_liminf hev_le
  have hfatou : ∫⁻ θ, liminf (fun k ↦ ENNReal.ofReal (g k θ)) atTop ∂σ ≤
      liminf (fun k ↦ ∫⁻ θ, ENNReal.ofReal (g k θ) ∂σ) atTop :=
    MeasureTheory.lintegral_liminf_le fun k ↦
      (((continuous_busemann.comp (continuous_id.prodMk continuous_const)).div_const
        (d k)).add continuous_const).measurable.ennreal_ofReal
  have hlhs : (2 : ℝ≥0∞) * (1 - σ {θ₀}) ≤
      ∫⁻ θ, liminf (fun k ↦ ENNReal.ofReal (g k θ)) atTop ∂σ := by
    rw [← prob_compl_eq_one_sub (measurableSet_singleton θ₀),
      ← setLIntegral_const ({θ₀}ᶜ : Set (Metric.sphere (0 : V) 1)) (2 : ℝ≥0∞)]
    exact (setLIntegral_mono' (measurableSet_singleton θ₀).compl hliminf_ge).trans
      (setLIntegral_le_lintegral _ _)
  have hrhs : liminf (fun k ↦ ∫⁻ θ, ENNReal.ofReal (g k θ) ∂σ) atTop ≤ 1 := by
    have hint : ∀ k, ∫⁻ θ, ENNReal.ofReal (g k θ) ∂σ ≤ ENNReal.ofReal (M / d k + 1) := fun k ↦ by
      have hg_int : Integrable (g k) σ :=
        ((integrable_busemann σ (seq (φ k))).div_const (d k)).add (integrable_const 1)
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ (hg_nonneg k))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_add ((integrable_busemann σ _).div_const _) (integrable_const 1),
        integral_div, integral_const, probReal_univ, one_smul]
      exact add_le_add (div_le_div_of_nonneg_right (hseq_lt (φ k)).le (hd_pos' k).le) le_rfl
    have htend1 : Tendsto (fun k ↦ ENNReal.ofReal (M / d k + 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k ↦ M / d k + 1) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.div_atTop hd_tend).add (tendsto_const_nhds (x := (1 : ℝ)))
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp h0
    rw [← htend1.liminf_eq]; exact Filter.liminf_le_liminf (Eventually.of_forall hint)
  have hle : (2 : ℝ≥0∞) * (1 - σ {θ₀}) ≤ 1 := hlhs.trans (hfatou.trans hrhs)
  have hle1 : σ {θ₀} ≤ 1 := by rw [← measure_univ (μ := σ)]; exact measure_mono (Set.subset_univ _)
  have hreal_le : 2 * (1 - (σ {θ₀}).toReal) ≤ 1 := by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one,
      ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one] at h1
  have hreal_lt : (σ {θ₀}).toReal < 1 / 2 := by
    have hlt := ENNReal.toReal_strict_mono (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤) (hσ θ₀)
    rwa [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hlt
  linarith

omit [FiniteDimensional ℝ V] in
/-- Strict positivity of the Busemann Hessian quadratic form for probability measures without
heavy atoms. -/
theorem integral_one_sub_inner_busemannGrad_sq_pos {σ : Measure (Metric.sphere (0 : V) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) (p : hyperboloid V)
    (u : HyperboloidTangent p) (hu : ‖u‖ = 1) :
    0 < ∫ θ, (1 - ⟪u, busemannGrad θ p⟫_ℝ ^ 2) ∂σ := by
  let h : Metric.sphere (0 : V) 1 → ℝ := fun θ ↦ 1 - ⟪u, busemannGrad θ p⟫_ℝ ^ 2
  have hh_nonneg : ∀ θ, 0 ≤ h θ := fun θ ↦ by
    have hcs : |⟪u, busemannGrad θ p⟫_ℝ| ≤ 1 := by
      have h1 := abs_real_inner_le_norm u (busemannGrad θ p)
      rwa [hu, norm_busemannGrad, mul_one] at h1
    have : ⟪u, busemannGrad θ p⟫_ℝ ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ⟪u, busemannGrad θ p⟫_ℝ]
    dsimp only [h]; linarith
  have hh_cont : Continuous h := continuous_const.sub ((continuous_inner_busemannGrad p u).pow 2)
  have hh_int : Integrable h σ := Integrable.of_bound hh_cont.aestronglyMeasurable 1
    (ae_of_all _ fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg θ)]
      dsimp only [h]; linarith [sq_nonneg ⟪u, busemannGrad θ p⟫_ℝ])
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hh_nonneg hh_int]
  let S : HyperboloidTangent p → Set (Metric.sphere (0 : V) 1) := fun w ↦ {θ | busemannGrad θ p = w}
  have hzero_sub : (Function.support h)ᶜ ⊆ S u ∪ S (-u) := by
    intro θ hθ; simp only [Set.mem_compl_iff, Function.mem_support, not_not] at hθ
    rcases mul_eq_zero.mp (show (⟪u, busemannGrad θ p⟫_ℝ - 1) *
        (⟪u, busemannGrad θ p⟫_ℝ + 1) = 0 by dsimp only [h] at hθ; linarith) with h1 | h2
    · left; change busemannGrad θ p = u
      have hnsq : ‖busemannGrad θ p - u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_busemannGrad, hu, real_inner_comm]; linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))
    · right; change busemannGrad θ p = -u
      have hnsq : ‖busemannGrad θ p + u‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, norm_busemannGrad, hu, real_inner_comm]; linarith
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))
  have hmeas_sing : ∀ w : HyperboloidTangent p, σ (S w) < (1 / 2 : ℝ≥0∞) := fun w ↦ by
    by_cases hex : ∃ θ₀, busemannGrad θ₀ p = w
    · obtain ⟨θ₀, hθ₀⟩ := hex
      have hsub : S w ⊆ {θ₀} := fun θ hθ ↦
        Set.mem_singleton_iff.mpr (busemannGrad_injective p (hθ.trans hθ₀.symm))
      exact (measure_mono hsub).trans_lt (hσ θ₀)
    · have hemp : S w = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ hex ⟨θ, hθ⟩
      rw [hemp, measure_empty]; norm_num
  have hcompl_lt : σ (Function.support h)ᶜ < 1 :=
    (measure_mono hzero_sub).trans_lt <| (measure_union_le _ _).trans_lt <|
      (ENNReal.add_lt_add (hmeas_sing u) (hmeas_sing (-u))).trans_eq (ENNReal.add_halves 1)
  have hmeas_supp : MeasurableSet (Function.support h) :=
    hh_cont.measurable (measurableSet_singleton 0).compl
  have hsum : σ (Function.support h) + σ (Function.support h)ᶜ = 1 := by
    rw [measure_add_measure_compl hmeas_supp, measure_univ]
  by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0; rw [h0, zero_add] at hsum
  exact hcompl_lt.ne hsum

omit [FiniteDimensional ℝ V] in
/-- Geodesic differentiability and strict convexity of `barycenterPotential σ`. -/
theorem hasDerivAt_barycenterPotential_hypGeodesic {σ : Measure (Metric.sphere (0 : V) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) (p : hyperboloid V)
    (u : HyperboloidTangent p) (hu : ‖u‖ = 1) :
    Differentiable ℝ (fun t ↦ barycenterPotential σ (hypGeodesic p u hu t)) ∧
    HasDerivAt (fun t ↦ barycenterPotential σ (hypGeodesic p u hu t))
      (∫ θ, ⟪u, busemannGrad θ p⟫_ℝ ∂σ) 0 ∧
    StrictConvexOn ℝ Set.univ (fun t ↦ barycenterPotential σ (hypGeodesic p u hu t)) := by
  let a : Metric.sphere (0 : V) 1 → ℝ := fun θ ↦ -lorentzForm (p : ℝ × V) (1, (θ : V))
  let b : Metric.sphere (0 : V) 1 → ℝ := fun θ ↦ -lorentzForm (u.val : ℝ × V) (1, (θ : V))
  let f' : ℝ → Metric.sphere (0 : V) 1 → ℝ := fun t θ ↦
    (a θ * Real.sinh t + b θ * Real.cosh t) / (a θ * Real.cosh t + b θ * Real.sinh t)
  let f'' : ℝ → Metric.sphere (0 : V) 1 → ℝ := fun t θ ↦
    (a θ ^ 2 - b θ ^ 2) / (a θ * Real.cosh t + b θ * Real.sinh t) ^ 2
  have ha_cont : Continuous a :=
    ((lorentzForm (p : ℝ × V)).continuous.comp (continuous_const.prodMk continuous_subtype_val)).neg
  have hb_cont : Continuous b :=
    ((lorentzForm (u.val : ℝ × V)).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).neg
  have hden_pos : ∀ t θ, 0 < a θ * Real.cosh t + b θ * Real.sinh t := fun t θ ↦ by
    have heq : -lorentzForm (hypGeodesic p u hu t : ℝ × V) (1, (θ : V)) =
        a θ * Real.cosh t + b θ * Real.sinh t := by
      change -lorentzForm (Real.cosh t • (p : ℝ × V) + Real.sinh t • (u.val : ℝ × V))
        (1, (θ : V)) = _
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, a, b]; ring
    rw [← heq]; exact neg_lorentzForm_lightlike_pos θ (hypGeodesic p u hu t)
  have hf'_cont : ∀ t, Continuous (f' t) := fun t ↦
    ((ha_cont.mul continuous_const).add (hb_cont.mul continuous_const)).div
      ((ha_cont.mul continuous_const).add (hb_cont.mul continuous_const))
      fun θ ↦ (hden_pos t θ).ne'
  have hf''_cont : ∀ t, Continuous (f'' t) := fun t ↦
    ((ha_cont.pow 2).sub (hb_cont.pow 2)).div
      (((ha_cont.mul continuous_const).add (hb_cont.mul continuous_const)).pow 2)
      fun θ ↦ pow_ne_zero 2 (hden_pos t θ).ne'
  have hd1 : ∀ t, Integrable (f' t) σ ∧
      HasDerivAt (fun s ↦ barycenterPotential σ (hypGeodesic p u hu s)) (∫ θ, f' t θ ∂σ) t :=
    fun t ↦ hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s θ ↦ busemann θ (hypGeodesic p u hu s)) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun _ ↦
        (continuous_busemann.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (integrable_busemann σ (hypGeodesic p u hu t)) (hf'_cont t).aestronglyMeasurable
      (ae_of_all _ fun θ s _ ↦ by
        rw [Real.norm_eq_abs]; exact (hasDerivAt_busemann_hypGeodesic θ p u hu s).2.2.1)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun θ s _ ↦ (hasDerivAt_busemann_hypGeodesic θ p u hu s).1)
  have hd2 : ∀ t, HasDerivAt (fun s ↦ ∫ θ, f' s θ ∂σ) (∫ θ, f'' t θ ∂σ) t := fun t ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f') (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun s ↦ (hf'_cont s).aestronglyMeasurable)
      (hd1 t).1 (hf''_cont t).aestronglyMeasurable
      (ae_of_all _ fun θ s _ ↦ by
        have h := hasDerivAt_busemann_hypGeodesic θ p u hu s
        rw [Real.norm_eq_abs, abs_of_nonneg h.2.2.2.1]; exact h.2.2.2.2)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun θ s _ ↦ (hasDerivAt_busemann_hypGeodesic θ p u hu s).2.1)).2
  have hf'0 : (fun θ ↦ f' 0 θ) = fun θ ↦ ⟪u, busemannGrad θ p⟫_ℝ := funext fun θ ↦ by
    simp only [f', Real.sinh_zero, mul_zero, zero_add, Real.cosh_zero, mul_one, add_zero,
      inner_busemannGrad, a, b]
  have hderiv_eq : deriv (fun s ↦ barycenterPotential σ (hypGeodesic p u hu s)) =
      fun s ↦ ∫ θ, f' s θ ∂σ := funext fun s ↦ (hd1 s).2.deriv
  refine ⟨fun t ↦ (hd1 t).2.differentiableAt, hf'0 ▸ (hd1 0).2,
    strictConvexOn_univ_of_deriv2_pos
      (continuous_iff_continuousAt.mpr fun x ↦ (hd1 x).2.continuousAt) fun t ↦ ?_⟩
  change 0 < deriv (deriv (fun s ↦ barycenterPotential σ (hypGeodesic p u hu s))) t
  rw [hderiv_eq, (hd2 t).deriv]
  let pt := hypGeodesic p u hu t
  let vt_raw : ℝ × V := Real.sinh t • (p : ℝ × V) + Real.cosh t • (u.val : ℝ × V)
  have hpu : lorentzForm (p : ℝ × V) (u.val : ℝ × V) = 0 :=
    Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p u.val.property
  have huu : lorentzForm (u.val : ℝ × V) (u.val : ℝ × V) = 1 := by
    rw [← HyperboloidTangent.norm_sq_eq, hu, one_pow]
  have hvt_mem : vt_raw ∈ Hyperboloid.tangent pt := mem_tangent_of_lorentzForm_eq_zero <| by
    change lorentzForm (Real.cosh t • (p : ℝ × V) + Real.sinh t • (u.val : ℝ × V)) vt_raw = 0
    simp only [vt_raw, map_add, map_smul, add_apply, smul_apply,
      Hyperboloid.lorentzForm_self_eq_neg_one, hpu, lorentzForm_comm (u.val : ℝ × V), huu,
      smul_eq_mul]; ring
  let vt : HyperboloidTangent pt := ⟨⟨vt_raw, hvt_mem⟩⟩
  have hvt_norm : ‖vt‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, HyperboloidTangent.norm_sq_eq]; change lorentzForm vt_raw vt_raw = 1
    simp only [vt_raw, map_add, map_smul, add_apply, smul_apply,
      Hyperboloid.lorentzForm_self_eq_neg_one, hpu, lorentzForm_comm (u.val : ℝ × V), huu,
      smul_eq_mul]; linarith [Real.cosh_sq_sub_sinh_sq t]
  have hfeq : (fun θ ↦ f'' t θ) = fun θ ↦ 1 - ⟪vt, busemannGrad θ pt⟫_ℝ ^ 2 := funext fun θ ↦ by
    rw [inner_busemannGrad]
    have hnum : -lorentzForm (vt.val : ℝ × V) (1, (θ : V)) =
        a θ * Real.sinh t + b θ * Real.cosh t := by
      change -lorentzForm vt_raw (1, (θ : V)) = _
      simp only [vt_raw, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, a, b]; ring
    have hden : -lorentzForm (pt : ℝ × V) (1, (θ : V)) = a θ * Real.cosh t + b θ * Real.sinh t := by
      change -lorentzForm (Real.cosh t • (p : ℝ × V) + Real.sinh t • (u.val : ℝ × V))
        (1, (θ : V)) = _
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, a, b]; ring
    rw [hnum, hden]; dsimp only [f'']; field_simp [(hden_pos t θ).ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq t, sq_nonneg (a θ), sq_nonneg (b θ)]
  rw [hfeq]; exact integral_one_sub_inner_busemannGrad_sq_pos hσ pt vt hvt_norm

/-- Vanishing-gradient characterization of global minimizers of `barycenterPotential σ`. -/
theorem isMinOn_barycenterPotential_iff {σ : Measure (Metric.sphere (0 : V) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) (p : hyperboloid V) :
    IsMinOn (barycenterPotential σ) Set.univ p ↔
      ∫ θ, ((busemannGrad θ p).val : ℝ × V) ∂σ = 0 := by
  have hg_int := integrable_coe_busemannGrad σ p
  constructor
  · intro hmin
    have hzero_unit : ∀ u : HyperboloidTangent p, ‖u‖ = 1 →
        ∫ θ, ⟪u, busemannGrad θ p⟫_ℝ ∂σ = 0 := fun u hu ↦ by
      have hloc : IsLocalMin (fun t ↦ barycenterPotential σ (hypGeodesic p u hu t)) 0 :=
        Eventually.of_forall fun t ↦ by
          simpa [hypGeodesic_zero] using hmin (Set.mem_univ (hypGeodesic p u hu t))
      exact hloc.hasDerivAt_eq_zero (hasDerivAt_barycenterPotential_hypGeodesic hσ p u hu).2.1
    have hzero_all : ∀ u : HyperboloidTangent p,
        lorentzForm (u.val : ℝ × V) (∫ θ, ((busemannGrad θ p).val : ℝ × V) ∂σ) = 0 := fun u ↦ by
      rw [← (lorentzForm (u.val : ℝ × V)).integral_comp_comm hg_int]
      by_cases hu0 : u = 0
      · rw [hu0]; change ∫ θ, lorentzForm (0 : ℝ × V) ((busemannGrad θ p).val : ℝ × V) ∂σ = 0
        simp
      · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        let u₁ : HyperboloidTangent p := ‖u‖⁻¹ • u
        have hu₁ : ‖u₁‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ hnorm_pos.ne']
        have heq : (fun θ ↦ lorentzForm (u.val : ℝ × V) ((busemannGrad θ p).val : ℝ × V)) =
            fun θ ↦ ‖u‖ * ⟪u₁, busemannGrad θ p⟫_ℝ := funext fun θ ↦ by
          change ⟪u, busemannGrad θ p⟫_ℝ = ‖u‖ * ⟪‖u‖⁻¹ • u, busemannGrad θ p⟫_ℝ
          rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc,
            mul_inv_cancel₀ hnorm_pos.ne', one_mul]
        rw [heq, integral_const_mul, hzero_unit u₁ hu₁, mul_zero]
    have hmem : (∫ θ, ((busemannGrad θ p).val : ℝ × V) ∂σ) ∈ Hyperboloid.tangent p :=
      mem_tangent_of_lorentzForm_eq_zero <| by
        rw [← (lorentzForm (p : ℝ × V)).integral_comp_comm hg_int]
        have h0 : (fun θ ↦ lorentzForm (p : ℝ × V) ((busemannGrad θ p).val : ℝ × V)) = fun _ ↦ 0 :=
          funext fun θ ↦ Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p (busemannGrad θ p).val.2
        rw [h0, integral_zero]
    let I : HyperboloidTangent p := ⟨⟨∫ θ, ((busemannGrad θ p).val : ℝ × V) ∂σ, hmem⟩⟩
    have hIz : I = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [HyperboloidTangent.norm_sq_eq]; exact hzero_all I))
    exact congrArg (fun w : HyperboloidTangent p ↦ (w.val : ℝ × V)) hIz
  · intro hgrad q _
    by_cases hpq : p = q
    · subst hpq; exact le_rfl
    · obtain ⟨u, hu, hγq⟩ := exists_hypGeodesic_connecting hpq
      set d := Hyperboloid.hyperboloidDist p q
      have hd_pos : 0 < d := lt_of_le_of_ne (Hyperboloid.hyperboloidDist_nonneg p q)
        fun h ↦ hpq ((Hyperboloid.hyperboloidDist_eq_zero_iff p q).mp h.symm)
      obtain ⟨hdiff_all, hderiv0, hsc⟩ := hasDerivAt_barycenterPotential_hypGeodesic hσ p u hu
      have hd0 : ∫ θ, ⟪u, busemannGrad θ p⟫_ℝ ∂σ = 0 := by
        rw [show (fun θ ↦ ⟪u, busemannGrad θ p⟫_ℝ) =
          fun θ ↦ lorentzForm (u.val : ℝ × V) ((busemannGrad θ p).val : ℝ × V) from rfl,
          (lorentzForm (u.val : ℝ × V)).integral_comp_comm hg_int, hgrad, map_zero]
      rw [hd0] at hderiv0
      have hderiv_pos : ∀ t : ℝ, 0 < t →
          0 < deriv (fun s ↦ barycenterPotential σ (hypGeodesic p u hu s)) t := fun t ht ↦ by
        have hlt := hsc.strictMonoOn_deriv (fun x _ ↦ hdiff_all x) (Set.mem_univ 0)
          (Set.mem_univ t) ht
        rwa [hderiv0.deriv] at hlt
      have hinc := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
        hdiff_all.continuous.continuousOn (fun t ht ↦ hderiv_pos t (by simpa using ht))
      have hlt := hinc (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hd_pos.le) hd_pos
      dsimp only at hlt; rw [hypGeodesic_zero, hγq] at hlt; exact hlt.le

/-- Existence and uniqueness of the barycenter of a probability measure with no heavy atom. -/
theorem existsUnique_barycenter {σ : Measure (Metric.sphere (0 : V) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) :
    ∃! p : hyperboloid V, IsMinOn (barycenterPotential σ) Set.univ p := by
  obtain ⟨R, hR⟩ := coercive_barycenterPotential hσ
    (barycenterPotential σ (hyperboloidBasePoint V) + 1)
  set R' := max R 0
  let B : Set (hyperboloid V) :=
    Hyperboloid.parametrization '' Metric.closedBall (0 : V) (Real.sinh R')
  have hB_compact : IsCompact B :=
    (isCompact_closedBall (0 : V) (Real.sinh R')).image Hyperboloid.parametrization.continuous
  have ho_mem : hyperboloidBasePoint V ∈ B := by
    refine ⟨0, Metric.mem_closedBall_self (Real.sinh_nonneg_iff.mpr (le_max_right R 0)), ?_⟩
    apply Subtype.ext; rw [Hyperboloid.coe_parametrization]; apply Prod.ext <;> simp
  obtain ⟨p₀, hp₀B, hp₀_min⟩ := hB_compact.exists_isMinOn ⟨hyperboloidBasePoint V, ho_mem⟩
    (continuous_barycenterPotential σ).continuousOn
  have hp₀_global : IsMinOn (barycenterPotential σ) Set.univ p₀ := by
    intro q _
    by_cases hqR : Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) q ≤ R'
    · refine hp₀_min ⟨(q : ℝ × V).2, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, ← sinh_dist_basePoint q]
        exact Real.sinh_le_sinh.mpr hqR
      · rw [← Hyperboloid.parametrization_symm_apply q]
        exact Hyperboloid.parametrization.apply_symm_apply q
    · push Not at hqR
      have h1 : barycenterPotential σ p₀ ≤ barycenterPotential σ (hyperboloidBasePoint V) :=
        hp₀_min ho_mem
      have h2 := hR q ((le_max_left R 0).trans hqR.le)
      exact h1.trans (by linarith)
  refine ⟨p₀, hp₀_global, fun q hq_global ↦ ?_⟩
  by_contra hpq
  obtain ⟨u, hu, hγq⟩ := exists_hypGeodesic_connecting (Ne.symm hpq)
  set d := Hyperboloid.hyperboloidDist p₀ q
  have hd_pos : 0 < d := lt_of_le_of_ne (Hyperboloid.hyperboloidDist_nonneg p₀ q)
    fun h ↦ hpq ((Hyperboloid.hyperboloidDist_eq_zero_iff p₀ q).mp h.symm).symm
  have hmid := (hasDerivAt_barycenterPotential_hypGeodesic hσ p₀ u hu).2.2.2
    (Set.mem_univ 0) (Set.mem_univ d) hd_pos.ne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  dsimp only at hmid
  simp only [smul_eq_mul, mul_zero, zero_add, hypGeodesic_zero, hγq] at hmid
  have heq_val : barycenterPotential σ p₀ = barycenterPotential σ q :=
    le_antisymm (hp₀_global (Set.mem_univ q)) (hq_global (Set.mem_univ p₀))
  have hge : barycenterPotential σ p₀ ≤
      barycenterPotential σ (hypGeodesic p₀ u hu (1 / 2 * d)) := hp₀_global (Set.mem_univ _)
  linarith

/-- The hyperbolic barycenter of a Borel probability measure `σ` on `S(V)`. -/
def barycenter (σ : Measure (Metric.sphere (0 : V) 1)) : hyperboloid V := by
  classical
  exact if h : ∃! p, IsMinOn (barycenterPotential σ) Set.univ p then h.choose
    else hyperboloidBasePoint V

theorem barycenter_isMinOn {σ : Measure (Metric.sphere (0 : V) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) :
    IsMinOn (barycenterPotential σ) Set.univ (barycenter σ) := by
  have h := existsUnique_barycenter hσ
  unfold barycenter; rw [dite_eq_left_of_eq_true (eq_true h)]; exact h.choose_spec.1

theorem integral_busemannGrad_barycenter {σ : Measure (Metric.sphere (0 : V) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) :
    ∫ θ, ((busemannGrad θ (barycenter σ)).val : ℝ × V) ∂σ = 0 :=
  (isMinOn_barycenterPotential_iff hσ (barycenter σ)).mp (barycenter_isMinOn hσ)

theorem eq_barycenter_of_integral_busemannGrad_eq_zero {σ : Measure (Metric.sphere (0 : V) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) {p : hyperboloid V}
    (hp : ∫ θ, ((busemannGrad θ p).val : ℝ × V) ∂σ = 0) : p = barycenter σ := by
  have h := existsUnique_barycenter hσ
  unfold barycenter; rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.2 p ((isMinOn_barycenterPotential_iff hσ p).mpr hp)

/-- `O⁺(V)`-equivariance of the hyperbolic barycenter. -/
theorem barycenter_map_smul {σ : Measure (Metric.sphere (0 : V) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) (g : OrthochronousLorentz V) :
    barycenter (σ.map (g • ·)) = g • barycenter σ := by
  have hcont_g := continuous_smul_sphere_const g
  let _ : IsProbabilityMeasure (σ.map (g • ·)) :=
    (Measure.isProbabilityMeasure_map_iff hcont_g.measurable.aemeasurable).mpr inferInstance
  have hσg : HasNoHeavyAtom (σ.map (g • ·)) := fun θ ↦ by
    rw [Measure.map_apply hcont_g.measurable (measurableSet_singleton θ)]
    have hpre : (fun η : Metric.sphere (0 : V) 1 ↦ g • η) ⁻¹' {θ} = {g⁻¹ • θ} := by
      ext η; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h, inv_smul_smul], fun h ↦ by rw [h, smul_inv_smul]⟩
    rw [hpre]; exact hσ (g⁻¹ • θ)
  symm; refine eq_barycenter_of_integral_busemannGrad_eq_zero hσg ?_
  rw [integral_map hcont_g.measurable.aemeasurable
    (continuous_coe_busemannGrad (g • barycenter σ)).aestronglyMeasurable]
  have heq : (fun θ : Metric.sphere (0 : V) 1 ↦
        ((busemannGrad (g • θ) (g • barycenter σ)).val : ℝ × V)) =
      fun θ ↦ g.toCLM ((busemannGrad θ (barycenter σ)).val : ℝ × V) :=
    funext fun θ ↦ by rw [busemannGrad_smul, HyperboloidTangent.coe_lorentzMap]; rfl
  rw [heq, g.toCLM.integral_comp_comm (integrable_coe_busemannGrad σ (barycenter σ)),
    integral_busemannGrad_barycenter hσ, map_zero]

end Barycenter

section UpperHalfSpaceHeightBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every point of `S(WithLp 2 (E × ℝ))` other than `sphereInfinity` is of the form
`stereoToSphere z`. -/
theorem exists_stereoToSphere_of_ne_infinity
    {θ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1} (hθ : θ ≠ sphereInfinity) :
    ∃ z : E, stereoToSphere z = θ := by
  set a := (θ : WithLp 2 (E × ℝ)).fst; set b := (θ : WithLp 2 (E × ℝ)).snd
  have hnorm : ‖a‖ ^ 2 + b ^ 2 = 1 := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (θ : WithLp 2 (E × ℝ))
    rw [mem_sphere_zero_iff_norm.mp θ.property, one_pow, Real.norm_eq_abs, sq_abs] at hsq
    exact hsq.symm
  have hb_ne : b ≠ 1 := fun hb1 ↦ by
    have ha0 : a = 0 := by
      have h1 : ‖a‖ ^ 2 + 1 ^ 2 = 1 := by rwa [hb1] at hnorm
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact hθ (Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ha0 hb1)))
  have h1b : 0 < 1 - b := sub_pos.mpr (lt_of_le_of_ne (by nlinarith [sq_nonneg ‖a‖]) hb_ne)
  let z : E := (1 - b)⁻¹ • a
  have hz_sq : ‖z‖ ^ 2 = (1 + b) / (1 - b) := by
    dsimp only [z]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1b), mul_pow, inv_pow,
      show ‖a‖ ^ 2 = (1 - b) * (1 + b) by nlinarith]; field_simp [h1b.ne']
  have h1z : 1 + ‖z‖ ^ 2 = 2 / (1 - b) := by rw [hz_sq]; field_simp [h1b.ne']; ring
  refine ⟨z, Subtype.ext <| WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_⟩
  · change (2 / (1 + ‖z‖ ^ 2)) • z = a
    rw [h1z]; dsimp only [z]; rw [smul_smul,
      show 2 / (2 / (1 - b)) * (1 - b)⁻¹ = 1 by field_simp [h1b.ne'], one_smul]
  · change (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) = b; rw [h1z, hz_sq]; field_simp [h1b.ne']; ring

/-- **Upper-half-space barycenter height bound**: if `barycenter σ = cayleyToHyperboloid p` with
`p = (v, s)` and `σ {sphereInfinity} = 0`, then `σ(stereoToSphere '' closedBall v (2s)) ≥ 3/8`. -/
theorem measure_stereoToSphere_closedBall_ge_of_barycenter
    {σ : Measure (Metric.sphere (0 : WithLp 2 (E × ℝ)) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) (hinf : σ {sphereInfinity} = 0)
    (p : UpperHalfSpace E) (hp : barycenter σ = cayleyToHyperboloid p) :
    (3 / 8 : ℝ≥0∞) ≤
      σ (stereoToSphere '' Metric.closedBall (p : WithLp 2 (E × ℝ)).fst
        (2 * UpperHalfSpace.height p)) := by
  set q := cayleyToHyperboloid p; set v := (p : WithLp 2 (E × ℝ)).fst
  set s := UpperHalfSpace.height p; have hs_pos : 0 < s := UpperHalfSpace.height_pos p
  have hpsnd : (p : WithLp 2 (E × ℝ)).snd = s := UpperHalfSpace.snd_coe p
  let w_dir : WithLp 2 (E × ℝ) := WithLp.toLp 2 (0, s)
  let γ : ℝ → WithLp 2 (E × ℝ) := fun t ↦ WithLp.toLp 2 (v, s * Real.exp t)
  have hγ0 : γ 0 = (p : WithLp 2 (E × ℝ)) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [γ, hpsnd]))
  have hγ_deriv : HasDerivAt γ w_dir 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ s * Real.exp t) s 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul s
    have h1 : HasDerivAt (fun t : ℝ ↦ (v, s * Real.exp t)) ((0 : E), s) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) v).hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
    exact (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      0 h1
  let e_raw : ℝ × WithLp 2 (E × ℝ) := cayleyDeriv (p : WithLp 2 (E × ℝ)) w_dir
  have hca_γ : HasDerivAt (fun t ↦ cayleyAmbient (γ t)) e_raw 0 := by
    have hca := hasFDerivAt_cayleyAmbient (p := (p : WithLp 2 (E × ℝ))) (hpsnd ▸ hs_pos)
    rw [← hγ0] at hca
    simpa only [Function.comp_def, hγ0] using hca.comp_hasDerivAt 0 hγ_deriv
  have he_mem : e_raw ∈ Hyperboloid.tangent q := mem_tangent_of_lorentzForm_eq_zero <| by
    have hconst : (fun t : ℝ ↦ minkowskiNormSq (cayleyAmbient (γ t))) = fun _ ↦ (1 : ℝ) :=
      funext fun t ↦ (mem_hyperboloid.mp (cayleyAmbient_mem_hyperboloid
        (show 0 < (γ t).snd from mul_pos hs_pos (Real.exp_pos t)))).2
    have hq_eq : cayleyAmbient (γ 0) = (q : ℝ × WithLp 2 (E × ℝ)) := by
      rw [hγ0]; exact (coe_cayleyToHyperboloid p).symm
    have hfm := hasFDerivAt_minkowskiNormSq (q : ℝ × WithLp 2 (E × ℝ))
    rw [← hq_eq] at hfm
    have hcomp := hfm.comp_hasDerivAt 0 hca_γ
    have h0 : HasDerivAt (fun t ↦ minkowskiNormSq (cayleyAmbient (γ t))) 0 0 :=
      hconst ▸ hasDerivAt_const (0 : ℝ) (1 : ℝ)
    have heq : (-2 : ℝ) * lorentzForm (q : ℝ × WithLp 2 (E × ℝ)) e_raw = 0 := by
      simpa [hq_eq, lorentzForm_comm] using hcomp.unique h0
    linarith
  let e_vert : HyperboloidTangent q := ⟨⟨e_raw, he_mem⟩⟩
  have he_norm : ‖e_vert‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, HyperboloidTangent.norm_sq_eq]
    change lorentzForm (cayleyDeriv (p : WithLp 2 (E × ℝ)) w_dir)
      (cayleyDeriv (p : WithLp 2 (E × ℝ)) w_dir) = 1
    rw [lorentzForm_cayleyDeriv (hpsnd ▸ hs_pos), hpsnd, real_inner_self_eq_norm_sq,
      WithLp.prod_norm_sq_eq_of_L2]; simp [w_dir, hs_pos.ne']
  have hinner_stereo : ∀ z : E,
      ⟪e_vert, busemannGrad (stereoToSphere z) q⟫_ℝ =
        (s ^ 2 - ‖v - z‖ ^ 2) / (s ^ 2 + ‖v - z‖ ^ 2) := fun z ↦ by
    let φ : ℝ → ℝ := fun t ↦
      Real.log (-lorentzForm (cayleyAmbient (γ t)) (1, (stereoToSphere z : WithLp 2 (E × ℝ))))
    have hd1 : HasDerivAt φ ⟪e_vert, busemannGrad (stereoToSphere z) q⟫_ℝ 0 := by
      rw [inner_busemannGrad]
      let L : (ℝ × WithLp 2 (E × ℝ)) →L[ℝ] ℝ :=
        -((lorentzForm (E := WithLp 2 (E × ℝ))).flip (1, (stereoToSphere z : WithLp 2 (E × ℝ))))
      have hlog := (L.hasFDerivAt.comp_hasDerivAt 0 hca_γ).log (by
        simpa [q, coe_cayleyToHyperboloid, hγ0, L, lorentzForm_comm] using
          (neg_lorentzForm_lightlike_pos (stereoToSphere z) q).ne')
      simpa [φ, L, lorentzForm_comm, q, coe_cayleyToHyperboloid, hγ0] using hlog
    have hφ_eq : φ = fun t ↦ Real.log ((‖v - z‖ ^ 2 * Real.exp (-t) + s ^ 2 * Real.exp t) /
        (s * (1 + ‖z‖ ^ 2))) := funext fun t ↦ by
      let pt : UpperHalfSpace E := UpperHalfSpace.mk (γ t)
        (show 0 < (γ t).snd from mul_pos hs_pos (Real.exp_pos t))
      have hpt := neg_lorentzForm_cayley_stereo pt z
      have hpt_coe : (cayleyToHyperboloid pt : ℝ × WithLp 2 (E × ℝ)) = cayleyAmbient (γ t) := by
        rw [coe_cayleyToHyperboloid, UpperHalfSpace.coe_mk]
      have hpt_fst : (pt : WithLp 2 (E × ℝ)).fst = v := by simp [pt, UpperHalfSpace.coe_mk, γ]
      have hpt_h : UpperHalfSpace.height pt = s * Real.exp t := by
        rw [← UpperHalfSpace.snd_coe pt]; simp [pt, UpperHalfSpace.coe_mk, γ]
      dsimp only [φ]; rw [← hpt_coe, hpt, hpt_fst, hpt_h]
      congr 1; rw [Real.exp_neg]; field_simp [hs_pos.ne', (Real.exp_pos t).ne']
    have hd2 : HasDerivAt φ ((s ^ 2 - ‖v - z‖ ^ 2) / (s ^ 2 + ‖v - z‖ ^ 2)) 0 := by
      rw [hφ_eq]
      have hnum_d : HasDerivAt (fun t ↦ ‖v - z‖ ^ 2 * Real.exp (-t) + s ^ 2 * Real.exp t)
          (s ^ 2 - ‖v - z‖ ^ 2) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        refine ((h1.const_mul (‖v - z‖ ^ 2)).add
          ((Real.hasDerivAt_exp 0).const_mul (s ^ 2))).congr_deriv ?_
        simp only [Real.exp_zero]; ring
      have hq_d := (hnum_d.div_const (s * (1 + ‖z‖ ^ 2))).log (by
        simp only [neg_zero, Real.exp_zero, mul_one]; positivity)
      refine hq_d.congr_deriv ?_
      simp only [neg_zero, Real.exp_zero, mul_one]
      have hden_ne : s * (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
      have hsum_ne : ‖v - z‖ ^ 2 + s ^ 2 ≠ 0 := by positivity
      field_simp [hden_ne, hsum_ne]; ring
    exact hd1.unique hd2
  let B : Set (Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) :=
    stereoToSphere '' Metric.closedBall v (2 * s)
  have hstereo_cont : Continuous (stereoToSphere (E := E)) := by
    refine Continuous.subtype_mk
      ((WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.continuous.comp ?_) _
    have hden : Continuous (fun z : E ↦ 1 + ‖z‖ ^ 2) := continuous_const.add (continuous_norm.pow 2)
    have hne : ∀ z : E, 1 + ‖z‖ ^ 2 ≠ 0 := fun z ↦ by positivity
    exact ((continuous_const.div hden hne).smul continuous_id).prodMk
      (((continuous_norm.pow 2).sub continuous_const).div hden hne)
  have hB_meas : MeasurableSet B :=
    ((isCompact_closedBall v (2 * s)).image hstereo_cont).isClosed.measurableSet
  let g_fn : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → ℝ := fun θ ↦ ⟪e_vert, busemannGrad θ q⟫_ℝ
  have hg_abs_le : ∀ θ, |g_fn θ| ≤ 1 := fun θ ↦ by
    have h := abs_real_inner_le_norm e_vert (busemannGrad θ q)
    rwa [he_norm, norm_busemannGrad, mul_one] at h
  have hg_int : Integrable g_fn σ :=
    Integrable.of_bound (continuous_inner_busemannGrad q e_vert).aestronglyMeasurable 1
      (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs]; exact hg_abs_le θ)
  have hg_zero : ∫ θ, g_fn θ ∂σ = 0 := by
    have hcomm := (lorentzForm (e_vert.val : ℝ × WithLp 2 (E × ℝ))).integral_comp_comm
      (integrable_coe_busemannGrad σ q)
    have hbar : ∫ θ, ((busemannGrad θ q).val : ℝ × WithLp 2 (E × ℝ)) ∂σ = 0 :=
      hp ▸ integral_busemannGrad_barycenter hσ
    change ∫ θ, lorentzForm (e_vert.val : ℝ × WithLp 2 (E × ℝ))
      ((busemannGrad θ q).val : ℝ × WithLp 2 (E × ℝ)) ∂σ = 0
    rw [hcomm, hbar, map_zero]
  let bound : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → ℝ := fun θ ↦
    B.indicator (fun _ ↦ (1 : ℝ)) θ + Bᶜ.indicator (fun _ ↦ (-3 / 5 : ℝ)) θ
  have hbound_int : Integrable bound σ :=
    ((integrable_const (1 : ℝ)).indicator hB_meas).add
      ((integrable_const (-3 / 5 : ℝ)).indicator hB_meas.compl)
  have hae : g_fn ≤ᵐ[σ] bound := by
    filter_upwards [show ∀ᵐ θ ∂σ, θ ≠ sphereInfinity by rw [ae_iff]; simpa using hinf] with θ hθ_ne
    by_cases hθB : θ ∈ B
    · simpa [bound, hθB] using (le_abs_self _).trans (hg_abs_le θ)
    · obtain ⟨z, rfl⟩ := exists_stereoToSphere_of_ne_infinity hθ_ne
      have hz_gt : 2 * s < ‖v - z‖ := by
        by_contra hle; push Not at hle
        exact hθB ⟨z, by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hle, rfl⟩
      have hval : g_fn (stereoToSphere z) ≤ -3 / 5 := by
        dsimp only [g_fn]; rw [hinner_stereo z, div_le_iff₀ (by positivity)]; nlinarith
      simpa [bound, hθB] using hval
  have hint_le : 0 ≤ ∫ θ, bound θ ∂σ := hg_zero ▸ integral_mono_ae hg_int hbound_int hae
  have hle1 : σ B ≤ 1 := by rw [← measure_univ (μ := σ)]; exact measure_mono (Set.subset_univ _)
  have hint_bound : ∫ θ, bound θ ∂σ = σ.real B + (-3 / 5 : ℝ) * (1 - σ.real B) := by
    dsimp only [bound]
    rw [integral_add ((integrable_const _).indicator hB_meas)
      ((integrable_const _).indicator hB_meas.compl),
      integral_indicator_const _ hB_meas, integral_indicator_const _ hB_meas.compl,
      smul_eq_mul, smul_eq_mul, mul_one, mul_comm (σ.real Bᶜ)]
    have hcompl : σ.real Bᶜ = 1 - σ.real B := by
      rw [measureReal_def, measure_compl hB_meas (measure_ne_top σ _), measure_univ,
        ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one, ← measureReal_def]
    rw [hcompl]
  rw [hint_bound] at hint_le
  have hof : ENNReal.ofReal (3 / 8 : ℝ) ≤ ENNReal.ofReal (σ.real B) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top σ B),
    ENNReal.ofReal_div_of_pos (by norm_num)] at hof
  simpa [ENNReal.ofReal_ofNat] using hof

end UpperHalfSpaceHeightBound

end TauCeti
end
