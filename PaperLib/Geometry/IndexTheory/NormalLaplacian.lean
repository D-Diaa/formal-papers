/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.RadialFrame
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.Det
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Normal-Coordinate Volume Density, Squared Distance Laplacian, and Heat Conjugation

In geodesic normal coordinates centred at `p : M`, we analyse the normal volume density
`j(v) = √det(g_{ab}(exp_p v))` and squared radial distance `ρ(q) = ‖log_p q‖²`, prove
`∇ρ = 2 V_rad` and `Δ_M ρ = 2n + 2 (Dj_v v) / j(v)`, and establish the exact heat-operator
conjugation identity for `(∂_t + Δ_F)(p_t • j^{-1/2} • u)` in a radially parallel orthonormal
frame `F`.

## Main declarations

- `TauCeti.normalVolDensity`, `TauCeti.normalDistSq`, `TauCeti.normalRadialField`: normal-coordinate
  volume density, squared radial distance, and radial vector field.
- `TauCeti.mgradient_normalDistSq`, `TauCeti.laplaceBeltrami_normalDistSq`: gradient and
  Laplace–Beltrami operator of `‖log_p ·‖²`.
- `TauCeti.normalHeatGaussian`, `TauCeti.normalVolInvSqrt`, `TauCeti.normalConjLaplacian`:
  Euclidean Gaussian prefactor, inverse square root volume density, and conjugated Hodge Laplacian.
- `TauCeti.frameHodgeLaplacian_gaussian_mul`: exact conjugation of `∂_t + Δ_F` by
  `p_t • j^{-1/2}`.
-/

public section

noncomputable section

open Bundle Finset Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace TauCeti

/-! ### 1. Normal volume density, squared radial distance, and `laplaceBeltrami` -/

section NormalVolumeAndDistance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The normal-coordinate volume density `j(v) = √det(g_{ab}(exp_p v))` viewed as a function on
`M` via `riemannianLog I M p U`. -/
def normalVolDensity {n : ℕ} (p : M) (U : Set (TangentSpace I p))
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) (q : M) : ℝ :=
  riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) (riemannianLog I M p U q)

omit [I.Boundaryless] [T2Space M] in
theorem normalVolDensity_def {n : ℕ} (p : M) (U : Set (TangentSpace I p))
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) (q : M) :
    normalVolDensity p U b q =
      riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)
        (riemannianLog I M p U q) := by rfl

/-- The squared radial geodesic distance `ρ(q) = ‖log_p q‖²` on a normal neighbourhood. -/
def normalDistSq (p : M) (U : Set (TangentSpace I p)) (q : M) : ℝ :=
  ‖riemannianLog I M p U q‖ ^ 2

omit [I.Boundaryless] [T2Space M] in
theorem normalDistSq_def (p : M) (U : Set (TangentSpace I p)) (q : M) :
    normalDistSq p U q = ‖riemannianLog I M p U q‖ ^ 2 := by rfl

/-- The radial vector field `V_rad(exp_p v) = d(exp_p)_v v` on a normal neighbourhood. -/
def normalRadialField {n : ℕ} (p : M) (U : Set (TangentSpace I p))
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) (q : M) : TangentSpace I q :=
  ∑ i : Fin n, ⟪b i, riemannianLog I M p U q⟫_ℝ • normalCoordinateField I M p U (b i) q

omit [I.Boundaryless] [T2Space M] in
/-- At `exp_p v` (`v ∈ U`), `normalRadialField` equals `d(exp_p)_v v`. -/
@[simp]
theorem normalRadialField_riemannianExp {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {v : TangentSpace I p} (hv : v ∈ U) :
    normalRadialField p U b (riemannianExp I M p v) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v := by
  simp only [normalRadialField, h.riemannianLog_riemannianExp hv,
    h.normalCoordinateField_riemannianExp hv]
  let L := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  have hLv : L v = ∑ i : Fin n, ⟪b i, v⟫_ℝ • L (b i) := by
    have h1 := (congrArg L (b.sum_repr' v)).symm
    exact h1.trans ((map_sum L _ _).trans (sum_congr rfl fun i _ ↦ map_smul L _ _))
  exact hLv.symm

omit [I.Boundaryless] [T2Space M] in
/-- The normal-coordinate Gram matrix determinant is strictly positive on `U`. -/
theorem riemannianJacobian_riemannianExp_pos {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {v : TangentSpace I p} (hv : v ∈ U) :
    0 < riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v := by
  rw [riemannianJacobian_eq_sqrt_det_gram, Real.sqrt_pos]
  have hli : LinearIndependent ℝ
      (fun i : Fin n ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (b i)) := by
    have h1 := h.linearIndependent_normalCoordinateField b.orthonormal.linearIndependent
      (mem_image_of_mem _ hv)
    simpa only [h.normalCoordinateField_riemannianExp hv] using h1
  exact (Matrix.posDef_gram_of_linearIndependent hli).det_pos

/-- At the origin, the Riemannian Jacobian of `exp_p` in an orthonormal basis is `1`. -/
@[simp]
theorem riemannianJacobian_riemannianExp_zero {n : ℕ} (p : M)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) 0 = 1 := by
  rw [riemannianJacobian_eq_sqrt_det_gram]
  have hG : Matrix.gram ℝ (fun i : Fin n ↦
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 (b.toBasis i)) =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rw [Matrix.gram_apply, OrthonormalBasis.coe_toBasis,
      ← riemannianExpPullbackMetric_apply, riemannianExpPullbackMetric_zero, innerSL_apply_apply,
      Matrix.one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  rw [hG, Matrix.det_one, Real.sqrt_one]

/-- Smoothness of `v ↦ riemannianJacobian b.toBasis (riemannianExp I M p) v` on `U`. -/
theorem contDiffOn_riemannianJacobian_riemannianExp {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    ContDiffOn ℝ ∞ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) U := by
  have hentry : ∀ i j : Fin n, ContDiffOn ℝ ∞
      (fun v ↦ riemannianExpPullbackMetric I M p v (b i) (b j)) U := fun i j ↦ by
    have hfn : (fun v ↦ riemannianExpPullbackMetric I M p v (b i) (b j)) =
        fun v ↦ ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (b i),
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (b j)⟫_ℝ :=
      funext fun v ↦ riemannianExpPullbackMetric_apply p v (b i) (b j)
    rw [hfn]
    exact ((contMDiffOn_riemannianExp (I := I) p).contDiffOn_inner_mfderiv (m := ∞) (by simp)
      (isOpen_expDomain p) (b i) (b j)).mono h.subset_expDomain
  have hdet : ContDiffOn ℝ ∞
      (fun v ↦ (Matrix.gram ℝ (fun i : Fin n ↦
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (b.toBasis i))).det) U := by
    have hexp : (fun v ↦ (Matrix.gram ℝ (fun i : Fin n ↦
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (b.toBasis i))).det) =
        fun v ↦ ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin n, riemannianExpPullbackMetric I M p v (b (σ i)) (b i) := by
      funext v; rw [Matrix.det_apply]
      simp [Units.smul_def, Matrix.gram_apply, riemannianExpPullbackMetric_apply]
    rw [hexp]
    exact ContDiffOn.sum fun σ _ ↦
      contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hentry (σ i) i)
  have hfn_jac : riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) =
      fun v ↦ Real.sqrt (Matrix.gram ℝ (fun i : Fin n ↦
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (b.toBasis i))).det :=
    funext fun v ↦ riemannianJacobian_eq_sqrt_det_gram (I := I) b.toBasis (riemannianExp I M p) v
  rw [hfn_jac]
  intro v hv
  have hpos : 0 < (Matrix.gram ℝ (fun i : Fin n ↦
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (b.toBasis i))).det := by
    have h := riemannianJacobian_riemannianExp_pos h b hv
    rw [riemannianJacobian_eq_sqrt_det_gram, Real.sqrt_pos] at h
    exact h
  exact (Real.contDiffAt_sqrt hpos.ne').comp_contDiffWithinAt v (hdet v hv)

/-- The first derivative of `v ↦ riemannianJacobian b.toBasis (riemannianExp I M p) v` vanishes at
the origin. -/
theorem fderiv_riemannianJacobian_riemannianExp_zero {n : ℕ} (p : M)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) 0 = 0 := by
  let G : TangentSpace I p → Matrix (Fin n) (Fin n) ℝ := fun v ↦
    Matrix.gram ℝ (fun i : Fin n ↦
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (b.toBasis i))
  have hG0 : G 0 = 1 := by
    ext i j
    dsimp only [G]
    rw [Matrix.gram_apply, OrthonormalBasis.coe_toBasis,
      ← riemannianExpPullbackMetric_apply, riemannianExpPullbackMetric_zero, innerSL_apply_apply,
      Matrix.one_apply]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hGe : ∀ i j : Fin n, HasFDerivAt (fun v ↦ G v i j) 0 0 := fun i j ↦ by
    have hpb := (contDiffAt_riemannianExpPullbackMetric (I := I) p).differentiableAt (by simp)
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (b j)).comp
      (ContinuousLinearMap.apply ℝ _ (b i))).hasFDerivAt.comp 0 hpb.hasFDerivAt
    have h0 : fderiv ℝ (riemannianExpPullbackMetric I M p) 0 = 0 :=
      fderiv_riemannianExpPullbackMetric_zero p
    rw [h0, ContinuousLinearMap.comp_zero] at h1
    simpa only [G, Matrix.gram_apply, OrthonormalBasis.coe_toBasis, Function.comp_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      riemannianExpPullbackMetric_apply] using h1
  have hdet0 : HasFDerivAt (fun v : TangentSpace I p ↦ (G v).det)
      (0 : TangentSpace I p →L[ℝ] ℝ) (0 : TangentSpace I p) := by
    have hhex : (fun v : TangentSpace I p ↦ (G v).det) = fun v ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G v (σ i) i := by
      funext v; rw [Matrix.det_apply]; simp [Units.smul_def]
    rw [hhex]
    have hsum := HasFDerivAt.fun_sum
      (u := (Finset.univ : Finset (Equiv.Perm (Fin n)))) fun σ _ ↦ by
      have hprod : ∀ s : Finset (Fin n),
          HasFDerivAt (fun v : TangentSpace I p ↦ ∏ i ∈ s, G v (σ i) i)
            (0 : TangentSpace I p →L[ℝ] ℝ) (0 : TangentSpace I p) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simpa using hasFDerivAt_const (1 : ℝ) (0 : TangentSpace I p)
        | cons a s ha ih =>
          have hm : HasFDerivAt (fun v : TangentSpace I p ↦ G v (σ a) a * ∏ i ∈ s, G v (σ i) i)
              ((G 0 (σ a) a) • (0 : TangentSpace I p →L[ℝ] ℝ) +
                (∏ i ∈ s, G 0 (σ i) i) • (0 : TangentSpace I p →L[ℝ] ℝ)) 0 :=
            (hGe (σ a) a).mul ih
          simpa only [Finset.prod_cons, smul_zero, add_zero] using hm
      simpa only [smul_zero] using (hprod Finset.univ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
    simpa only [sum_const_zero] using hsum
  have hsqrt : HasFDerivAt (fun v : TangentSpace I p ↦ Real.sqrt (G v).det)
      (0 : TangentSpace I p →L[ℝ] ℝ) (0 : TangentSpace I p) := by
    have h1 := (Real.hasDerivAt_sqrt (x := (G 0).det)
      (by rw [hG0, Matrix.det_one]; exact one_ne_zero)).hasFDerivAt
    have hc := h1.comp (0 : TangentSpace I p) hdet0
    simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using hc
  have hfn_jac : riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) =
      fun v ↦ Real.sqrt (G v).det :=
    funext fun v ↦ riemannianJacobian_eq_sqrt_det_gram (I := I) b.toBasis (riemannianExp I M p) v
  rw [hfn_jac]
  exact hsqrt.fderiv

/-- Smoothness of `normalVolDensity p U b` on `exp_p '' U`. -/
theorem contMDiffOn_normalVolDensity {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (normalVolDensity p U b) (riemannianExp I M p '' U) :=
  (contMDiffOn_iff_contDiffOn.mpr (contDiffOn_riemannianJacobian_riemannianExp h b)).comp
    h.contMDiffOn_riemannianLog (by
      rintro _ ⟨v, hv, rfl⟩
      change riemannianLog I M p U (riemannianExp I M p v) ∈ U
      rwa [h.riemannianLog_riemannianExp hv])

omit [I.Boundaryless] [T2Space M] in
/-- Smoothness of `normalDistSq p U` on `exp_p '' U`. -/
theorem contMDiffOn_normalDistSq {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (normalDistSq p U) (riemannianExp I M p '' U) :=
  (contDiff_norm_sq ℝ :
      ContDiff ℝ ∞ fun v : TangentSpace I p ↦ ‖v‖ ^ 2).contMDiff.comp_contMDiffOn
    h.contMDiffOn_riemannianLog

omit [I.Boundaryless] [T2Space M] in
/-- Normal coordinate fields commute on `exp_p '' U`: `[X_v, X_w] = 0`. -/
theorem mlieBracket_normalCoordinateField {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (w₁ w₂ : TangentSpace I p) {q : M}
    (hq : q ∈ riemannianExp I M p '' U) :
    VectorField.mlieBracket I (normalCoordinateField I M p U w₁)
      (normalCoordinateField I M p U w₂) q = 0 := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hV : MDifferentiableWithinAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p).tangent
      (T% (constVectorField w₁)) Set.univ (riemannianLog I M p U q) :=
    (contMDiff_constVectorField (n := 1) w₁ _).contMDiffWithinAt.mdifferentiableWithinAt
      one_ne_zero
  have hW : MDifferentiableWithinAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p).tangent
      (T% (constVectorField w₂)) Set.univ (riemannianLog I M p U q) :=
    (contMDiff_constVectorField (n := 1) w₂ _).contMDiffWithinAt.mdifferentiableWithinAt
      one_ne_zero
  have hlog : ContMDiffWithinAt I 𝓘(ℝ, TangentSpace I p) (minSmoothness ℝ 2)
      (riemannianLog I M p U) (riemannianExp I M p '' U) q :=
    ((h.contMDiffOn_riemannianLog.contMDiffAt (h.isOpen_image.mem_nhds hq)).of_le
      (by simp)).contMDiffWithinAt
  have key := VectorField.mpullbackWithin_mlieBracketWithin (I := I)
    (I' := 𝓘(ℝ, TangentSpace I p)) (f := riemannianLog I M p U)
    (V := constVectorField w₁) (W := constVectorField w₂)
    (s := riemannianExp I M p '' U) (t := Set.univ) (x₀ := q) (n := minSmoothness ℝ 2)
    hV hW h.isOpen_image.uniqueMDiffOn hlog hq le_rfl (by simp)
    (by rw [h.isOpen_image.interior_eq]; exact subset_closure hq)
  have hcw : ∀ w : TangentSpace I p,
      constVectorField w =
        (fun _ : TangentSpace I p ↦ (w : TangentSpace I p)) := fun w ↦ by
    funext z; rw [constVectorField_apply, NormedSpace.fromTangentSpace_symm_apply]
  have hconst : VectorField.mlieBracketWithin 𝓘(ℝ, TangentSpace I p)
      (constVectorField w₁) (constVectorField w₂) Set.univ =
      (0 : Π z : TangentSpace I p, TangentSpace 𝓘(ℝ, TangentSpace I p) z) := by
    rw [VectorField.mlieBracketWithin_univ, hcw w₁, hcw w₂]
    funext z
    exact VectorField.mlieBracket_const_model_space
      (𝕜 := ℝ) (F := TangentSpace I p) w₁ w₂ z
  rw [hconst] at key
  have hpull0 : VectorField.mpullbackWithin I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
      (0 : Π z : TangentSpace I p, TangentSpace 𝓘(ℝ, TangentSpace I p) z)
      (riemannianExp I M p '' U) q = 0 := by
    rw [VectorField.mpullbackWithin_apply]
    exact map_zero _
  rw [hpull0] at key
  have hEq : ∀ w : TangentSpace I p,
      EqOn (normalCoordinateField I M p U w)
        (VectorField.mpullbackWithin I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
          (constVectorField w) (riemannianExp I M p '' U))
        (riemannianExp I M p '' U) := fun w y hy ↦ by
    rw [normalCoordinateField_def, VectorField.mpullback_apply, VectorField.mpullbackWithin_apply,
      mfderivWithin_eq_mfderiv (h.isOpen_image.uniqueMDiffOn y hy)
        (((h.contMDiffOn_riemannianLog.contMDiffAt
          (h.isOpen_image.mem_nhds hy)).mdifferentiableAt (by simp)))]
  rw [← VectorField.mlieBracketWithin_of_isOpen (I := I) h.isOpen_image hq,
    VectorField.mlieBracketWithin_congr' (hEq w₁) (hEq w₂) hq]
  exact key.symm

omit [I.Boundaryless] [T2Space M] in
/-- Normal coordinate fields form a smooth local frame on `exp_p '' U`. -/
theorem isLocalFrameOn_normalCoordinateField {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    IsLocalFrameOn I E ∞ (fun i : Fin n ↦ normalCoordinateField I M p U (b i))
      (riemannianExp I M p '' U) where
  linearIndependent hq :=
    h.linearIndependent_normalCoordinateField b.orthonormal.linearIndependent hq
  generating {x} hq := by
    have hli := h.linearIndependent_normalCoordinateField b.orthonormal.linearIndependent hq
    apply (hli.span_eq_top_of_card_eq_finrank' ?_).ge
    rw [← Module.finrank_eq_card_basis b.toBasis]
    exact (TauCeti.finrank_tangentSpace (I := I) p).trans
      (TauCeti.finrank_tangentSpace (I := I) x).symm
  contMDiffOn i := h.contMDiffOn_normalCoordinateField (b i)

omit [I.Boundaryless] [T2Space M] in
/-- **Derivative of the normal volume density**: for every `q ∈ exp_p '' U` and `w ∈ T_q M`,
`w(j) = j(q) * ∑ k, (∇_w X_k)^k`, where `X_k = normalCoordinateField (b k)`. -/
theorem mvfderiv_normalVolDensity {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {q : M} (hq : q ∈ riemannianExp I M p '' U) (w : TangentSpace I q) :
    mvfderiv I (normalVolDensity p U b) q w =
      normalVolDensity p U b q *
        ∑ k : Fin n, (isLocalFrameOn_normalCoordinateField h b).coeff k q
          (CovariantDerivative.leviCivitaConnection I M
            (normalCoordinateField I M p U (b k)) q w) := by
  let hX := isLocalFrameOn_normalCoordinateField h b
  let X : Fin n → Π y : M, TangentSpace I y := fun i ↦ normalCoordinateField I M p U (b i)
  let G : M → Matrix (Fin n) (Fin n) ℝ := fun y ↦ Matrix.gram ℝ (fun i ↦ X i y)
  have hG_eq : ∀ y ∈ riemannianExp I M p '' U,
      normalVolDensity p U b y = Real.sqrt (G y).det := fun y hy ↦ by
    obtain ⟨v, hv, rfl⟩ := hy
    rw [normalVolDensity_def, h.riemannianLog_riemannianExp hv, riemannianJacobian_eq_sqrt_det_gram]
    congr 2; ext i j
    simp only [G, X, Matrix.gram_apply, OrthonormalBasis.coe_toBasis,
      h.normalCoordinateField_riemannianExp hv]
  have hG_pos : 0 < (G q).det :=
    (Matrix.posDef_gram_of_linearIndependent (hX.linearIndependent hq)).det_pos
  have hX_md : ∀ i : Fin n, MDiffAt (T% (X i)) q := fun i ↦
    h.mdifferentiableAt_normalCoordinateField (b i) hq
  have hG_entry_md : ∀ i j : Fin n,
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ G y i j) q := fun i j ↦ by
    have hcd : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ G y i j) (riemannianExp I M p '' U) :=
      ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        (h.contMDiffOn_normalCoordinateField (b i)) (h.contMDiffOn_normalCoordinateField (b j))
    exact (hcd.contMDiffAt (h.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
  have hG_entry_d : ∀ i j : Fin n, mvfderiv I (fun y ↦ G y i j) q w =
      ⟪CovariantDerivative.leviCivitaConnection I M (X i) q w, X j q⟫_ℝ +
        ⟪X i q, CovariantDerivative.leviCivitaConnection I M (X j) q w⟫_ℝ := fun i j ↦ by
    have hm := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend E w) (hX_md i) (hX_md j)
    simpa only [FiberBundle.extend_apply_self, G, Matrix.gram_apply] using hm
  let P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun k i ↦ hX.coeff k q (CovariantDerivative.leviCivitaConnection I M (X i) q w)
  have hexp : ∀ i : Fin n,
      CovariantDerivative.leviCivitaConnection I M (X i) q w = ∑ k : Fin n, P k i • X k q :=
    fun i ↦ by
      have h1 := hX.coeff_sum_eq (fun y ↦ CovariantDerivative.leviCivitaConnection I M (X i) y
        (FiberBundle.extend E w y)) hq
      simpa only [FiberBundle.extend_apply_self, P, X, Matrix.of_apply] using h1
  have hdG : (Matrix.of fun i j ↦ mvfderiv I (fun y ↦ G y i j) q w) = Pᵀ * G q + G q * P := by
    ext i j
    rw [Matrix.of_apply, hG_entry_d i j, hexp i, hexp j, sum_inner, inner_sum]
    simp [Matrix.mul_apply, G, real_inner_smul_left, real_inner_smul_right, mul_comm]
  have hdet_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (G y).det) q := by
    have hexp_d : (fun y ↦ (G y).det) = fun y ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G y (σ i) i := by
      funext y; rw [Matrix.det_apply]; simp [Units.smul_def]
    rw [hexp_d]
    have hcd : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G y (σ i) i)
        (riemannianExp I M p '' U) := by
      refine contMDiffOn_finsetSum fun σ _ ↦
        contMDiffOn_const.mul (contMDiffOn_finsetProd fun i _ ↦ ?_)
      exact ContMDiffOn.inner_bundle (IB := I) (F := E)
        (E := fun y : M ↦ TangentSpace I y) (b := id)
        (h.contMDiffOn_normalCoordinateField (b (σ i))) (h.contMDiffOn_normalCoordinateField (b i))
    exact (hcd.contMDiffAt (h.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
  have hdet_deriv : mvfderiv I (fun y ↦ (G y).det) q w =
      2 * (G q).det * ∑ k : Fin n, P k k := by
    rw [TauCeti.mvfderiv_det_apply hG_entry_md hG_pos.ne'.isUnit w, hdG, Matrix.mul_add,
      Matrix.trace_add, ← Matrix.mul_assoc, Matrix.trace_mul_comm ((G q)⁻¹ * Pᵀ) (G q),
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG_pos.ne'.isUnit, Matrix.one_mul,
      Matrix.trace_transpose, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG_pos.ne'.isUnit,
      Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply]; ring
  have hev : normalVolDensity p U b =ᶠ[𝓝 q] fun y ↦ Real.sqrt (G y).det :=
    Filter.eventually_of_mem (h.isOpen_image.mem_nhds hq) hG_eq
  rw [hev.mvfderiv_eq]
  have hsqrt := Real.hasDerivAt_sqrt hG_pos.ne'
  have hcomp := mvfderiv_comp_apply_of_differentiableAt (φ := Real.sqrt)
    (g := fun y ↦ (G y).det) hsqrt.differentiableAt hdet_md w
  rw [Function.comp_def, hsqrt.hasFDerivAt.fderiv, hdet_deriv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hcomp
  rw [hcomp, hG_eq q hq]
  have hsq : Real.sqrt (G q).det ≠ 0 := (Real.sqrt_pos.mpr hG_pos).ne'
  dsimp only [P, X, Matrix.of_apply]
  field_simp [hsq]
  rw [Real.sq_sqrt hG_pos.le, mul_comm]

omit [I.Boundaryless] [T2Space M] in
/-- **Divergence of a normal coordinate field**: `div(X_i) = X_i(j) / j` on `exp_p '' U`. -/
theorem divergence_normalCoordinateField {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (i : Fin n) {q : M} (hq : q ∈ riemannianExp I M p '' U) :
    divergence I (normalCoordinateField I M p U (b i)) q =
      mvfderiv I (normalVolDensity p U b) q (normalCoordinateField I M p U (b i) q) /
        normalVolDensity p U b q := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let hX := isLocalFrameOn_normalCoordinateField h b
  let X : Fin n → Π y : M, TangentSpace I y := fun k ↦ normalCoordinateField I M p U (b k)
  have hvol_pos : 0 < normalVolDensity p U b q := by
    obtain ⟨v, hv, rfl⟩ := hq
    rw [normalVolDensity_def, h.riemannianLog_riemannianExp hv]
    exact riemannianJacobian_riemannianExp_pos h b hv
  rw [mvfderiv_normalVolDensity h b hq (X i q), mul_div_cancel_left₀ _ hvol_pos.ne']
  rw [divergence_def, LinearMap.trace_eq_matrix_trace ℝ (hX.toBasisAt hq)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  refine sum_congr rfl fun k _ ↦ ?_
  have hcoe_k : hX.toBasisAt hq k = X k q := hX.toBasisAt_coe hq k
  have hcoeff_k : ∀ w : TangentSpace I q,
      (hX.toBasisAt hq).repr w k = hX.coeff k q w := fun w ↦ by
    simp [IsLocalFrameOn.coeff, hq]
  rw [hcoe_k, hcoeff_k]
  congr 1
  have ht : (CovariantDerivative.leviCivitaConnection I M).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I).torsion
  have htor := (CovariantDerivative.isTorsionFree_iff _).mp ht
    (h.mdifferentiableAt_normalCoordinateField (b k) hq)
    (h.mdifferentiableAt_normalCoordinateField (b i) hq)
  rw [mlieBracket_normalCoordinateField h (b k) (b i) hq] at htor
  exact sub_eq_zero.mp htor

private theorem mvfderiv_comp_normalRadialField {n : ℕ} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {p : M} {U : Set (TangentSpace I p)} (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) {v : TangentSpace I p} (hv : v ∈ U)
    {g : M → W} {G : TangentSpace I p → W}
    (hg : MDifferentiableAt I 𝓘(ℝ, W) g (riemannianExp I M p v))
    (hG : DifferentiableAt ℝ G v)
    (hev : ∀ᶠ z in 𝓝 v, g (riemannianExp I M p z) = G z) :
    mvfderiv I g (riemannianExp I M p v) (normalRadialField p U b (riemannianExp I M p v)) =
      fderiv ℝ G v v := by
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγ1 : γ 1 = riemannianExp I M p v := by simp [γ]
  have hγ_md : MDifferentiableAt 𝓘(ℝ) I γ 1 := by
    have h1 : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞
        (riemannianExp I M p) ((1 : ℝ) • v) := by
      simpa only [one_smul] using contMDiffAt_riemannianExp (h.subset_expDomain hv)
    exact (h1.comp 1 (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt).mdifferentiableAt
      (by simp)
  have h1 : MDifferentiableAt I 𝓘(ℝ, W) g (γ 1) := by rwa [hγ1]
  have hdm := hasDerivAt_comp_curve h1 (hasMFDerivAt_curveVelocity hγ_md)
  have hline : HasDerivAt (fun s : ℝ ↦ s • v) v (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hG1 : HasFDerivAt G (fderiv ℝ G v) ((1 : ℝ) • v) := by
    simpa only [one_smul] using hG.hasFDerivAt
  have hline_tend : Filter.Tendsto (fun s : ℝ ↦ s • v) (𝓝 (1 : ℝ)) (𝓝 v) := by
    simpa only [one_smul] using hline.continuousAt.tendsto
  have hdf : HasDerivAt (fun s : ℝ ↦ g (γ s)) (fderiv ℝ G v v) 1 :=
    (hG1.comp_hasDerivAt 1 hline).congr_of_eventuallyEq (hline_tend.eventually hev)
  have huniq : mvfderiv I g (γ 1) (curveVelocity I γ 1) = fderiv ℝ G v v := hdm.unique hdf
  have hvel : curveVelocity I γ 1 = normalRadialField p U b (riemannianExp I M p v) := by
    rw [h.curveVelocity_riemannianExp_smul_eq_normalCoordinateField
      (by simpa only [one_smul] using hv), one_smul, h.normalCoordinateField_riemannianExp hv,
      normalRadialField_riemannianExp h b hv]
  have hpt : mvfderiv I g (γ 1) (curveVelocity I γ 1) =
      mvfderiv I g (riemannianExp I M p v) (normalRadialField p U b (riemannianExp I M p v)) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, ← hvel]
    exact DFunLike.congr_fun (mfderiv_congr_point (I := I) (I' := 𝓘(ℝ, W)) (f := g) hγ1)
      (curveVelocity I γ 1)
  exact hpt.symm.trans huniq

/-- **Divergence of the radial vector field**: `div(V_rad)(exp_p v) = n + (Dj_v v) / j(v)`. -/
theorem divergence_normalRadialField {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {v : TangentSpace I p} (hv : v ∈ U) :
    divergence I (normalRadialField p U b) (riemannianExp I M p v) =
      (n : ℝ) +
        fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
          riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let q := riemannianExp I M p v
  have hq : q ∈ riemannianExp I M p '' U := mem_image_of_mem _ hv
  have hc_md : ∀ i : Fin n,
      MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ⟪b i, riemannianLog I M p U y⟫_ℝ) q :=
    fun i ↦ ((innerSL ℝ (b i)).differentiableAt.mdifferentiableAt).comp q
      ((h.contMDiffOn_riemannianLog.contMDiffAt (h.isOpen_image.mem_nhds hq)).mdifferentiableAt
        (by simp))
  have hX_md : ∀ i : Fin n, MDiffAt (T% (normalCoordinateField I M p U (b i))) q := fun i ↦
    h.mdifferentiableAt_normalCoordinateField (b i) hq
  have hrad_def : normalRadialField p U b =
      fun y ↦ ∑ i : Fin n, ((fun z ↦ ⟪b i, riemannianLog I M p U z⟫_ℝ) •
        normalCoordinateField I M p U (b i)) y := rfl
  rw [hrad_def,
    divergence_finsetSum I Finset.univ _ q (fun i _ ↦ (hc_md i).smul_section (hX_md i))]
  have hterm : ∀ i : Fin n,
      divergence I ((fun z ↦ ⟪b i, riemannianLog I M p U z⟫_ℝ) •
        normalCoordinateField I M p U (b i)) q =
      ⟪b i, v⟫_ℝ * (mvfderiv I (normalVolDensity p U b) q
        (normalCoordinateField I M p U (b i) q) / normalVolDensity p U b q) + 1 := fun i ↦ by
    have hsm := divergence_smul_function I (fun z ↦ ⟪b i, riemannianLog I M p U z⟫_ℝ)
      (normalCoordinateField I M p U (b i)) q (hc_md i) (hX_md i)
    rw [hsm, h.riemannianLog_riemannianExp hv, divergence_normalCoordinateField h b i hq]
    congr 1
    have hlog_md := (h.contMDiffOn_riemannianLog.contMDiffAt
      (h.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
    have hcomp := (innerSL ℝ (b i)).mvfderiv_comp_apply
      (v := normalCoordinateField I M p U (b i) q) hlog_md
    have hmf := h.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hv
    have hX_eq : normalCoordinateField I M p U (b i) q =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v (b i) :=
      h.normalCoordinateField_riemannianExp hv (b i)
    have hval : mvfderiv I (riemannianLog I M p U) q (normalCoordinateField I M p U (b i) q) =
        b i := by
      rw [hX_eq, mvfderiv_apply_eq_mfderiv_apply]
      exact DFunLike.congr_fun hmf (b i)
    change mvfderiv I (⇑(innerSL ℝ (b i)) ∘ riemannianLog I M p U) q _ = 1
    rw [hcomp, hval, innerSL_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  simp_rw [hterm, sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [add_comm]
  congr 1
  simp_rw [← mul_div_assoc, ← sum_div, ← smul_eq_mul, ← map_smul, ← map_sum]
  have hsum_vec : (∑ i : Fin n, ⟪b i, v⟫_ℝ • normalCoordinateField I M p U (b i) q) =
      normalRadialField p U b q := by
    simp only [normalRadialField, q, h.riemannianLog_riemannianExp hv]
  rw [hsum_vec, normalVolDensity_def, h.riemannianLog_riemannianExp hv]
  congr 1
  have hj_md : MDifferentiableAt I 𝓘(ℝ) (normalVolDensity p U b) (riemannianExp I M p v) :=
    ((contMDiffOn_normalVolDensity h b).contMDiffAt
      (h.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
  refine mvfderiv_comp_normalRadialField h b hv hj_md
    (((contDiffOn_riemannianJacobian_riemannianExp h b).contDiffAt
      (h.isOpen.mem_nhds hv)).differentiableAt (by simp)) ?_
  filter_upwards [h.isOpen.mem_nhds hv] with u hu
  simp only [normalVolDensity_def, h.riemannianLog_riemannianExp hu]

/-- **Gradient of squared radial distance**: by the Gauss lemma,
`mgradient I (‖log_p ·‖²) (exp_p v) = 2 • d(exp_p)_v v = 2 • V_rad(exp_p v)`. -/
theorem mgradient_normalDistSq {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {v : TangentSpace I p} (hv : v ∈ U) :
    mgradient I (normalDistSq p U) (riemannianExp I M p v) =
      (2 : ℝ) • normalRadialField p U b (riemannianExp I M p v) := by
  let q := riemannianExp I M p v
  have hq : q ∈ riemannianExp I M p '' U := mem_image_of_mem _ hv
  have hsurj :
      Function.Surjective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v) :=
    ((h.isLocalDiffeomorphOn ⟨v, hv⟩).isInvertible_mfderiv (by simp)).surjective
  refine ext_inner_right ℝ fun z ↦ ?_
  obtain ⟨w', rfl⟩ := hsurj z
  let w : TangentSpace I p := w'
  rw [inner_mgradient, normalRadialField_riemannianExp h b hv, real_inner_smul_left]
  have hgauss :
      ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v,
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w'⟫_ℝ = ⟪v, w⟫_ℝ :=
    inner_mfderiv_riemannianExp_radial (h.subset_expDomain hv)
  rw [hgauss]
  have hlog_md : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) q :=
    (h.contMDiffOn_riemannianLog.contMDiffAt (h.isOpen_image.mem_nhds hq)).mdifferentiableAt
      (by simp)
  have hsq : HasFDerivAt (fun u : TangentSpace I p ↦ ‖u‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ v) v := by
    have h1 := (hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)
    have h2 : (fun u : TangentSpace I p ↦ ‖u‖ ^ 2) = fun u ↦ ⟪u, u⟫_ℝ :=
      funext fun u ↦ (real_inner_self_eq_norm_sq u).symm
    rw [h2]
    refine h1.congr_fderiv ?_
    ext u
    simp [real_inner_comm, two_mul]
  have hsq_at : HasFDerivAt (fun u : TangentSpace I p ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ v)
      (riemannianLog I M p U q) := by
    rwa [h.riemannianLog_riemannianExp hv]
  have hcomp := mvfderiv_comp_apply_of_differentiableAt
    (φ := fun u : TangentSpace I p ↦ ‖u‖ ^ 2)
    (g := riemannianLog I M p U) hsq_at.differentiableAt hlog_md
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)
  have hval : mvfderiv I (riemannianLog I M p U) q
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) = w := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    exact DFunLike.congr_fun (h.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hv) w
  change mvfderiv I ((fun u : TangentSpace I p ↦ ‖u‖ ^ 2) ∘ riemannianLog I M p U) q
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) = _
  rw [hcomp, hval, hsq_at.fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- **Laplace–Beltrami operator of squared radial distance**:
`Δ_LB (‖log_p ·‖²) (exp_p v) = 2 * n + 2 * (Dj_v v) / j(v)`. -/
theorem laplaceBeltrami_normalDistSq {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    {v : TangentSpace I p} (hv : v ∈ U) :
    laplaceBeltrami I (normalDistSq p U) (riemannianExp I M p v) =
      2 * (n : ℝ) +
        2 * (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
          riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let q := riemannianExp I M p v
  have hq : q ∈ riemannianExp I M p '' U := mem_image_of_mem _ hv
  have hrad_md : MDiffAt (T% (normalRadialField p U b)) q := by
    have hcd : ContMDiffOn I I.tangent ∞ (T% (normalRadialField p U b))
        (riemannianExp I M p '' U) := by
      intro y hy
      refine (ContMDiffAt.sum_section fun i _ ↦ ?_).contMDiffWithinAt
      have hc : ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ ⟪b i, riemannianLog I M p U z⟫_ℝ) y :=
        ((innerSL ℝ (b i)).contDiff.contMDiff.contMDiffAt).comp y
          (h.contMDiffOn_riemannianLog.contMDiffAt (h.isOpen_image.mem_nhds hy))
      exact hc.smul_section ((h.contMDiffOn_normalCoordinateField (b i)).contMDiffAt
        (h.isOpen_image.mem_nhds hy))
    exact (hcd.contMDiffAt (h.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
  have hev : (fun y ↦ (mgradient I (normalDistSq p U) y : E)) =ᶠ[𝓝 q]
      fun y ↦ (((2 : ℝ) • normalRadialField p U b) y : E) := by
    filter_upwards [h.isOpen_image.mem_nhds hq] with y hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact congrArg id (mgradient_normalDistSq h b hu)
  have hevT : (T% (mgradient I (normalDistSq p U))) =ᶠ[𝓝 q]
      (T% ((2 : ℝ) • normalRadialField p U b)) :=
    hev.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy
  have h2md : MDiffAt (T% ((2 : ℝ) • normalRadialField p U b)) q :=
    (mdifferentiableAt_const (c := (2 : ℝ))).smul_section hrad_md
  have hcov_eq := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq (h2md.congr_of_eventuallyEq hevT) h2md Filter.univ_mem hev
  rw [laplaceBeltrami_def, divergence_def, hcov_eq, ← divergence_def,
    divergence_smul I 2 _ q hrad_md, divergence_normalRadialField h b hv]
  ring

end NormalVolumeAndDistance

/-! ### 2. Exact heat-operator conjugation identity -/

section HeatConjugation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Euclidean-type heat Gaussian `p_t(q) = (4π t)^{-2k} exp(-‖log_p q‖² / (4t))` on a
normal neighbourhood in dimension `4k`. -/
def normalHeatGaussian (k : ℕ) (p : M) (U : Set (TangentSpace I p)) (t : ℝ) (q : M) : ℝ :=
  ((4 * Real.pi * t) ^ (2 * k))⁻¹ * Real.exp (-normalDistSq p U q / (4 * t))

omit [I.Boundaryless] [T2Space M] in
theorem normalHeatGaussian_def (k : ℕ) (p : M) (U : Set (TangentSpace I p)) (t : ℝ) (q : M) :
    normalHeatGaussian k p U t q =
      ((4 * Real.pi * t) ^ (2 * k))⁻¹ * Real.exp (-normalDistSq p U q / (4 * t)) := by rfl

/-- The inverse square root of the normal volume density, `j(log_p q)^{-1/2}`. -/
def normalVolInvSqrt {n : ℕ} (p : M) (U : Set (TangentSpace I p))
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) (q : M) : ℝ :=
  (Real.sqrt (normalVolDensity p U b q))⁻¹

omit [I.Boundaryless] [T2Space M] in
theorem normalVolInvSqrt_def {n : ℕ} (p : M) (U : Set (TangentSpace I p))
    (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) (q : M) :
    normalVolInvSqrt p U b q = (Real.sqrt (normalVolDensity p U b q))⁻¹ := by rfl

/-- The Hodge Laplacian in the radially parallel frame conjugated by `j^{-1/2}`, expressed in normal
coordinates `v ∈ T_p M`:
`(L u)(v) = j(v)^{1/2} • Δ_F (j^{-1/2} • (u ∘ log_p)) (exp_p v)`. -/
def normalConjLaplacian {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (u : TangentSpace I p → ExteriorSpace n) (v : TangentSpace I p) : ExteriorSpace n :=
  Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v) •
    frameHodgeLaplacian (radialParallelFrame h b)
      (fun q ↦ normalVolInvSqrt p U b q • u (riemannianLog I M p U q))
      (riemannianExp I M p v)

theorem normalConjLaplacian_def {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p))
    (u : TangentSpace I p → ExteriorSpace n) (v : TangentSpace I p) :
    normalConjLaplacian h b u v =
      Real.sqrt (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v) •
        frameHodgeLaplacian (radialParallelFrame h b)
          (fun q ↦ normalVolInvSqrt p U b q • u (riemannianLog I M p U q))
          (riemannianExp I M p v) := by rfl

omit [I.Boundaryless] [T2Space M] in
/-- Smoothness of `normalHeatGaussian k p U t` on `exp_p '' U`. -/
theorem contMDiffOn_normalHeatGaussian (k : ℕ) {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (t : ℝ) :
    ContMDiffOn I 𝓘(ℝ) ∞ (normalHeatGaussian k p U t) (riemannianExp I M p '' U) := by
  refine contMDiffOn_const.mul ?_
  exact Real.contDiff_exp.contMDiff.comp_contMDiffOn
    ((contMDiffOn_normalDistSq h).neg.div_const (4 * t))

/-- Smoothness of `normalVolInvSqrt p U b` on `exp_p '' U`. -/
theorem contMDiffOn_normalVolInvSqrt {n : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I p)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (normalVolInvSqrt p U b) (riemannianExp I M p '' U) := by
  intro q hq
  obtain ⟨v, hv, rfl⟩ := hq
  have hpos : 0 < normalVolDensity p U b (riemannianExp I M p v) := by
    rw [normalVolDensity_def, h.riemannianLog_riemannianExp hv]
    exact riemannianJacobian_riemannianExp_pos h b hv
  have hsqrt_cd : ContMDiffWithinAt I 𝓘(ℝ) ∞
      (fun y ↦ Real.sqrt (normalVolDensity p U b y)) (riemannianExp I M p '' U)
      (riemannianExp I M p v) :=
    (Real.contDiffAt_sqrt hpos.ne').comp_contMDiffWithinAt
      (contMDiffOn_normalVolDensity h b _ (mem_image_of_mem _ hv))
  exact hsqrt_cd.inv₀ (Real.sqrt_pos.mpr hpos).ne'

omit [I.Boundaryless] [T2Space M] in
/-- Time derivative of `normalHeatGaussian k p U · q`. -/
theorem hasDerivAt_normalHeatGaussian (k : ℕ) (p : M) (U : Set (TangentSpace I p))
    {t : ℝ} (ht : 0 < t) (q : M) :
    HasDerivAt (fun s : ℝ ↦ normalHeatGaussian k p U s q)
      (normalHeatGaussian k p U t q *
        (-(2 * (k : ℝ)) / t + normalDistSq p U q / (4 * t ^ 2))) t := by
  have h4πt : 4 * Real.pi * t ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ ((4 * Real.pi * s) ^ (2 * k))⁻¹)
      (((4 * Real.pi * t) ^ (2 * k))⁻¹ * (-(2 * (k : ℝ)) / t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s) (4 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
    have hp := (hlin.pow (2 * k)).inv (pow_ne_zero (2 * k) h4πt)
    refine hp.congr_deriv ?_
    cases k with
    | zero => simp
    | succ m =>
      have hne : (4 * Real.pi * t) ^ (2 * (m + 1)) ≠ 0 := pow_ne_zero _ h4πt
      have hpow_succ : (4 * Real.pi * t) ^ (2 * (m + 1)) =
          (4 * Real.pi * t) ^ (2 * (m + 1) - 1) * (4 * Real.pi * t) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      simp only [Pi.pow_apply]
      push_cast
      field_simp [hne, h4πt, ht.ne']
      rw [hpow_succ]
      ring
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-normalDistSq p U q / (4 * s)))
      (Real.exp (-normalDistSq p U q / (4 * t)) * (normalDistSq p U q / (4 * t ^ 2))) t := by
    have h4s : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have hdiv := (hasDerivAt_const t (-normalDistSq p U q)).div h4s (by positivity)
    have hexp := hdiv.exp
    refine hexp.congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp [ht.ne']
    ring
  refine (h1.mul h2).congr_deriv ?_
  simp only [normalHeatGaussian_def]
  ring

/-- **Exact heat-operator conjugation identity**:
in a smooth radially parallel orthonormal frame on a `4k`-dimensional manifold, for `t > 0` and
smooth `u`,
`∂_t(p_t • j^{-1/2} • u) + Δ_F(p_t • j^{-1/2} • u)` equals
`p_t • j^{-1/2} • (∂_t u + t⁻¹ D_v u + L u)`. -/
theorem frameHodgeLaplacian_gaussian_mul {k : ℕ} {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (b : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I p))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hsub : Metric.ball (0 : TangentSpace I p) r₁ ⊆ U)
    (hF : IsLocalFrameOn I E ∞ (radialParallelFrame h b)
      (riemannianExp I M p '' Metric.ball 0 r₁))
    {u : ℝ → TangentSpace I p → ExteriorSpace (4 * k)}
    {t : ℝ} (ht : 0 < t) {v : TangentSpace I p} (hv : v ∈ Metric.ball 0 r₁)
    (hu_space : ContDiffOn ℝ ∞ (u t) (Metric.ball 0 r₁))
    {u' : ExteriorSpace (4 * k)} (hu_time : HasDerivAt (fun s ↦ u s v) u' t) :
    let q := riemannianExp I M p v
    let F := radialParallelFrame h b
    let dt : ExteriorSpace (4 * k) :=
      (normalHeatGaussian k p U t q *
          (-(2 * (k : ℝ)) / t + normalDistSq p U q / (4 * t ^ 2))) •
        (normalVolInvSqrt p U b q • u t v) +
      normalHeatGaussian k p U t q • (normalVolInvSqrt p U b q • u')
    HasDerivAt
        (fun s ↦ normalHeatGaussian k p U s q • normalVolInvSqrt p U b q • u s v) dt t ∧
    dt + frameHodgeLaplacian F (fun y ↦ normalHeatGaussian k p U t y •
        normalVolInvSqrt p U b y • u t (riemannianLog I M p U y)) q =
      normalHeatGaussian k p U t q • normalVolInvSqrt p U b q •
        (u' + t⁻¹ • fderiv ℝ (u t) v v + normalConjLaplacian h b (u t) v) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro q F dt
  have hdt : HasDerivAt
      (fun s ↦ normalHeatGaussian k p U s q • normalVolInvSqrt p U b q • u s v) dt t := by
    have h1 := hasDerivAt_normalHeatGaussian k p U ht q
    have h2 := hu_time.const_smul (normalVolInvSqrt p U b q)
    exact (h1.smul h2).congr_deriv (add_comm _ _)
  refine ⟨hdt, ?_⟩
  let V := riemannianExp I M p '' Metric.ball 0 r₁
  have hVopen : IsOpen V := (h.ball hsub hr₁).isOpen_image
  have hsub_img : V ⊆ riemannianExp I M p '' U := image_mono hsub
  have hvU : v ∈ U := hsub hv
  have hqv : q ∈ V := mem_image_of_mem _ hv
  have hqU : q ∈ riemannianExp I M p '' U := hsub_img hqv
  have horth : ∀ y ∈ V, Orthonormal ℝ (fun i ↦ F i y) :=
    fun y hy ↦ orthonormal_radialParallelFrame h b (hsub_img hy)
  let φ : M → ℝ := normalHeatGaussian k p U t
  let ψ : M → ℝ := normalVolInvSqrt p U b
  let w : M → ExteriorSpace (4 * k) := fun y ↦ u t (riemannianLog I M p U y)
  have hφ_cd : ContMDiffOn I 𝓘(ℝ) ∞ φ V :=
    (contMDiffOn_normalHeatGaussian k h t).mono hsub_img
  have hψ_cd : ContMDiffOn I 𝓘(ℝ) ∞ ψ V := (contMDiffOn_normalVolInvSqrt h b).mono hsub_img
  have hw_cd : ContMDiffOn I 𝓘(ℝ, ExteriorSpace (4 * k)) ∞ w V :=
    (contMDiffOn_iff_contDiffOn.mpr hu_space).comp (h.contMDiffOn_riemannianLog.mono hsub_img)
      (by
        rintro _ ⟨z, hz, rfl⟩
        change riemannianLog I M p U (riemannianExp I M p z) ∈ Metric.ball 0 r₁
        rwa [h.riemannianLog_riemannianExp (hsub hz)])
  have hprod := frameHodgeLaplacian_smul hVopen hF horth hφ_cd (hψ_cd.smul hw_cd) hqv
  have hlogq : riemannianLog I M p U q = v := h.riemannianLog_riemannianExp hvU
  have hj_pos : 0 < riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v :=
    riemannianJacobian_riemannianExp_pos h b hvU
  have hj_eq : normalVolDensity p U b q =
      riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v := by
    rw [normalVolDensity_def, hlogq]
  have hρ_eq : normalDistSq p U q = ‖v‖ ^ 2 := by rw [normalDistSq_def, hlogq]
  -- Compute `mvfderiv I φ q` and `laplaceBeltrami I φ q`.
  have hφ_grad : ∀ y ∈ V, mgradient I φ y =
      (-(φ y / (2 * t))) • normalRadialField p U b y := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hy
    have hzU : z ∈ U := hsub hz
    have hρ_md : MDifferentiableAt I 𝓘(ℝ) (normalDistSq p U) (riemannianExp I M p z) :=
      ((contMDiffOn_normalDistSq h).contMDiffAt
        (h.isOpen_image.mem_nhds (mem_image_of_mem _ hzU))).mdifferentiableAt (by simp)
    let g : ℝ → ℝ := fun s ↦ ((4 * Real.pi * t) ^ (2 * k))⁻¹ * Real.exp (-s / (4 * t))
    have hg : HasDerivAt g (-(g (normalDistSq p U (riemannianExp I M p z)) / (4 * t)))
        (normalDistSq p U (riemannianExp I M p z)) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s / (4 * t)) (-1 / (4 * t))
          (normalDistSq p U (riemannianExp I M p z)) :=
        (hasDerivAt_id _).neg.div_const (4 * t)
      refine ((h1.exp).const_mul ((4 * Real.pi * t) ^ (2 * k))⁻¹).congr_deriv ?_
      simp only [g]; ring
    refine ext_inner_right ℝ fun ξ ↦ ?_
    rw [inner_mgradient]
    have hcomp := mvfderiv_comp_apply_of_differentiableAt (φ := g) (g := normalDistSq p U)
      hg.differentiableAt hρ_md ξ
    rw [Function.comp_def, hg.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul] at hcomp
    change mvfderiv I (fun x ↦ g (normalDistSq p U x)) (riemannianExp I M p z) ξ = _
    rw [hcomp, ← inner_mgradient, mgradient_normalDistSq h b hzU, real_inner_smul_left,
      real_inner_smul_left]
    simp only [φ, normalHeatGaussian_def, g]; ring
  have hφ_mvf : ∀ i : Fin (4 * k),
      mvfderiv I φ q (F i q) = -(φ q / (2 * t)) * ⟪b i, v⟫_ℝ := fun i ↦ by
    rw [← inner_mgradient, hφ_grad q hqv, real_inner_smul_left,
      normalRadialField_riemannianExp h b hvU,
      mfderiv_riemannianExp_self_eq_sum_radialParallelFrame h b hvU, sum_inner]
    simp_rw [real_inner_smul_left]
    change -(φ q / (2 * t)) * ∑ x : Fin (4 * k), ⟪b x, v⟫_ℝ * ⟪F x q, F i q⟫_ℝ = _
    simp only [orthonormal_iff_ite.mp (horth q hqv), mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hφ_lap : laplaceBeltrami I φ q =
      -(2 * (k : ℝ) / t) * φ q + (normalDistSq p U q / (4 * t ^ 2)) * φ q -
        (φ q / (2 * t)) *
          (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
            riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v) := by
    have hrad_md : MDiffAt (T% (normalRadialField p U b)) q := by
      have hcd : ContMDiffOn I I.tangent ∞ (T% (normalRadialField p U b))
          (riemannianExp I M p '' U) := by
        intro y hy
        refine (ContMDiffAt.sum_section fun i _ ↦ ?_).contMDiffWithinAt
        have hc :
            ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ ⟪b i, riemannianLog I M p U z⟫_ℝ) y :=
          ((innerSL ℝ (b i)).contDiff.contMDiff.contMDiffAt).comp y
            (h.contMDiffOn_riemannianLog.contMDiffAt (h.isOpen_image.mem_nhds hy))
        exact hc.smul_section ((h.contMDiffOn_normalCoordinateField (b i)).contMDiffAt
          (h.isOpen_image.mem_nhds hy))
      exact (hcd.contMDiffAt (h.isOpen_image.mem_nhds hqU)).mdifferentiableAt (by simp)
    have hsc_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ -(φ y / (2 * t))) q :=
      (((hφ_cd.div_const (2 * t)).neg).contMDiffAt
        (hVopen.mem_nhds hqv)).mdifferentiableAt (by simp)
    have hev : (fun y ↦ (mgradient I φ y : E)) =ᶠ[𝓝 q]
        fun y ↦ (((fun z ↦ -(φ z / (2 * t))) • normalRadialField p U b) y : E) :=
      Filter.eventually_of_mem (hVopen.mem_nhds hqv) hφ_grad
    have hevT : (T% (mgradient I φ)) =ᶠ[𝓝 q]
        (T% ((fun z ↦ -(φ z / (2 * t))) • normalRadialField p U b)) :=
      hev.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy
    have hprod_md : MDiffAt (T% ((fun z ↦ -(φ z / (2 * t))) • normalRadialField p U b)) q :=
      hsc_md.smul_section hrad_md
    have hcov_eq := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
      |>.congr_of_eventuallyEq (hprod_md.congr_of_eventuallyEq hevT)
        hprod_md Filter.univ_mem hev
    rw [laplaceBeltrami_def, divergence_def, hcov_eq, ← divergence_def,
      divergence_smul_function I _ _ q hsc_md hrad_md, divergence_normalRadialField h b hvU]
    have hmvf_sc : mvfderiv I (fun z ↦ -(φ z / (2 * t))) q (normalRadialField p U b q) =
        -(1 / (2 * t)) * mvfderiv I φ q (normalRadialField p U b q) := by
      have hfn : (fun z ↦ -(φ z / (2 * t))) = (-(1 / (2 * t))) • φ := by
        funext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hfn, mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    rw [hmvf_sc, ← inner_mgradient, hφ_grad q hqv, real_inner_smul_left,
      normalRadialField_riemannianExp h b hvU, inner_mfderiv_riemannianExp_radial
        (h.subset_expDomain hvU), real_inner_self_eq_norm_sq, ← hρ_eq]
    push_cast
    field_simp [ht.ne']
    ring
  -- Compute the cross term using radial gauge.
  have hcross : (2 : ℝ) • ∑ i : Fin (4 * k),
        mvfderiv I φ q (F i q) • frameExtCovDeriv F i (fun y ↦ ψ y • w y) q =
      (φ q / (2 * t) *
          (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
            riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v)) •
        (ψ q • u t v) -
      (φ q * ψ q * t⁻¹) • fderiv ℝ (u t) v v := by
    simp_rw [hφ_mvf]
    have hpull : (2 : ℝ) • ∑ i : Fin (4 * k),
          (-(φ q / (2 * t)) * ⟪b i, v⟫_ℝ) •
            frameExtCovDeriv F i (fun y ↦ ψ y • w y) q =
        (-(φ q / t)) • ∑ i : Fin (4 * k),
          ⟪b i, v⟫_ℝ • frameExtCovDeriv F i (fun y ↦ ψ y • w y) q := by
      rw [smul_sum, smul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1; field_simp [ht.ne']
    rw [hpull]
    have hrad_cov : ∑ i : Fin (4 * k),
          ⟪b i, v⟫_ℝ • frameExtCovDeriv F i (fun y ↦ ψ y • w y) q =
        mvfderiv I (fun y ↦ ψ y • w y) q (normalRadialField p U b q) := by
      simp_rw [frameExtCovDeriv_def, smul_add, sum_add_distrib]
      have hso_zero : (∑ i : Fin (4 * k), ⟪b i, v⟫_ℝ •
          soAction (fun r s ↦ frameConn F i r s q) (ψ q • w q)) = 0 := by
        simp only [soAction_def, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum, smul_smul]
        rw [sum_comm]
        refine sum_eq_zero fun r _ ↦ ?_
        rw [sum_comm]
        refine sum_eq_zero fun s _ ↦ ?_
        rw [← sum_smul, radialParallelFrame_radial_gauge h b hr₁ hsub hF hv r s, zero_smul]
      rw [hso_zero, add_zero, normalRadialField_riemannianExp h b hvU,
        mfderiv_riemannianExp_self_eq_sum_radialParallelFrame h b hvU, map_sum]
      simp_rw [map_smul]; rfl
    rw [hrad_cov]
    have hψ_md : MDifferentiableAt I 𝓘(ℝ) ψ q :=
      (hψ_cd.contMDiffAt (hVopen.mem_nhds hqv)).mdifferentiableAt (by simp)
    have hw_md : MDifferentiableAt I 𝓘(ℝ, ExteriorSpace (4 * k)) w q :=
      (hw_cd.contMDiffAt (hVopen.mem_nhds hqv)).mdifferentiableAt (by simp)
    rw [mvfderiv_fun_smul hψ_md hw_md, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply]
    -- Differentiate `ψ = (√ ∘ jM)⁻¹` along `V_rad`.
    have hψ_rad : mvfderiv I ψ q (normalRadialField p U b q) =
        -(1 / 2 : ℝ) * ψ q *
          (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
            riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v) := by
      have hvol_md : MDifferentiableAt I 𝓘(ℝ) (normalVolDensity p U b) q :=
        ((contMDiffOn_normalVolDensity h b).contMDiffAt
          (h.isOpen_image.mem_nhds hqU)).mdifferentiableAt (by simp)
      have hsqrt_pos : 0 < Real.sqrt (normalVolDensity p U b q) :=
        Real.sqrt_pos.mpr (by rw [hj_eq]; exact hj_pos)
      have hd_g : HasDerivAt (fun x : ℝ ↦ (Real.sqrt x)⁻¹)
          (-(1 / 2 : ℝ) * (Real.sqrt (normalVolDensity p U b q))⁻¹ / normalVolDensity p U b q)
          (normalVolDensity p U b q) := by
        have h1 := (Real.hasDerivAt_sqrt (by rw [hj_eq]; exact hj_pos.ne')).inv hsqrt_pos.ne'
        refine h1.congr_deriv ?_
        have hsq : Real.sqrt (normalVolDensity p U b q) ^ 2 = normalVolDensity p U b q :=
          Real.sq_sqrt (by rw [hj_eq]; exact hj_pos.le)
        have hvol_ne : normalVolDensity p U b q ≠ 0 := by rw [hj_eq]; exact hj_pos.ne'
        field_simp [hsqrt_pos.ne', hvol_ne]
        rw [hsq]
      have hcomp := mvfderiv_comp_apply_of_differentiableAt
        (φ := fun x : ℝ ↦ (Real.sqrt x)⁻¹)
        (g := normalVolDensity p U b) hd_g.differentiableAt hvol_md (normalRadialField p U b q)
      rw [Function.comp_def, hd_g.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul] at hcomp
      change mvfderiv I (fun y ↦ (Real.sqrt (normalVolDensity p U b y))⁻¹) q
        (normalRadialField p U b q) = _
      rw [hcomp]
      have hj_rad : mvfderiv I (normalVolDensity p U b) q (normalRadialField p U b q) =
          fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v := by
        refine mvfderiv_comp_normalRadialField h b hvU hvol_md
          (((contDiffOn_riemannianJacobian_riemannianExp h b).contDiffAt
            (h.isOpen.mem_nhds hvU)).differentiableAt (by simp)) ?_
        filter_upwards [h.isOpen.mem_nhds hvU] with z hz
        simp only [normalVolDensity_def, h.riemannianLog_riemannianExp hz]
      rw [hj_rad, hj_eq]
      simp only [ψ, normalVolInvSqrt_def, hj_eq]
      ring
    -- Differentiate `w = u t ∘ log_p` along `V_rad`.
    have hw_rad : mvfderiv I w q (normalRadialField p U b q) = fderiv ℝ (u t) v v := by
      refine mvfderiv_comp_normalRadialField h b hvU hw_md
        ((hu_space.contDiffAt (Metric.isOpen_ball.mem_nhds hv)).differentiableAt (by simp)) ?_
      filter_upwards [h.isOpen.mem_nhds hvU] with z hz
      simp only [w, h.riemannianLog_riemannianExp hz]
    rw [hψ_rad, hw_rad]
    have hwq : w q = u t v := by simp only [w, hlogq]
    rw [hwq, smul_add, smul_smul, smul_smul, smul_smul, add_comm, sub_eq_add_neg, ← neg_smul]
    congr 1
    · congr 1; ring
    · congr 1; field_simp [ht.ne']
  -- Combine all terms and cancel `2k/t`, `ρ/(4t²)`, and `Dj_v v / (2 t j)`.
  have hconj : φ q • frameHodgeLaplacian F (fun y ↦ ψ y • w y) q =
      φ q • ψ q • normalConjLaplacian h b (u t) v := by
    rw [normalConjLaplacian_def, smul_smul (ψ q),
      show ψ q * Real.sqrt (riemannianJacobian (I := I)
        b.toBasis (riemannianExp I M p) v) = 1 from by
      simp only [ψ, normalVolInvSqrt_def, hj_eq]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hj_pos).ne', one_smul]
  have hprod' : frameHodgeLaplacian F (fun y ↦ φ y • ψ y • w y) q =
      φ q • frameHodgeLaplacian F (fun y ↦ ψ y • w y) q -
        (2 : ℝ) • ∑ i : Fin (4 * k),
          mvfderiv I φ q (F i q) • frameExtCovDeriv F i (fun y ↦ ψ y • w y) q -
        laplaceBeltrami I φ q • (ψ q • w q) := hprod
  change dt + frameHodgeLaplacian F (fun y ↦ φ y • ψ y • w y) q =
    φ q • ψ q • (u' + t⁻¹ • fderiv ℝ (u t) v v + normalConjLaplacian h b (u t) v)
  rw [hprod', hconj, hcross, hφ_lap]
  have hwq : w q = u t v := by simp only [w, hlogq]
  rw [hwq]
  have hdt_eq : dt =
      (φ q * (-(2 * (k : ℝ)) / t + normalDistSq p U q / (4 * t ^ 2))) • (ψ q • u t v) +
        φ q • (ψ q • u') := rfl
  rw [hdt_eq]
  simp only [smul_add, smul_smul]
  have hcancel :
      (φ q * (-(2 * (k : ℝ)) / t + normalDistSq p U q / (4 * t ^ 2))) * ψ q -
        (φ q / (2 * t) *
          (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
            riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v)) * ψ q -
        (-(2 * (k : ℝ) / t) * φ q + (normalDistSq p U q / (4 * t ^ 2)) * φ q -
          (φ q / (2 * t)) *
            (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
              riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v)) * ψ q = 0 := by
    ring
  have hrearr :
      ((φ q * (-(2 * (k : ℝ)) / t + normalDistSq p U q / (4 * t ^ 2))) * ψ q) • u t v +
        (φ q * ψ q) • u' +
        ((φ q * ψ q) • normalConjLaplacian h b (u t) v -
          (((φ q / (2 * t) *
              (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
                riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v)) * ψ q) • u t v -
            (φ q * ψ q * t⁻¹) • fderiv ℝ (u t) v v) -
          ((-(2 * (k : ℝ) / t) * φ q + (normalDistSq p U q / (4 * t ^ 2)) * φ q -
              (φ q / (2 * t)) *
                (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
                  riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v)) * ψ q) •
            u t v) =
      (((φ q * (-(2 * (k : ℝ)) / t + normalDistSq p U q / (4 * t ^ 2))) * ψ q -
          (φ q / (2 * t) *
            (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
              riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v)) * ψ q -
          (-(2 * (k : ℝ) / t) * φ q + (normalDistSq p U q / (4 * t ^ 2)) * φ q -
            (φ q / (2 * t)) *
              (fderiv ℝ (riemannianJacobian (I := I) b.toBasis (riemannianExp I M p)) v v /
                riemannianJacobian (I := I) b.toBasis (riemannianExp I M p) v)) * ψ q) •
          u t v) +
        ((φ q * ψ q) • u' + (φ q * (ψ q * t⁻¹)) • fderiv ℝ (u t) v v +
          (φ q * ψ q) • normalConjLaplacian h b (u t) v) := by
    rw [sub_smul, sub_smul, show φ q * (ψ q * t⁻¹) = φ q * ψ q * t⁻¹ by ring]
    abel
  rw [hrearr, hcancel, zero_smul, zero_add]

end HeatConjugation

end TauCeti

end
