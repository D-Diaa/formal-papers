/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.InteriorEvansKrylov
public import PaperLib.Analysis.NonlinearPotentialPDE.KrylovBoundaryHolder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotation Geometry and Boundary Jet Identities on the Unit Ball

This module develops the planar-rotation machinery and boundary second-jet identities on the unit
ball `B₁(0) ⊆ ℝ^{n+1}` used by both the global boundary Evans–Krylov estimate (`BallEvansKrylov`)
and the a priori boundary `C²` bounds for the `k`-Hessian equation (`BallHessianSolver`).

## Main declarations

* `TauCeti.PDE.rotGen`, `TauCeti.PDE.rotMap`: infinitesimal rotation generators
  `J_{ij} x = x_j e_i - x_i e_j` and planar orthogonal isometries `R_{ij}(θ) : E ≃ₗᵢ[ℝ] E`.
* `TauCeti.PDE.sub_inner_smul_eq_sum_rotGen`: exact tangent projection decomposition
  `w - ⟪w, q⟫ q = ∑ i j, (q_j w_i) • J_{ij} q` on `∂B₁(0)`.
* `TauCeti.PDE.conjBilin`: orthogonal conjugation of continuous bilinear forms.
* `TauCeti.PDE.rotDeriv`: angular derivative `x ↦ Dv x (rotGen i j x)`.
* `TauCeti.PDE.sum_gradMat_fderiv_fderiv_rotDeriv`: differentiating an orthogonally invariant
  fully nonlinear PDE `G(D²v) = g` along `rotMap i j θ` yields the exact linearized PDE
  `∑ a b, (gradMat G (D²v x)) a b * ∂_a ∂_b (rotDeriv (fderiv ℝ v) i j) x = Dg x (rotGen i j x)`.
* `TauCeti.PDE.ball_jet_tangential_fderiv_eq_zero`,
  `TauCeti.PDE.ball_jet_tangential_secondFDeriv_eq`,
  `TauCeti.PDE.ball_jet_tangential_secondFDeriv_bilin`,
  `TauCeti.PDE.tendsto_rotDeriv_div_ballDist`: boundary first- and second-jet identities on
  `closedBall 0 1` for a continuous jet `(h, Dh, D2h)` vanishing on `sphere 0 1`, requiring no
  differentiability across `∂B₁(0)`.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

/-! ### 1. Infinitesimal Rotation Generators and Planar Rotations -/

/-- Infinitesimal generator of planar rotation in the `(i, j)` coordinate plane:
`rotGen i j x = x_j e_i - x_i e_j`. -/
@[expose] def rotGen (i j : Fin (n + 1)) : E →L[ℝ] E :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i (1 : ℝ)) -
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.single j (1 : ℝ))

@[simp] theorem rotGen_apply (i j : Fin (n + 1)) (x : E) :
    rotGen i j x = x j • EuclideanSpace.single i (1 : ℝ) -
      x i • EuclideanSpace.single j (1 : ℝ) := rfl

@[simp] theorem rotGen_self (i : Fin (n + 1)) : rotGen i i = 0 := by
  ext x; simp [rotGen]

theorem rotGen_skew (i j : Fin (n + 1)) : rotGen j i = -rotGen i j := by
  ext x; simp [rotGen]

theorem inner_rotGen_skew (i j : Fin (n + 1)) (x y : E) :
    ⟪rotGen i j x, y⟫ = -⟪x, rotGen i j y⟫ := by
  simp only [rotGen_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial]
  ring

theorem inner_rotGen_self (i j : Fin (n + 1)) (x : E) :
    ⟪rotGen i j x, x⟫ = 0 := by
  have h := inner_rotGen_skew i j x x
  rw [real_inner_comm x (rotGen i j x)] at h
  rw [real_inner_comm]
  linarith

theorem inner_self_rotGen (i j : Fin (n + 1)) (x : E) :
    ⟪x, rotGen i j x⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_rotGen_self i j x

theorem norm_rotGen_apply_le (i j : Fin (n + 1)) (x : E) : ‖rotGen i j x‖ ≤ ‖x‖ := by
  by_cases hij : i = j
  · subst hij; simp
  · have hsq : ‖rotGen i j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ k : Fin (n + 1),
          ‖(rotGen i j x) k‖ ^ 2 =
            if k = i then ‖x j‖ ^ 2 else if k = j then ‖x i‖ ^ 2 else 0 := fun k => by
        simp only [rotGen_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hij]
          · simp [hki, hkj]
      simp_rw [hcoord]
      rw [Finset.sum_ite, Finset.sum_ite]
      have h1 : (Finset.univ.filter fun k : Fin (n + 1) => k = i) = {i} := by
        ext k; simp
      have h2 : ((Finset.univ.filter fun k : Fin (n + 1) => ¬k = i).filter
          fun k : Fin (n + 1) => k = j) = {j} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ Ne.symm hij, h⟩⟩
      rw [h1, h2]
      simp only [Finset.sum_singleton, Finset.sum_const_zero, add_zero]
      have hpair : ({i, j} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair : ∑ k ∈ ({i, j} : Finset (Fin (n + 1))), ‖x k‖ ^ 2 =
          ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := Finset.sum_pair hij
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
        (fun k _ _ => sq_nonneg ‖x k‖)
      linarith
    nlinarith [norm_nonneg (rotGen i j x), norm_nonneg x]

theorem norm_rotGen_le_one (i j : Fin (n + 1)) : ‖rotGen i j (n := n)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_rotGen_apply_le i j x

/-- Exact identity decomposing the tangential component `w - ⟪w, q⟫ q` of any vector `w` at a unit
vector `q ∈ ∂B₁(0)` as a linear combination of the rotation tangent vectors `rotGen i j q`. -/
theorem sub_inner_smul_eq_sum_rotGen {q : E} (hq : ‖q‖ = 1) (w : E) :
    w - ⟪w, q⟫ • q =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * w i) • rotGen i j q := by
  ext k
  have hnorm_sq : ∑ j : Fin (n + 1), q j ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq q
    rw [hq, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hinner : ⟪w, q⟫ = ∑ i : Fin (n + 1), w i * q i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    rotGen_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  have hsplit :
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        q j * w i * ((if k = i then q j else 0) - (if k = j then q i else 0)) =
      (∑ j : Fin (n + 1), q j ^ 2) * w k - (∑ i : Fin (n + 1), w i * q i) * q k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      · intro i _ hik; simp [Ne.symm hik]
      · intro h; exact absurd (Finset.mem_univ k) h
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]; ring
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
  rw [hsplit, hnorm_sq, hinner, one_mul]

/-- Ambient formula for the planar rotation by angle `θ` in the `(i, j)` coordinate plane. -/
@[expose] def rotMapFun (i j : Fin (n + 1)) (θ : ℝ) (x : E) : E :=
  if i = j then x
  else x + ((Real.cos θ - 1) * x i + Real.sin θ * x j) • EuclideanSpace.single i (1 : ℝ) +
    ((-Real.sin θ) * x i + (Real.cos θ - 1) * x j) • EuclideanSpace.single j (1 : ℝ)

private theorem rotMapFun_coord (i j : Fin (n + 1)) (hij : i ≠ j) (θ : ℝ) (x : E)
    (k : Fin (n + 1)) :
    rotMapFun i j θ x k =
      if k = i then Real.cos θ * x i + Real.sin θ * x j
      else if k = j then -Real.sin θ * x i + Real.cos θ * x j
      else x k := by
  simp only [rotMapFun, hij, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hki : k = i
  · subst hki; simp [hij]; ring
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]; ring
    · simp [hki, hkj]

private theorem rotMapFun_norm (i j : Fin (n + 1)) (θ : ℝ) (x : E) :
    ‖rotMapFun i j θ x‖ = ‖x‖ := by
  by_cases hij : i = j
  · simp [rotMapFun, hij]
  · have hsq : ‖rotMapFun i j θ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      have hpair : ∀ s : Finset (Fin (n + 1)), i ∈ s → j ∈ s →
          ∑ k ∈ s, rotMapFun i j θ x k ^ 2 = ∑ k ∈ s, x k ^ 2 := fun s hi hj => by
        have hsplit_s : ∀ f : Fin (n + 1) → ℝ,
            ∑ k ∈ s, f k = f i + f j + ∑ k ∈ (s.erase i).erase j, f k := fun f => by
          have hj' : j ∈ s.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
          rw [← Finset.add_sum_erase s f hi, ← Finset.add_sum_erase (s.erase i) f hj']
          ring
        rw [hsplit_s, hsplit_s]
        have hci : rotMapFun i j θ x i = Real.cos θ * x i + Real.sin θ * x j := by
          rw [rotMapFun_coord i j hij]; simp
        have hcj : rotMapFun i j θ x j = -Real.sin θ * x i + Real.cos θ * x j := by
          rw [rotMapFun_coord i j hij]; simp [Ne.symm hij]
        have hrest : ∑ k ∈ (s.erase i).erase j, rotMapFun i j θ x k ^ 2 =
            ∑ k ∈ (s.erase i).erase j, x k ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
          have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          rw [rotMapFun_coord i j hij]; simp [hki, hkj]
        rw [hci, hcj, hrest]
        have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        nlinarith [sq_nonneg (x i), sq_nonneg (x j)]
      exact hpair Finset.univ (Finset.mem_univ i) (Finset.mem_univ j)
    nlinarith [norm_nonneg (rotMapFun i j θ x), norm_nonneg x]

private theorem rotMapFun_comp_neg (i j : Fin (n + 1)) (θ : ℝ) (x : E) :
    rotMapFun i j (-θ) (rotMapFun i j θ x) = x := by
  by_cases hij : i = j
  · simp [rotMapFun, hij]
  · ext k
    have hci : rotMapFun i j θ x i = Real.cos θ * x i + Real.sin θ * x j := by
      rw [rotMapFun_coord i j hij]; simp
    have hcj : rotMapFun i j θ x j = -Real.sin θ * x i + Real.cos θ * x j := by
      rw [rotMapFun_coord i j hij]; simp [Ne.symm hij]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [rotMapFun_coord i j hij (-θ)]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, Real.cos_neg, Real.sin_neg, hci, hcj]
      calc Real.cos θ * (Real.cos θ * x k + Real.sin θ * x j) +
            (-Real.sin θ) * (-Real.sin θ * x k + Real.cos θ * x j)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x k := by ring
        _ = x k := by rw [hcs, one_mul]
    · by_cases hkj : k = j
      · subst hkj
        simp only [Ne.symm hij, ↓reduceIte, Real.cos_neg, Real.sin_neg, hci, hcj]
        calc -(-Real.sin θ) * (Real.cos θ * x i + Real.sin θ * x k) +
              Real.cos θ * (-Real.sin θ * x i + Real.cos θ * x k)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * x k := by ring
          _ = x k := by rw [hcs, one_mul]
      · simp only [hki, hkj, ↓reduceIte]
        rw [rotMapFun_coord i j hij]; simp [hki, hkj]

/-- Planar rotation by angle `θ` in the `(i, j)` coordinate plane as a linear isometry
equivalence `E ≃ₗᵢ[ℝ] E`. -/
def rotMap (i j : Fin (n + 1)) (θ : ℝ) : E ≃ₗᵢ[ℝ] E :=
  { toFun := rotMapFun i j θ
    invFun := rotMapFun i j (-θ)
    left_inv := rotMapFun_comp_neg i j θ
    right_inv := fun x => by simpa [neg_neg] using rotMapFun_comp_neg i j (-θ) x
    map_add' := fun x y => by
      by_cases hij : i = j
      · simp [rotMapFun, hij]
      · ext k
        simp only [PiLp.add_apply, rotMapFun_coord i j hij]
        by_cases hki : k = i
        · simp [hki]; ring
        · by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hij]; ring
          · simp [hki, hkj]
    map_smul' := fun c x => by
      by_cases hij : i = j
      · simp [rotMapFun, hij]
      · ext k
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, rotMapFun_coord i j hij]
        by_cases hki : k = i
        · simp [hki]; ring
        · by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hij]; ring
          · simp [hki, hkj]
    norm_map' := rotMapFun_norm i j θ }

@[simp] theorem rotMap_zero (i j : Fin (n + 1)) :
    rotMap (n := n) i j 0 = LinearIsometryEquiv.refl ℝ E := by
  ext x k
  by_cases hij : i = j
  · simp [rotMap, rotMapFun, hij]
  · simp [rotMap, rotMapFun, hij]

theorem rotMap_mem_ball {i j : Fin (n + 1)} {θ : ℝ} {x : E} (hx : x ∈ ball (0 : E) 1) :
    rotMap i j θ x ∈ ball (0 : E) 1 := by
  simpa [mem_ball_zero_iff, (rotMap i j θ).norm_map] using hx

theorem hasDerivAt_rotMap_zero (i j : Fin (n + 1)) (x : E) :
    HasDerivAt (fun θ : ℝ => rotMap i j θ x) (rotGen i j x) 0 := by
  by_cases hij : i = j
  · subst hij
    simpa [rotMap, rotMapFun] using hasDerivAt_const (0 : ℝ) x
  · have hcos : HasDerivAt (fun θ : ℝ => Real.cos θ - 1) 0 0 := by
      simpa using (Real.hasDerivAt_cos 0).sub_const (1 : ℝ)
    have hsin : HasDerivAt (fun θ : ℝ => Real.sin θ) 1 0 := by
      simpa using Real.hasDerivAt_sin 0
    have hc1 : HasDerivAt (fun θ : ℝ => (Real.cos θ - 1) * x i + Real.sin θ * x j) (x j) 0 := by
      have h := (hcos.mul_const (x i)).fun_add (hsin.mul_const (x j))
      simpa using h
    have hc2 : HasDerivAt (fun θ : ℝ => (-Real.sin θ) * x i + (Real.cos θ - 1) * x j)
        (-x i) 0 := by
      have h := (hsin.neg.mul_const (x i)).fun_add (hcos.mul_const (x j))
      simpa using h
    have htot := ((hasDerivAt_const (0 : ℝ) x).fun_add
      (hc1.smul_const (EuclideanSpace.single i (1 : ℝ)))).fun_add
      (hc2.smul_const (EuclideanSpace.single j (1 : ℝ)))
    have hfun : (fun θ : ℝ => rotMap i j θ x) =
        fun θ : ℝ => x + ((Real.cos θ - 1) * x i + Real.sin θ * x j) •
          EuclideanSpace.single i (1 : ℝ) +
          ((-Real.sin θ) * x i + (Real.cos θ - 1) * x j) •
          EuclideanSpace.single j (1 : ℝ) := by
      ext θ k; simp [rotMap, rotMapFun, hij]
    rw [hfun]
    convert htot using 1
    simp [rotGen_apply, sub_eq_add_neg]

/-! ### 2. Orthogonal Conjugation and Angular Derivative PDE -/

/-- Orthogonal conjugation `B ↦ (a, b) ↦ B (Q a) (Q b)` of a continuous bilinear form `B`. -/
@[expose] def conjBilin (Q : E ≃ₗᵢ[ℝ] E) (B : Bilin) : Bilin :=
  ((B.comp Q.toLinearIsometry.toContinuousLinearMap).flip.comp
    Q.toLinearIsometry.toContinuousLinearMap).flip

@[simp] theorem conjBilin_apply (Q : E ≃ₗᵢ[ℝ] E) (B : Bilin) (a b : E) :
    conjBilin Q B a b = B (Q a) (Q b) := rfl

@[simp] theorem conjBilin_refl (B : Bilin) :
    conjBilin (LinearIsometryEquiv.refl ℝ E) B = B := by
  ext a b; rfl

/-- Angular derivative `x ↦ Dv x (rotGen i j x)` associated with a first-derivative field `Dv`. -/
@[expose] def rotDeriv (Dv : E → E →L[ℝ] ℝ) (i j : Fin (n + 1)) (x : E) : ℝ :=
  Dv x (rotGen i j x)

theorem rotDeriv_apply (Dv : E → E →L[ℝ] ℝ) (i j : Fin (n + 1)) (x : E) :
    rotDeriv Dv i j x = Dv x (rotGen i j x) := rfl

theorem continuousOn_rotDeriv {Dv : E → E →L[ℝ] ℝ} {s : Set E}
    (hDv : ContinuousOn Dv s) (i j : Fin (n + 1)) :
    ContinuousOn (rotDeriv Dv i j) s :=
  hDv.clm_apply (rotGen i j).continuous.continuousOn

theorem contDiffOn_rotDeriv {v : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 3 v Ω) (i j : Fin (n + 1)) :
    ContDiffOn ℝ 2 (rotDeriv (_root_.fderiv ℝ v) i j) Ω :=
  (hv.fderiv_of_isOpen hΩ (m := 2) (by norm_num)).clm_apply (rotGen i j).contDiff.contDiffOn

theorem hasFDerivAt_rotDeriv {v : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 2 v Ω) {x : E} (hx : x ∈ Ω) (i j : Fin (n + 1)) :
    HasFDerivAt (rotDeriv (_root_.fderiv ℝ v) i j)
      ((_root_.fderiv ℝ v x).comp (rotGen i j) +
        (_root_.fderiv ℝ (_root_.fderiv ℝ v) x).flip (rotGen i j x)) x := by
  have hv_at : ContDiffAt ℝ 2 v x := hv.contDiffAt (hΩ.mem_nhds hx)
  have hD2 : HasFDerivAt (_root_.fderiv ℝ v) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) x :=
    ((hv_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  exact hD2.clm_apply (rotGen i j).hasFDerivAt

private theorem third_deriv_symm_fst_snd {v : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 3 v Ω) {x : E} (hx : x ∈ Ω) (a b c : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x a b c =
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x b a c := by
  let fc : E → ℝ := fun y => _root_.fderiv ℝ v y c
  have hfc_d1 : ∀ᶠ y in 𝓝 x, HasFDerivAt fc
      ((ContinuousLinearMap.apply ℝ ℝ c).comp (_root_.fderiv ℝ (_root_.fderiv ℝ v) y)) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hy2 : ContDiffAt ℝ 2 v y := (hv.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hy)
    have hD2 : HasFDerivAt (_root_.fderiv ℝ v) (_root_.fderiv ℝ (_root_.fderiv ℝ v) y) y :=
      ((hy2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ c).hasFDerivAt.comp y hD2
  have hv3_at : ContDiffAt ℝ 3 v x := hv.contDiffAt (hΩ.mem_nhds hx)
  have hD3 : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ v))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x) x :=
    (((hv3_at.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hfc_d2 : HasFDerivAt
      (fun y => (ContinuousLinearMap.apply ℝ ℝ c).comp (_root_.fderiv ℝ (_root_.fderiv ℝ v) y))
      ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ c)).comp
        (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x)) x :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ
      (ContinuousLinearMap.apply ℝ ℝ c)).hasFDerivAt.comp x hD3
  exact second_derivative_symmetric_of_eventually_of_real hfc_d1 hfc_d2 a b

private theorem third_deriv_symm_snd_thd {v : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 3 v Ω) {x : E} (hx : x ∈ Ω) (a b c : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x a b c =
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x a c b := by
  have hv3_at : ContDiffAt ℝ 3 v x := hv.contDiffAt (hΩ.mem_nhds hx)
  have hD3 : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ v))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x) x :=
    (((hv3_at.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hev : (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y b c) =ᶠ[𝓝 x]
      fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y c b := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hy2 : ContDiffAt ℝ 2 v y := (hv.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hy)
    exact hy2.isSymmSndFDerivAt (by norm_num) b c
  have h1 : HasFDerivAt (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y b c)
      ((ContinuousLinearMap.apply ℝ ℝ c).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b).comp
          (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x))) x :=
    (ContinuousLinearMap.apply ℝ ℝ c).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b).hasFDerivAt.comp x hD3)
  have h2 : HasFDerivAt (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y c b)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) c).comp
          (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x))) x :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) c).hasFDerivAt.comp x hD3)
  have heq := congrArg (fun L : E →L[ℝ] ℝ => L a) (h1.unique (h2.congr_of_eventuallyEq hev))
  simpa using heq

theorem fderiv_fderiv_rotDeriv_eq {v : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hv : ContDiffOn ℝ 3 v Ω) {x : E} (hx : x ∈ Ω) (i j : Fin (n + 1)) (a b : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x a b =
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x (rotGen i j x) a b +
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x (rotGen i j a) b +
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x a (rotGen i j b) := by
  have hv2 : ContDiffOn ℝ 2 v Ω := hv.of_le (by norm_num)
  have hv3_at : ContDiffAt ℝ 3 v x := hv.contDiffAt (hΩ.mem_nhds hx)
  have hv2_at : ContDiffAt ℝ 2 v x := hv2.contDiffAt (hΩ.mem_nhds hx)
  have hD2 : HasFDerivAt (_root_.fderiv ℝ v) (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) x :=
    ((hv2_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hD3 : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ v))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x) x :=
    (((hv3_at.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd1_ev : (fun y => _root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j) y b) =ᶠ[𝓝 x]
      fun y => _root_.fderiv ℝ v y (rotGen i j b) +
        _root_.fderiv ℝ (_root_.fderiv ℝ v) y b (rotGen i j y) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [(hasFDerivAt_rotDeriv hΩ hv2 hy i j).fderiv]
    rfl
  have hterm1 : HasFDerivAt (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y b (rotGen i j y))
      ((_root_.fderiv ℝ (_root_.fderiv ℝ v) x b).comp (rotGen i j) +
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b).comp
          (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x)).flip (rotGen i j x)) x := by
    have hb : HasFDerivAt (fun y => _root_.fderiv ℝ (_root_.fderiv ℝ v) y b)
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b).comp
          (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x)) x :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b).hasFDerivAt.comp x hD3
    exact hb.clm_apply (rotGen i j).hasFDerivAt
  have hterm2 : HasFDerivAt (fun y => _root_.fderiv ℝ v y (rotGen i j b))
      ((ContinuousLinearMap.apply ℝ ℝ (rotGen i j b)).comp
        (_root_.fderiv ℝ (_root_.fderiv ℝ v) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (rotGen i j b)).hasFDerivAt.comp x hD2
  have hrot_c2 : ContDiffAt ℝ 2 (rotDeriv (_root_.fderiv ℝ v) i j) x :=
    (contDiffOn_rotDeriv hΩ hv i j).contDiffAt (hΩ.mem_nhds hx)
  have hrot_d2 : HasFDerivAt (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x) x :=
    ((hrot_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hrot_b : HasFDerivAt (fun y => _root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j) y b)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp
        (_root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x hrot_d2
  have heq := congrArg (fun L : E →L[ℝ] ℝ => L a)
    (hrot_b.unique ((hterm2.fun_add hterm1).congr_of_eventuallyEq hd1_ev))
  have hsimp : _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x a b =
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x a b (rotGen i j x) +
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x b (rotGen i j a) +
      _root_.fderiv ℝ (_root_.fderiv ℝ v) x a (rotGen i j b) := by
    have h1 : _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x a b =
        _root_.fderiv ℝ (_root_.fderiv ℝ v) x a (rotGen i j b) +
        (_root_.fderiv ℝ (_root_.fderiv ℝ v) x b (rotGen i j a) +
          _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x a b (rotGen i j x)) := by
      simpa using heq
    linarith
  rw [hsimp,
    third_deriv_symm_snd_thd hΩ hv hx a b (rotGen i j x),
    third_deriv_symm_fst_snd hΩ hv hx a (rotGen i j x) b,
    hv2_at.isSymmSndFDerivAt (by norm_num) b (rotGen i j a)]

/-- **Orthogonal-invariance PDE differentiation**: if `G : Bilin → ℝ` is differentiable on an open
set `U`, invariant under orthogonal conjugation on symmetric bilinear forms in `U`, and
`G (D²v y) = g y` on `ball 0 1` with `v ∈ C³(ball 0 1)`, then every angular derivative
`rotDeriv (fderiv ℝ v) i j` solves the exact linearized PDE with right-hand side
`Dg x (rotGen i j x)`. -/
theorem sum_gradMat_fderiv_fderiv_rotDeriv
    {U : Set Bilin} {G : Bilin → ℝ} {v g : E → ℝ} {x : E}
    (hU : IsOpen U) (hG_diff : DifferentiableOn ℝ G U)
    (hG_orth : ∀ (Q : E ≃ₗᵢ[ℝ] E) (B : Bilin), B ∈ U → (∀ a b : E, B a b = B b a) →
      G (conjBilin Q B) = G B)
    (hv : ContDiffOn ℝ 3 v (ball (0 : E) 1))
    (hvU : ∀ y ∈ ball (0 : E) 1, _root_.fderiv ℝ (_root_.fderiv ℝ v) y ∈ U)
    (hg_diff : DifferentiableAt ℝ g x)
    (hpde : ∀ y ∈ ball (0 : E) 1, G (_root_.fderiv ℝ (_root_.fderiv ℝ v) y) = g y)
    (hx : x ∈ ball (0 : E) 1) (i j : Fin (n + 1)) :
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
        _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      _root_.fderiv ℝ g x (rotGen i j x) := by
  let Bcurve : ℝ → Bilin := fun θ =>
    conjBilin (rotMap i j θ) (_root_.fderiv ℝ (_root_.fderiv ℝ v) (rotMap i j θ x))
  have hB0 : Bcurve 0 = _root_.fderiv ℝ (_root_.fderiv ℝ v) x := by
    simp [Bcurve]
  have hv3_at : ContDiffAt ℝ 3 v x := hv.contDiffAt (isOpen_ball.mem_nhds hx)
  have hD3 : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ v))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x) x :=
    (((hv3_at.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hD2_curve : HasDerivAt (fun θ => _root_.fderiv ℝ (_root_.fderiv ℝ v) (rotMap i j θ x))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x (rotGen i j x)) 0 := by
    have h0 : rotMap i j 0 x = x := by simp
    have hD3' : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ v))
        (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ v)) x) (rotMap i j 0 x) := by
      rwa [h0]
    exact hD3'.comp_hasDerivAt 0 (hasDerivAt_rotMap_zero i j x)
  have hentry : ∀ a b : Fin (n + 1),
      HasDerivAt (fun θ => Bcurve θ (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))
        (_root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) 0 := fun a b => by
    have h1 := hD2_curve.clm_apply (hasDerivAt_rotMap_zero i j (EuclideanSpace.single a 1))
    have h2 := h1.clm_apply (hasDerivAt_rotMap_zero i j (EuclideanSpace.single b 1))
    rw [fderiv_fderiv_rotDeriv_eq isOpen_ball hv hx i j]
    simpa [Bcurve, add_assoc] using h2
  have hBcurve_deriv : HasDerivAt Bcurve
      (_root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x) 0 := by
    have hsum : HasDerivAt
        (fun θ => ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          Bcurve θ (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) • basisBilin a b)
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) • basisBilin a b) 0 :=
      HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
        (hentry a b).smul_const (basisBilin a b)
    have hfun_eq : Bcurve = fun θ => ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        Bcurve θ (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) • basisBilin a b := by
      ext θ u w; exact congrArg (fun M : Bilin => M u w) (bilin_eq_sum_basisBilin (Bcurve θ))
    rw [hfun_eq, bilin_eq_sum_basisBilin
      (_root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x)]
    exact hsum
  have hG_at : HasFDerivAt G (_root_.fderiv ℝ G (Bcurve 0)) (Bcurve 0) :=
    (hG_diff.differentiableAt (hU.mem_nhds (by rw [hB0]; exact hvU x hx))).hasFDerivAt
  have hLHS : HasDerivAt (G ∘ Bcurve)
      (_root_.fderiv ℝ G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x)
        (_root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x)) 0 := by
    have h := hG_at.comp_hasDerivAt 0 hBcurve_deriv
    rwa [hB0] at h
  have hRHS : HasDerivAt (g ∘ fun θ => rotMap i j θ x) (_root_.fderiv ℝ g x (rotGen i j x)) 0 := by
    have h0 : rotMap i j 0 x = x := by simp
    have hg0 : HasFDerivAt g (_root_.fderiv ℝ g x) (rotMap i j 0 x) := by
      rw [h0]
      exact hg_diff.hasFDerivAt
    exact hg0.comp_hasDerivAt 0 (hasDerivAt_rotMap_zero i j x)
  have hfun_eq : (G ∘ Bcurve) = (g ∘ fun θ => rotMap i j θ x) := by
    ext θ
    have hy : rotMap i j θ x ∈ ball (0 : E) 1 := rotMap_mem_ball hx
    have hv2_y : ContDiffAt ℝ 2 v (rotMap i j θ x) :=
      (hv.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hy)
    have hsym : ∀ a b : E,
        _root_.fderiv ℝ (_root_.fderiv ℝ v) (rotMap i j θ x) a b =
        _root_.fderiv ℝ (_root_.fderiv ℝ v) (rotMap i j θ x) b a :=
      hv2_y.isSymmSndFDerivAt (by norm_num)
    exact (hG_orth (rotMap i j θ) _ (hvU _ hy) hsym).trans (hpde _ hy)
  rw [hfun_eq] at hLHS
  have heq := hLHS.unique hRHS
  rw [← heq]
  conv_rhs => rw [bilin_eq_sum_basisBilin
    (_root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x)]
  simp only [map_sum, map_smul, smul_eq_mul, gradMat_apply]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- Linearized PDE bound for the shifted angular derivative `rotDeriv (fderiv ℝ (v - φ)) i j`
with `C³` boundary data `φ`. -/
theorem abs_sum_gradMat_fderiv_fderiv_rotDeriv_sub_le
    {U : Set Bilin} {G : Bilin → ℝ} {v φ g : E → ℝ} {x : E} {Lam Mg₁ Mφ₂ Mφ₃ : ℝ}
    (hU : IsOpen U) (hG_diff : DifferentiableOn ℝ G U)
    (hG_orth : ∀ (Q : E ≃ₗᵢ[ℝ] E) (B : Bilin), B ∈ U → (∀ a b : E, B a b = B b a) →
      G (conjBilin Q B) = G B)
    (hLam : ∀ η ξ : E,
      |η ⬝ᵥ (gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hv : ContDiffOn ℝ 3 v (ball (0 : E) 1))
    (hφ : ContDiffOn ℝ 3 φ (ball (0 : E) 1))
    (hvU : ∀ y ∈ ball (0 : E) 1, _root_.fderiv ℝ (_root_.fderiv ℝ v) y ∈ U)
    (hg_diff : DifferentiableAt ℝ g x)
    (hpde : ∀ y ∈ ball (0 : E) 1, G (_root_.fderiv ℝ (_root_.fderiv ℝ v) y) = g y)
    (hx : x ∈ ball (0 : E) 1)
    (hMg₁ : ‖_root_.fderiv ℝ g x‖ ≤ Mg₁)
    (hMφ₂ : ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ ≤ Mφ₂)
    (hMφ₃ : ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ ≤ Mφ₃)
    (i j : Fin (n + 1)) :
    |∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
        _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ (v - φ)) i j)) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤
      Mg₁ + (n + 1 : ℝ) ^ 2 * Lam * (Mφ₃ + 2 * Mφ₂) := by
  have hx_norm : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
  have hrot_sub : rotDeriv (_root_.fderiv ℝ (v - φ)) i j =ᶠ[𝓝 x]
      fun y => rotDeriv (_root_.fderiv ℝ v) i j y - rotDeriv (_root_.fderiv ℝ φ) i j y := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hv2_y : ContDiffAt ℝ 2 v y := (hv.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hy)
    have hφ2_y : ContDiffAt ℝ 2 φ y := (hφ.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hy)
    have h1 := hv2_y.differentiableAt (by norm_num)
    have h2 := hφ2_y.differentiableAt (by norm_num)
    simp only [rotDeriv, show v - φ = fun z => v z - φ z from rfl,
      (h1.hasFDerivAt.fun_sub h2.hasFDerivAt).fderiv, sub_apply]
  have hD2_sub : ∀ a b : E,
      _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ (v - φ)) i j)) x a b =
        _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j)) x a b -
        _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x a b := fun a b => by
    have hrv := (contDiffOn_rotDeriv isOpen_ball hv i j).contDiffAt (isOpen_ball.mem_nhds hx)
    have hrφ := (contDiffOn_rotDeriv isOpen_ball hφ i j).contDiffAt (isOpen_ball.mem_nhds hx)
    have hd1 : _root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ (v - φ)) i j) =ᶠ[𝓝 x]
        fun y => _root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ v) i j) y -
          _root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j) y := by
      filter_upwards [Filter.EventuallyEq.fderiv (𝕜 := ℝ) hrot_sub, hrv.eventually (by simp),
        hrφ.eventually (by simp)] with y hy hv_y hφ_y
      rw [hy]
      exact ((hv_y.differentiableAt (by norm_num)).hasFDerivAt.fun_sub
        (hφ_y.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have hrv2 := (hrv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hrφ2 := (hrφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [hd1.fderiv_eq, (hrv2.hasFDerivAt.fun_sub hrφ2.hasFDerivAt).fderiv]
    rfl
  simp_rw [hD2_sub, mul_sub, Finset.sum_sub_distrib]
  rw [sum_gradMat_fderiv_fderiv_rotDeriv hU hG_diff hG_orth hv hvU hg_diff hpde hx i j]
  have hLam_nn : 0 ≤ Lam := by
    have h0 := hLam (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    have he : ‖(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) : E)‖ = 1 := by
      simp [PiLp.norm_single]
    rw [he, mul_one, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hDg_bd : |_root_.fderiv ℝ g x (rotGen i j x)| ≤ Mg₁ := by
    rw [← Real.norm_eq_abs]
    calc ‖_root_.fderiv ℝ g x (rotGen i j x)‖
        ≤ ‖_root_.fderiv ℝ g x‖ * ‖rotGen i j x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖_root_.fderiv ℝ g x‖ * 1 :=
          mul_le_mul_of_nonneg_left ((norm_rotGen_apply_le i j x).trans hx_norm) (norm_nonneg _)
      _ = ‖_root_.fderiv ℝ g x‖ := mul_one _
      _ ≤ Mg₁ := hMg₁
  have hentry_A : ∀ a b : Fin (n + 1),
      |gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b| ≤ Lam := fun a b => by
    have h1 := hLam (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    have ha : ‖(EuclideanSpace.single a (1 : ℝ) : E)‖ = 1 := by simp [PiLp.norm_single]
    have hb : ‖(EuclideanSpace.single b (1 : ℝ) : E)‖ = 1 := by simp [PiLp.norm_single]
    rw [ha, hb, mul_one, mul_one] at h1
    have hdot : (EuclideanSpace.single a (1 : ℝ) : E).ofLp ⬝ᵥ
        (gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) *ᵥ
          (EuclideanSpace.single b (1 : ℝ) : E).ofLp) =
        gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b := by
      simp only [dotProduct, Matrix.mulVec, PiLp.ofLp_single, Pi.single_apply, ite_mul,
        one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb; simp [hcb]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro c _ hca; simp [hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    rwa [hdot] at h1
  have hentry_φ : ∀ a b : Fin (n + 1),
      |_root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ Mφ₃ + 2 * Mφ₂ := fun a b => by
    rw [fderiv_fderiv_rotDeriv_eq isOpen_ball hφ hx i j]
    have ha1 : ‖(EuclideanSpace.single a (1 : ℝ) : E)‖ = 1 := by simp [PiLp.norm_single]
    have hb1 : ‖(EuclideanSpace.single b (1 : ℝ) : E)‖ = 1 := by simp [PiLp.norm_single]
    have hJx : ‖rotGen i j x‖ ≤ 1 := (norm_rotGen_apply_le i j x).trans hx_norm
    have hJa : ‖rotGen i j (EuclideanSpace.single a 1)‖ ≤ 1 :=
      (norm_rotGen_apply_le i j _).trans ha1.le
    have hJb : ‖rotGen i j (EuclideanSpace.single b 1)‖ ≤ 1 :=
      (norm_rotGen_apply_le i j _).trans hb1.le
    have h1 : |_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ Mφ₃ := by
      rw [← Real.norm_eq_abs]
      calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖
          ≤ ‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)
              (EuclideanSpace.single a 1)‖ * ‖(EuclideanSpace.single b (1 : ℝ) : E)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)‖ *
              ‖(EuclideanSpace.single a (1 : ℝ) : E)‖) *
              ‖(EuclideanSpace.single b (1 : ℝ) : E)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((‖_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x‖ * ‖rotGen i j x‖) *
              ‖(EuclideanSpace.single a (1 : ℝ) : E)‖) *
              ‖(EuclideanSpace.single b (1 : ℝ) : E)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
              (norm_nonneg _)
        _ ≤ Mφ₃ := by
            rw [ha1, hb1, mul_one, mul_one]
            exact (mul_le_of_le_one_right (norm_nonneg _) hJx).trans hMφ₃
    have h2 : |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (rotGen i j (EuclideanSpace.single a 1))
        (EuclideanSpace.single b 1)| ≤ Mφ₂ := by
      rw [← Real.norm_eq_abs]
      calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (rotGen i j (EuclideanSpace.single a 1))
              (EuclideanSpace.single b 1)‖
          ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ * ‖rotGen i j (EuclideanSpace.single a 1)‖) *
              ‖(EuclideanSpace.single b (1 : ℝ) : E)‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ Mφ₂ := by
            rw [hb1, mul_one]
            exact (mul_le_of_le_one_right (norm_nonneg _) hJa).trans hMφ₂
    have h3 : |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single a 1)
        (rotGen i j (EuclideanSpace.single b 1))| ≤ Mφ₂ := by
      rw [← Real.norm_eq_abs]
      calc ‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single a 1)
              (rotGen i j (EuclideanSpace.single b 1))‖
          ≤ (‖_root_.fderiv ℝ (_root_.fderiv ℝ φ) x‖ * ‖(EuclideanSpace.single a (1 : ℝ) : E)‖) *
              ‖rotGen i j (EuclideanSpace.single b 1)‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ Mφ₂ := by
            rw [ha1, mul_one]
            exact (mul_le_of_le_one_right (norm_nonneg _) hJb).trans hMφ₂
    calc |_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) +
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) x (rotGen i j (EuclideanSpace.single a 1))
              (EuclideanSpace.single b 1) +
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single a 1)
              (rotGen i j (EuclideanSpace.single b 1))|
        ≤ |_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) +
            _root_.fderiv ℝ (_root_.fderiv ℝ φ) x (rotGen i j (EuclideanSpace.single a 1))
              (EuclideanSpace.single b 1)| +
          |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single a 1)
              (rotGen i j (EuclideanSpace.single b 1))| := abs_add_le _ _
      _ ≤ |_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| +
          |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (rotGen i j (EuclideanSpace.single a 1))
              (EuclideanSpace.single b 1)| +
          |_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (EuclideanSpace.single a 1)
              (rotGen i j (EuclideanSpace.single b 1))| := by
            linarith [abs_add_le
              (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ φ)) x (rotGen i j x)
                (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))
              (_root_.fderiv ℝ (_root_.fderiv ℝ φ) x (rotGen i j (EuclideanSpace.single a 1))
                (EuclideanSpace.single b 1))]
      _ ≤ Mφ₃ + 2 * Mφ₂ := by linarith
  have hsum_φ : |∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
        _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤
      (n + 1 : ℝ) ^ 2 * Lam * (Mφ₃ + 2 * Mφ₂) := by
    calc |∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
              _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x
                (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)|
        ≤ ∑ a : Fin (n + 1), |∑ b : Fin (n + 1),
            gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
              _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x
                (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            |gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b| *
              |_root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x
                (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| := by
          refine Finset.sum_le_sum fun a _ => ?_
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs
            (fun b => gradMat G (_root_.fderiv ℝ (_root_.fderiv ℝ v) x) a b *
              _root_.fderiv ℝ (_root_.fderiv ℝ (rotDeriv (_root_.fderiv ℝ φ) i j)) x
                (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) Finset.univ
      _ ≤ ∑ _a : Fin (n + 1), ∑ _b : Fin (n + 1), (Lam * (Mφ₃ + 2 * Mφ₂)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul (hentry_A a b) (hentry_φ a b) (abs_nonneg _) hLam_nn
      _ = (n + 1 : ℝ) ^ 2 * Lam * (Mφ₃ + 2 * Mφ₂) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          ring
  exact (abs_sub _ _).trans (add_le_add hDg_bd hsum_φ)

/-! ### 3. Boundary Jet Identities on the Closed Unit Ball -/

private theorem norm_cos_smul_add_sin_smul {q u : E} (hq : ‖q‖ = 1) (hu : ‖u‖ = 1)
    (horth : ⟪q, u⟫ = 0) (t : ℝ) :
    ‖Real.cos t • q + Real.sin t • u‖ = 1 := by
  have hsq : ‖Real.cos t • q + Real.sin t • u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hq, hu, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, horth]
    have hcs := Real.cos_sq_add_sin_sq t
    linarith
  nlinarith [norm_nonneg (Real.cos t • q + Real.sin t • u)]

private theorem hasDerivAt_greatCircle (q u : E) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => r • (Real.cos s • q + Real.sin s • u))
      (r • ((-Real.sin t) • q + Real.cos t • u)) t :=
  (((Real.hasDerivAt_cos t).smul_const q).add
    ((Real.hasDerivAt_sin t).smul_const u)).const_smul r

private theorem hasDerivAt_greatCircle_vel (q u : E) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => r • ((-Real.sin s) • q + Real.cos s • u))
      (-(r • (Real.cos t • q + Real.sin t • u))) t := by
  have h := ((((Real.hasDerivAt_sin t).neg).smul_const q).add
    ((Real.hasDerivAt_cos t).smul_const u)).const_smul r
  convert h using 1
  module

/-- Symmetry of a continuous second-jet field `D2h` on `closedBall 0 1`. -/
theorem ball_jet_secondFDeriv_symm {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {D2h : E → Bilin}
    (hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1))
    (hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x)
    (hD2h_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h x) x)
    {q : E} (hq : q ∈ closedBall (0 : E) 1) (a b : E) :
    D2h q a b = D2h q b a := by
  have hsym_ball : ∀ x ∈ ball (0 : E) 1, D2h x a b = D2h x b a := fun x hx =>
    second_derivative_symmetric_of_eventually_of_real
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hDh_eq) (hD2h_eq x hx) a b
  have hseq_mem : ∀ m : ℕ, (1 - (1 : ℝ) / ((m : ℝ) + 2)) • q ∈ ball (0 : E) 1 := fun m => by
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hle1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by rw [div_lt_one hm]; linarith
    have hnn : 0 ≤ 1 - (1 : ℝ) / ((m : ℝ) + 2) := by linarith
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hnn]
    have hq1 : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.1 hq
    have hpos : 0 < (1 : ℝ) / ((m : ℝ) + 2) := div_pos one_pos hm
    nlinarith [norm_nonneg q]
  have hrad_lim : Tendsto (fun m : ℕ => (1 - (1 : ℝ) / ((m : ℝ) + 2)) • q) atTop
      (𝓝[closedBall (0 : E) 1] q) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun m => ball_subset_closedBall (hseq_mem m))
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    have h2 : Tendsto (fun m : ℕ => 1 - (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h1
    simpa using h2.smul_const q
  have hlim_D2 : Tendsto (fun m : ℕ => D2h ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • q)) atTop
      (𝓝 (D2h q)) := (hD2h_cont q hq).tendsto.comp hrad_lim
  have hlim1 : Tendsto (fun m : ℕ => D2h ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • q) a b) atTop
      (𝓝 (D2h q a b)) :=
    ((ContinuousLinearMap.apply ℝ ℝ b).continuous.comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).continuous).continuousAt.tendsto.comp hlim_D2
  have hlim2 : Tendsto (fun m : ℕ => D2h ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • q) b a) atTop
      (𝓝 (D2h q b a)) :=
    ((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b).continuous).continuousAt.tendsto.comp hlim_D2
  have heq_seq : (fun m : ℕ => D2h ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • q) a b) =
      fun m : ℕ => D2h ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • q) b a :=
    funext fun m => hsym_ball _ (hseq_mem m)
  rw [heq_seq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- Every tangential first derivative of a continuous `C¹`-jet `(h, Dh)` vanishing on `∂B₁(0)`
is zero on `∂B₁(0)`. -/
theorem ball_jet_tangential_fderiv_eq_zero {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ}
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    {q τ : E} (hq : q ∈ sphere (0 : E) 1) (horth : ⟪q, τ⟫ = 0) :
    Dh q τ = 0 := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  set u : E := ‖τ‖⁻¹ • τ
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hτ_pos.ne']
  have hqu : ⟪q, u⟫ = 0 := by
    simp [u, real_inner_smul_right, horth]
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  suffices hDqu : Dh q u = 0 by
    have hτ_eq : τ = ‖τ‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hτ_pos.ne']
    rw [hτ_eq, map_smul, hDqu, smul_zero]
  let γ : ℝ → ℝ → E := fun r t => r • (Real.cos t • q + Real.sin t • u)
  let γ' : ℝ → ℝ → E := fun r t => r • ((-Real.sin t) • q + Real.cos t • u)
  have hγ_norm : ∀ r t : ℝ, 0 ≤ r → ‖γ r t‖ = r := fun r t hr => by
    simp only [γ, norm_smul, Real.norm_of_nonneg hr, norm_cos_smul_add_sin_smul hq_norm hu_norm hqu,
      mul_one]
  by_contra hne
  set ε : ℝ := |Dh q u|
  have hε_pos : 0 < ε := abs_pos.2 hne
  have hDh_nhds : ∀ᶠ y in 𝓝[closedBall (0 : E) 1] q, ‖Dh y - Dh q‖ < ε / 4 := by
    have := Metric.tendsto_nhds.1 (hDh_cont q (sphere_subset_closedBall hq)) (ε / 4) (by positivity)
    simpa [dist_eq_norm] using this
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hDh_nhds)
  set η : ℝ := min (min (δ / 4) (1 / 2)) (ε / (12 * (‖Dh q‖ + 1)))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  set s : ℝ := η
  have hs_pos : 0 < s := hη_pos
  have hdist_γ : ∀ r t : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ t → t ≤ s →
      ‖γ r t - q‖ ≤ (1 - r) + 2 * t := fun r t hr hr1 ht _ => by
    have h1 : γ r t - q = (r - 1) • q + r • ((Real.cos t - 1) • q + Real.sin t • u) := by
      simp only [γ]; module
    have hsin : |Real.sin t| ≤ t := by
      simpa [abs_of_nonneg ht] using Real.abs_sin_sub_sin_le t 0
    have hcos : |Real.cos t - 1| ≤ t := by
      simpa [abs_of_nonneg ht] using Real.abs_cos_sub_cos_le t 0
    rw [h1]
    calc ‖(r - 1) • q + r • ((Real.cos t - 1) • q + Real.sin t • u)‖
        ≤ ‖(r - 1) • q‖ + ‖r • ((Real.cos t - 1) • q + Real.sin t • u)‖ := norm_add_le _ _
      _ ≤ (1 - r) + r * (‖(Real.cos t - 1) • q‖ + ‖Real.sin t • u‖) := by
          rw [norm_smul (r - 1) q, norm_smul r _, hq_norm, mul_one, Real.norm_eq_abs,
            abs_sub_comm, abs_of_nonneg (by linarith), Real.norm_of_nonneg hr]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr)
      _ ≤ (1 - r) + 1 * (t + t) := by
          refine add_le_add le_rfl ?_
          rw [norm_smul _ q, norm_smul _ u, hq_norm, hu_norm, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
          have hsum : |Real.cos t - 1| + |Real.sin t| ≤ t + t := add_le_add hcos hsin
          exact (mul_le_mul_of_nonneg_left hsum hr).trans
            (mul_le_mul_of_nonneg_right hr1 (by linarith))
      _ = (1 - r) + 2 * t := by ring
  have hdist_vel : ∀ r t : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ t → t ≤ s →
      ‖γ' r t - u‖ ≤ (1 - r) + 2 * t := fun r t hr hr1 ht _ => by
    have h1 : γ' r t - u = (r - 1) • u + r • ((-Real.sin t) • q + (Real.cos t - 1) • u) := by
      simp only [γ']; module
    have hsin : |Real.sin t| ≤ t := by
      simpa [abs_of_nonneg ht] using Real.abs_sin_sub_sin_le t 0
    have hcos : |Real.cos t - 1| ≤ t := by
      simpa [abs_of_nonneg ht] using Real.abs_cos_sub_cos_le t 0
    rw [h1]
    calc ‖(r - 1) • u + r • ((-Real.sin t) • q + (Real.cos t - 1) • u)‖
        ≤ ‖(r - 1) • u‖ + ‖r • ((-Real.sin t) • q + (Real.cos t - 1) • u)‖ := norm_add_le _ _
      _ ≤ (1 - r) + r * (‖(-Real.sin t) • q‖ + ‖(Real.cos t - 1) • u‖) := by
          rw [norm_smul (r - 1) u, norm_smul r _, hu_norm, mul_one, Real.norm_eq_abs,
            abs_sub_comm, abs_of_nonneg (by linarith), Real.norm_of_nonneg hr]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr)
      _ ≤ (1 - r) + 1 * (t + t) := by
          refine add_le_add le_rfl ?_
          rw [norm_smul _ q, norm_smul _ u, hq_norm, hu_norm, mul_one, mul_one,
            Real.norm_eq_abs, abs_neg, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left (add_le_add hsin hcos) hr).trans
            (mul_le_mul_of_nonneg_right hr1 (by linarith))
      _ = (1 - r) + 2 * t := by ring
  have hslope_bd : ∀ r : ℝ, 1 - η < r → r < 1 →
      |(h (γ r s) - h (γ r 0)) / s - Dh q u| ≤ ε / 2 := fun r hr_lo hr_hi => by
    have hr_pos : 0 < r := by
      have : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hderiv : ∀ t : ℝ, HasDerivAt (fun τ => h (γ r τ)) (Dh (γ r t) (γ' r t)) t := fun t => by
      have hmem : γ r t ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, hγ_norm r t hr_pos.le]; exact hr_hi
      exact (hDh_eq _ hmem).comp_hasDerivAt t (hasDerivAt_greatCircle q u r t)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun τ => h (γ r τ))
      (fun τ => Dh (γ r τ) (γ' r τ)) hs_pos
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => hderiv t)
    rw [sub_zero] at hc_eq
    rw [← hc_eq]
    have hγc_mem : γ r c ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, hγ_norm r c hr_pos.le]; exact hr_hi.le
    have hc_lt_η : c < η := hc_mem.2
    have hγc_dist : ‖γ r c - q‖ < δ := by
      have h1 := hdist_γ r c hr_pos.le hr_hi.le hc_mem.1.le hc_mem.2.le
      have hη_δ : η ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hDh_c : ‖Dh (γ r c) - Dh q‖ < ε / 4 :=
      hδ_bd (by simpa [dist_eq_norm] using hγc_dist) hγc_mem
    have hvel_norm : ‖γ' r c‖ ≤ 1 := by
      have hsq : ‖(-Real.sin c) • q + Real.cos c • u‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hq_norm, hu_norm, mul_one, mul_one,
          Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, hqu]
        linarith [Real.sin_sq_add_cos_sq c]
      have h1 : ‖(-Real.sin c) • q + Real.cos c • u‖ = 1 := by
        nlinarith [norm_nonneg ((-Real.sin c) • q + Real.cos c • u)]
      simp only [γ', norm_smul, Real.norm_of_nonneg hr_pos.le, h1, mul_one]
      exact hr_hi.le
    have hvel_diff : ‖γ' r c - u‖ ≤ 3 * η := by
      have h1 := hdist_vel r c hr_pos.le hr_hi.le hc_mem.1.le hc_mem.2.le
      linarith
    have hη_eps : 3 * η * ‖Dh q‖ ≤ ε / 4 := by
      have h1 : η ≤ ε / (12 * (‖Dh q‖ + 1)) := min_le_right _ _
      have h2 : η * (12 * (‖Dh q‖ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 h1
      nlinarith [norm_nonneg (Dh q), hη_pos]
    have hsplit : Dh (γ r c) (γ' r c) - Dh q u =
        (Dh (γ r c) - Dh q) (γ' r c) + Dh q (γ' r c - u) := by
      simp [sub_apply, map_sub]
    rw [hsplit]
    calc |(Dh (γ r c) - Dh q) (γ' r c) + Dh q (γ' r c - u)|
        ≤ |(Dh (γ r c) - Dh q) (γ' r c)| + |Dh q (γ' r c - u)| := abs_add_le _ _
      _ ≤ ‖Dh (γ r c) - Dh q‖ * ‖γ' r c‖ + ‖Dh q‖ * ‖γ' r c - u‖ := by
          rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
          exact add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ (ε / 4) * 1 + ‖Dh q‖ * (3 * η) :=
          add_le_add (mul_le_mul hDh_c.le hvel_norm (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hvel_diff (norm_nonneg _))
      _ ≤ ε / 2 := by linarith
  have hlim_r : ∀ t : ℝ, Tendsto (fun r : ℝ => h (γ r t)) (𝓝[<] 1) (𝓝 0) := fun t => by
    have h1 : γ 1 t ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, hγ_norm 1 t zero_le_one]
    have hγ_tend : Tendsto (fun r : ℝ => γ r t) (𝓝[<] 1) (𝓝[closedBall (0 : E) 1] (γ 1 t)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_id.smul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
        rw [mem_closedBall_zero_iff, hγ_norm r t hr.1.le]; exact hr.2.le
    have hcomp := (hh_cont _ (sphere_subset_closedBall h1)).tendsto.comp hγ_tend
    rw [hh_zero _ h1] at hcomp
    exact hcomp
  have hlim_slope : Tendsto (fun r : ℝ => |(h (γ r s) - h (γ r 0)) / s - Dh q u|)
      (𝓝[<] 1) (𝓝 |Dh q u|) := by
    have h1 : Tendsto (fun r : ℝ => (h (γ r s) - h (γ r 0)) / s - Dh q u)
        (𝓝[<] 1) (𝓝 ((0 - 0) / s - Dh q u)) :=
      (((hlim_r s).sub (hlim_r 0)).div_const s).sub tendsto_const_nhds
    simpa using h1.abs
  have hle_half : |Dh q u| ≤ ε / 2 := by
    refine le_of_tendsto hlim_slope ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - η < 1)] with r hr
    exact hslope_bd r hr.1 hr.2
  linarith

/-- Every angular derivative `rotDeriv Dh i j` of a continuous `C¹`-jet vanishing on `∂B₁(0)`
vanishes on `∂B₁(0)`. -/
theorem ball_jet_rotDeriv_eq_zero_of_mem_sphere {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ}
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    (i j : Fin (n + 1)) {q : E} (hq : q ∈ sphere (0 : E) 1) :
    rotDeriv Dh i j q = 0 :=
  ball_jet_tangential_fderiv_eq_zero hh_cont hDh_cont hDh_eq hh_zero hq (inner_self_rotGen i j q)

/-- Exact tangential second-derivative formula on `∂B₁(0)`: for a continuous `C²`-jet `(h, Dh, D2h)`
vanishing on `∂B₁(0)`, `D2h q τ τ = Dh q q * ‖τ‖ ^ 2` for every `q ∈ ∂B₁(0)` and `τ ⊥ q`. -/
theorem ball_jet_tangential_secondFDeriv_eq {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {D2h : E → Bilin}
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1))
    (hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x)
    (hD2h_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h x) x)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    {q τ : E} (hq : q ∈ sphere (0 : E) 1) (horth : ⟪q, τ⟫ = 0) :
    D2h q τ τ = Dh q q * ‖τ‖ ^ 2 := by
  by_cases hτ : τ = 0
  · subst hτ; simp
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  set u : E := ‖τ‖⁻¹ • τ
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hτ_pos.ne']
  have hqu : ⟪q, u⟫ = 0 := by simp [u, real_inner_smul_right, horth]
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  suffices hD2uu : D2h q u u = Dh q q by
    have hτ_eq : τ = ‖τ‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hτ_pos.ne']
    calc D2h q τ τ = D2h q (‖τ‖ • u) (‖τ‖ • u) := by rw [← hτ_eq]
      _ = ‖τ‖ * (‖τ‖ * D2h q u u) := by simp only [map_smul, smul_apply, smul_eq_mul]
      _ = Dh q q * ‖τ‖ ^ 2 := by rw [hD2uu]; ring
  let γ : ℝ → ℝ → E := fun r t => r • (Real.cos t • q + Real.sin t • u)
  let γ' : ℝ → ℝ → E := fun r t => r • ((-Real.sin t) • q + Real.cos t • u)
  have hγ_norm : ∀ r t : ℝ, 0 ≤ r → ‖γ r t‖ = r := fun r t hr => by
    simp only [γ, norm_smul, Real.norm_of_nonneg hr, norm_cos_smul_add_sin_smul hq_norm hu_norm hqu,
      mul_one]
  have hγ'_norm : ∀ r t : ℝ, 0 ≤ r → ‖γ' r t‖ = r := fun r t hr => by
    have hsq : ‖(-Real.sin t) • q + Real.cos t • u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hq_norm, hu_norm, mul_one, mul_one,
        Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, sq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right, hqu]
      linarith [Real.sin_sq_add_cos_sq t]
    have h1 : ‖(-Real.sin t) • q + Real.cos t • u‖ = 1 := by
      nlinarith [norm_nonneg ((-Real.sin t) • q + Real.cos t • u)]
    simp only [γ', norm_smul, Real.norm_of_nonneg hr, h1, mul_one]
  by_contra hne
  set L : ℝ := D2h q u u - Dh q q
  set ε : ℝ := |L|
  have hε_pos : 0 < ε := abs_pos.2 (sub_ne_zero.2 hne)
  -- Continuity of `g(r, t) = D2h (γ r t) (γ' r t) (γ' r t) - Dh (γ r t) (γ r t)` at `(1, 0)`.
  let g : ℝ → ℝ → ℝ := fun r t => D2h (γ r t) (γ' r t) (γ' r t) - Dh (γ r t) (γ r t)
  have hg_cont : Tendsto (fun p : ℝ × ℝ => g p.1 p.2)
      (𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (1, 0)) (𝓝 L) := by
    have hγ_map : Tendsto (fun p : ℝ × ℝ => γ p.1 p.2)
        (𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (1, 0)) (𝓝[closedBall (0 : E) 1] q) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun p : ℝ × ℝ => γ p.1 p.2) :=
          continuous_fst.smul (((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
            ((Real.continuous_sin.comp continuous_snd).smul continuous_const))
        have h10 : γ 1 0 = q := by simp [γ]
        exact (h10 ▸ hc.tendsto (1, 0)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        rw [mem_closedBall_zero_iff, hγ_norm p.1 p.2 hp.1.1]
        exact hp.1.2
    have hγ'_tend : Tendsto (fun p : ℝ × ℝ => γ' p.1 p.2)
        (𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (1, 0)) (𝓝 u) := by
      have hc : Continuous (fun p : ℝ × ℝ => γ' p.1 p.2) :=
        continuous_fst.smul ((((Real.continuous_sin.comp continuous_snd).neg).smul
          continuous_const).add ((Real.continuous_cos.comp continuous_snd).smul continuous_const))
      have h10 : γ' 1 0 = u := by simp [γ']
      exact (h10 ▸ hc.tendsto (1, 0)).mono_left nhdsWithin_le_nhds
    have hγ_tend : Tendsto (fun p : ℝ × ℝ => γ p.1 p.2)
        (𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (1, 0)) (𝓝 q) :=
      hγ_map.mono_right nhdsWithin_le_nhds
    have hD2_tend : Tendsto (fun p : ℝ × ℝ => D2h (γ p.1 p.2))
        (𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (1, 0)) (𝓝 (D2h q)) :=
      (hD2h_cont q (sphere_subset_closedBall hq)).tendsto.comp hγ_map
    have hD_tend : Tendsto (fun p : ℝ × ℝ => Dh (γ p.1 p.2))
        (𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (1, 0)) (𝓝 (Dh q)) :=
      (hDh_cont q (sphere_subset_closedBall hq)).tendsto.comp hγ_map
    have hD2_1 : Tendsto (fun p : ℝ × ℝ => D2h (γ p.1 p.2) (γ' p.1 p.2))
        (𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (1, 0)) (𝓝 (D2h q u)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto (D2h q, u)).comp
        (hD2_tend.prodMk_nhds hγ'_tend)
    have hD2_2 : Tendsto (fun p : ℝ × ℝ => D2h (γ p.1 p.2) (γ' p.1 p.2) (γ' p.1 p.2))
        (𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (1, 0)) (𝓝 (D2h q u u)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto (D2h q u, u)).comp
        (hD2_1.prodMk_nhds hγ'_tend)
    have hD_1 : Tendsto (fun p : ℝ × ℝ => Dh (γ p.1 p.2) (γ p.1 p.2))
        (𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (1, 0)) (𝓝 (Dh q q)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto (Dh q, q)).comp
        (hD_tend.prodMk_nhds hγ_tend)
    exact hD2_2.sub hD_1
  have hg_ev : ∀ᶠ p : ℝ × ℝ in 𝓝[Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)] (1, 0),
      |g p.1 p.2 - L| < ε / 2 := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using
      Metric.tendsto_nhds.1 hg_cont (ε / 2) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hg_ev)
  set s : ℝ := min (δ / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (by positivity) (by norm_num)
  have hs_lt_δ : s < δ := (min_le_left _ _).trans_lt (by linarith)
  have hF_bd : ∀ r : ℝ, 1 - s < r → r < 1 →
      |(h (γ r s) + h (γ r (-s)) - 2 * h (γ r 0)) / s ^ 2 - L| ≤ ε / 2 := fun r hr_lo hr_hi => by
    have hr_pos : 0 < r := by
      have : s ≤ 1 / 2 := min_le_right _ _
      linarith
    have hcomp1 : ∀ t : ℝ, HasDerivAt (fun τ => h (γ r τ)) (Dh (γ r t) (γ' r t)) t := fun t => by
      have hmem : γ r t ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, hγ_norm r t hr_pos.le]; exact hr_hi
      exact (hDh_eq _ hmem).comp_hasDerivAt t (hasDerivAt_greatCircle q u r t)
    have hcomp2 : ∀ t : ℝ, HasDerivAt (fun τ => Dh (γ r τ) (γ' r τ)) (g r t) t := fun t => by
      have hmem : γ r t ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, hγ_norm r t hr_pos.le]; exact hr_hi
      have hDh_t : HasDerivAt (fun τ => Dh (γ r τ)) (D2h (γ r t) (γ' r t)) t :=
        (hD2h_eq _ hmem).comp_hasDerivAt t (hasDerivAt_greatCircle q u r t)
      have hvel_t := hasDerivAt_greatCircle_vel q u r t
      have hprod := hDh_t.clm_apply hvel_t
      convert hprod using 1
      simp only [g, map_neg]
      ring
    let F : ℝ → ℝ := fun t => h (γ r t) + h (γ r (-t)) - 2 * h (γ r 0)
    let F' : ℝ → ℝ := fun t => Dh (γ r t) (γ' r t) - Dh (γ r (-t)) (γ' r (-t))
    let F'' : ℝ → ℝ := fun t => g r t + g r (-t)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
      have hneg : HasDerivAt (fun τ => h (γ r (-τ))) (-(Dh (γ r (-t)) (γ' r (-t)))) t := by
        convert (hcomp1 (-t)).comp t (hasDerivAt_neg t) using 1
        · rfl
        · ring
      have hsum := ((hcomp1 t).fun_add hneg).fun_sub (hasDerivAt_const t (2 * h (γ r 0)))
      convert hsum using 1
      simp only [F', sub_zero]
      ring
    have hF'_deriv : ∀ t : ℝ, HasDerivAt F' (F'' t) t := fun t => by
      have hneg : HasDerivAt (fun τ => Dh (γ r (-τ)) (γ' r (-τ))) (-(g r (-t))) t := by
        convert (hcomp2 (-t)).comp t (hasDerivAt_neg t) using 1
        · rfl
        · ring
      have hsub := (hcomp2 t).fun_sub hneg
      convert hsub using 1
      simp only [F'']
      ring
    have hF0 : F 0 = 0 := by simp [F]; ring
    have hF'0 : F' 0 = 0 := by simp [F']
    -- Cauchy MVT comparing `F` and `t ↦ t^2` on `[0, s]`.
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F' hs_pos
      (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hF_deriv t)
      (g := fun t : ℝ => t ^ 2) (g' := fun t : ℝ => 2 * t)
      (continuous_pow 2).continuousOn
      (fun t _ => by
        convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
        · ext τ; simp [sq]
        · simp only [id_eq]; ring)
    -- MVT for `F'` on `[0, c₁]`.
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope F' F'' hc₁.1
      (fun t _ => (hF'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hF'_deriv t)
    have hF_eq : F s / s ^ 2 = (g r c₂ + g r (-c₂)) / 2 := by
      rw [hF0, sub_zero, zero_pow two_ne_zero, sub_zero] at hc₁_eq
      rw [hF'0, sub_zero, sub_zero] at hc₂_eq
      have hc₁_ne : c₁ ≠ 0 := hc₁.1.ne'
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have h1 : F' c₁ = F'' c₂ * c₁ := by
        rw [hc₂_eq]; field_simp [hc₁_ne]
      rw [h1] at hc₁_eq
      have h2 : s ^ 2 * F'' c₂ = F s * 2 := by
        nlinarith [hc₁.1, hc₁_eq]
      simp only [F''] at h2
      field_simp [hs_ne]
      linarith
    rw [show h (γ r s) + h (γ r (-s)) - 2 * h (γ r 0) = F s from rfl, hF_eq]
    have hpos_dist : dist (r, c₂) (1, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hc₂.1,
        abs_sub_comm, abs_of_pos (by linarith)]
      exact max_lt (by linarith) (hc₂.2.trans (hc₁.2.trans hs_lt_δ))
    have hneg_dist : dist (r, -c₂) (1, 0) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hc₂.1,
        abs_sub_comm, abs_of_pos (by linarith)]
      exact max_lt (by linarith) (hc₂.2.trans (hc₁.2.trans hs_lt_δ))
    have h1 := hδ_bd hpos_dist ⟨⟨hr_pos.le, hr_hi.le⟩, trivial⟩
    have h2 := hδ_bd hneg_dist ⟨⟨hr_pos.le, hr_hi.le⟩, trivial⟩
    have halg : (g r c₂ + g r (-c₂)) / 2 - L = ((g r c₂ - L) + (g r (-c₂) - L)) / 2 := by ring
    rw [halg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (g r c₂ - L) (g r (-c₂) - L)]
  have hlim_r : ∀ t : ℝ, Tendsto (fun r : ℝ => h (γ r t)) (𝓝[<] 1) (𝓝 0) := fun t => by
    have h1 : γ 1 t ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, hγ_norm 1 t zero_le_one]
    have hγ_tend : Tendsto (fun r : ℝ => γ r t) (𝓝[<] 1) (𝓝[closedBall (0 : E) 1] (γ 1 t)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_id.smul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
        rw [mem_closedBall_zero_iff, hγ_norm r t hr.1.le]; exact hr.2.le
    have hcomp := (hh_cont _ (sphere_subset_closedBall h1)).tendsto.comp hγ_tend
    rw [hh_zero _ h1] at hcomp
    exact hcomp
  have hlim_F : Tendsto (fun r : ℝ => |(h (γ r s) + h (γ r (-s)) - 2 * h (γ r 0)) / s ^ 2 - L|)
      (𝓝[<] 1) (𝓝 |L|) := by
    have h1 : Tendsto (fun r : ℝ => (h (γ r s) + h (γ r (-s)) - 2 * h (γ r 0)) / s ^ 2 - L)
        (𝓝[<] 1) (𝓝 ((0 + 0 - 2 * 0) / s ^ 2 - L)) :=
      ((((hlim_r s).add (hlim_r (-s))).sub (tendsto_const_nhds.mul (hlim_r 0))).div_const
        (s ^ 2)).sub tendsto_const_nhds
    simpa using h1.abs
  have hle_half : |L| ≤ ε / 2 := by
    refine le_of_tendsto hlim_F ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - s < 1)] with r hr
    exact hF_bd r hr.1 hr.2
  linarith

/-- Polarized tangential second-derivative identity on `∂B₁(0)`: for `u, w ⊥ q`,
`D2h q u w = Dh q q * ⟪u, w⟫`. -/
theorem ball_jet_tangential_secondFDeriv_bilin {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {D2h : E → Bilin}
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1))
    (hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x)
    (hD2h_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h x) x)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    {q u w : E} (hq : q ∈ sphere (0 : E) 1) (hu : ⟪q, u⟫ = 0) (hw : ⟪q, w⟫ = 0) :
    D2h q u w = Dh q q * ⟪u, w⟫ := by
  have hsum_orth : ⟪q, u + w⟫ = 0 := by rw [inner_add_right, hu, hw, add_zero]
  have h1 := ball_jet_tangential_secondFDeriv_eq hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq
    hh_zero hq hsum_orth
  have h2 := ball_jet_tangential_secondFDeriv_eq hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq
    hh_zero hq hu
  have h3 := ball_jet_tangential_secondFDeriv_eq hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq
    hh_zero hq hw
  have hsym := ball_jet_secondFDeriv_symm hD2h_cont hDh_eq hD2h_eq
    (sphere_subset_closedBall hq) u w
  have hexp : D2h q (u + w) (u + w) = D2h q u u + 2 * D2h q u w + D2h q w w := by
    simp only [map_add, add_apply]
    linarith
  rw [hexp, norm_add_sq_real] at h1
  linarith

/-- Radial limit identification for angular derivatives divided by `ballDist`:
as `t → 0⁺`, `rotDeriv Dh i j ((1 - t) • q) / ballDist ((1 - t) • q) → -D2h q q (rotGen i j q)`. -/
theorem tendsto_rotDeriv_div_ballDist {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {D2h : E → Bilin}
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1))
    (hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x)
    (hD2h_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h x) x)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    (i j : Fin (n + 1)) {q : E} (hq : q ∈ sphere (0 : E) 1) :
    Tendsto (fun t : ℝ => rotDeriv Dh i j ((1 - t) • q) / ballDist ((1 - t) • q))
      (𝓝[>] 0) (𝓝 (-D2h q q (rotGen i j q))) := by
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  let ψ : ℝ → ℝ := fun s => rotDeriv Dh i j (s • q)
  let ψ' : ℝ → ℝ := fun s => Dh (s • q) (rotGen i j q) + s * D2h (s • q) q (rotGen i j q)
  have hψ1 : ψ 1 = 0 := by
    simpa [ψ] using ball_jet_rotDeriv_eq_zero_of_mem_sphere hh_cont hDh_cont hDh_eq hh_zero i j hq
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
    refine (continuousOn_rotDeriv hDh_cont i j).comp
      (continuous_id.smul continuous_const).continuousOn fun s hs => ?_
    rw [mem_closedBall_zero_iff, norm_smul, hq_norm, mul_one, Real.norm_of_nonneg hs.1]
    exact hs.2
  have hψ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := fun s hs => by
    have hmem : s • q ∈ ball (0 : E) 1 := by
      rw [mem_ball_zero_iff, norm_smul, hq_norm, mul_one, Real.norm_of_nonneg hs.1.le]
      exact hs.2
    have hDh_s : HasDerivAt (fun τ : ℝ => Dh (τ • q)) (D2h (s • q) q) s := by
      have hlin : HasDerivAt (fun τ : ℝ => τ • q) q s := by
        simpa using (hasDerivAt_id s).smul_const q
      exact (hD2h_eq _ hmem).comp_hasDerivAt s hlin
    have hvec_s : HasDerivAt (fun τ : ℝ => rotGen i j (τ • q)) (rotGen i j q) s := by
      have hfun : (fun τ : ℝ => rotGen i j (τ • q)) = fun τ : ℝ => τ • rotGen i j q := by
        ext τ; simp [map_smul]
      rw [hfun]
      simpa using (hasDerivAt_id s).smul_const (rotGen i j q)
    have hprod := hDh_s.clm_apply hvec_s
    convert hprod using 1
    · rfl
    · rw [map_smul, map_smul, smul_eq_mul]
      ring
  have hψ'_lim : Tendsto ψ' (𝓝[<] 1) (𝓝 (D2h q q (rotGen i j q))) := by
    have hrad : Tendsto (fun s : ℝ => s • q) (𝓝[<] 1) (𝓝[closedBall (0 : E) 1] q) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun s : ℝ => s • q) := continuous_id.smul continuous_const
        have h1q : (1 : ℝ) • q = q := one_smul ℝ q
        exact (h1q ▸ hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
        rw [mem_closedBall_zero_iff, norm_smul, hq_norm, mul_one, Real.norm_of_nonneg hs.1.le]
        exact hs.2.le
    have h1 : Tendsto (fun s : ℝ => Dh (s • q) (rotGen i j q)) (𝓝[<] 1) (𝓝 0) := by
      have hzero : Dh q (rotGen i j q) = 0 :=
        ball_jet_rotDeriv_eq_zero_of_mem_sphere hh_cont hDh_cont hDh_eq hh_zero i j hq
      have ht := ((ContinuousLinearMap.apply ℝ ℝ (rotGen i j q)).continuous.tendsto _).comp
        ((hDh_cont q (sphere_subset_closedBall hq)).tendsto.comp hrad)
      rw [← hzero]
      exact ht
    have h2 : Tendsto (fun s : ℝ => s * D2h (s • q) q (rotGen i j q))
        (𝓝[<] 1) (𝓝 (1 * D2h q q (rotGen i j q))) := by
      have ht := ((ContinuousLinearMap.apply ℝ ℝ (rotGen i j q)).continuous.comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) q).continuous).continuousAt.tendsto.comp
        ((hD2h_cont q (sphere_subset_closedBall hq)).tendsto.comp hrad)
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).mul ht
    simpa [ψ'] using h1.add h2
  -- Show `ψ (1 - t) / t → -D2h q q (rotGen i j q)` via 1D MVT on `[1 - t, 1]`.
  have hquot_t : Tendsto (fun t : ℝ => ψ (1 - t) / t) (𝓝[>] 0) (𝓝 (-D2h q q (rotGen i j q))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev := Metric.tendsto_nhds.1 hψ'_lim ε hε
    obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos (by norm_num : (0 : ℝ) < 1))] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_lt1 : t < 1 := ht.2.trans_le (min_le_right _ _)
    have ht_lt_δ : t < δ := ht.2.trans_le (min_le_left _ _)
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' (by linarith : 1 - t < 1)
      (hψ_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun s hs => hψ_deriv s ⟨by linarith [hs.1], hs.2⟩)
    have hψ_div : ψ (1 - t) / t = -ψ' c := by
      rw [hψ1, zero_sub, show 1 - (1 - t) = t by ring] at hc_eq
      rw [hc_eq, neg_div, neg_neg]
    have hc_dist : dist c 1 < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hc.2])]
      linarith [hc.1]
    have hbd := hδ_bd hc_dist hc.2
    rw [Real.dist_eq] at hbd ⊢
    rw [hψ_div, show -ψ' c - -D2h q q (rotGen i j q) = -(ψ' c - D2h q q (rotGen i j q)) by ring,
      abs_neg]
    exact hbd
  have hden : Tendsto (fun t : ℝ => 1 - t / 2) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => 1 - t / 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0 / 2)) :=
      tendsto_const_nhds.sub
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).div_const (2 : ℝ))
    simpa using h
  have hfinal := hquot_t.div hden one_ne_zero
  simp only [div_one] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have hbd_eq : ballDist ((1 - t) • q) = t * (1 - t / 2) := by
    rw [ballDist_def, norm_smul, hq_norm, mul_one, Real.norm_of_nonneg (by linarith [ht.2])]
    ring
  simp only [Pi.div_apply, ψ, hbd_eq]
  rw [div_div]

/-- Uniqueness corollary: if `rotDeriv Dh i j x / ballDist x` approaches `ℓ q` at a Hölder rate
on `ball 0 1`, then `ℓ q = -D2h q q (rotGen i j q)`. -/
theorem eq_neg_secondFDeriv_rotGen_of_ballDist_holder
    {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {D2h : E → Bilin}
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1))
    (hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x)
    (hD2h_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h x) x)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    (i j : Fin (n + 1)) {q : E} (hq : q ∈ sphere (0 : E) 1) {lq C γ : ℝ} (hγ : 0 < γ)
    (hhol : ∀ x ∈ ball (0 : E) 1, |rotDeriv Dh i j x / ballDist x - lq| ≤ C * ‖x - q‖ ^ γ) :
    lq = -D2h q q (rotGen i j q) := by
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hlim1 := tendsto_rotDeriv_div_ballDist hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq
    hh_zero i j hq
  have hlim2 : Tendsto (fun t : ℝ => rotDeriv Dh i j ((1 - t) • q) / ballDist ((1 - t) • q))
      (𝓝[>] 0) (𝓝 lq) := by
    have hzero : Tendsto (fun t : ℝ => C * t ^ γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ => t ^ γ) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ γ)) :=
        ((Real.continuous_rpow_const hγ.le).continuousAt (x := (0 : ℝ))).tendsto.comp
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      simpa [Real.zero_rpow hγ.ne'] using tendsto_const_nhds.mul ht
    have hdiff : Tendsto (fun t : ℝ =>
        rotDeriv Dh i j ((1 - t) • q) / ballDist ((1 - t) • q) - lq)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      have hmem : (1 - t) • q ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, norm_smul, hq_norm, mul_one,
          Real.norm_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]
      have hdist : ‖(1 - t) • q - q‖ = t := by
        rw [show (1 - t) • q - q = (-t) • q by module, norm_smul, hq_norm, mul_one,
          Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]
      simpa [Real.norm_eq_abs, hdist] using hhol _ hmem
    simpa using hdiff.add_const lq
  exact tendsto_nhds_unique hlim2 hlim1

/-- Pointwise boundary mixed-derivative bound from a global `ballDist` barrier bound. -/
theorem abs_secondFDeriv_rotGen_le_of_ballDist_bound
    {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {D2h : E → Bilin}
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1))
    (hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x)
    (hD2h_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h x) x)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    (i j : Fin (n + 1)) {q : E} (hq : q ∈ sphere (0 : E) 1) {M : ℝ}
    (hbd : ∀ x ∈ ball (0 : E) 1, |rotDeriv Dh i j x| ≤ M * ballDist x) :
    |D2h q q (rotGen i j q)| ≤ M := by
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hlim := (tendsto_rotDeriv_div_ballDist hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq
    hh_zero i j hq).abs
  rw [abs_neg] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have hmem : (1 - t) • q ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, hq_norm, mul_one, Real.norm_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have hd_pos := ballDist_pos_of_mem_ball hmem
  rw [abs_div, abs_of_pos hd_pos]
  exact (div_le_iff₀ hd_pos).2 (hbd _ hmem)

/-! ### 4. Tangential-Normal Bilinear Decomposition at the Boundary -/

/-- Decompose a symmetric bilinear form `B` at a unit vector `q ∈ ∂B₁(0)` into pure tangential,
mixed tangential-normal, and pure normal parts. -/
theorem bilin_decomp_at_sphere {B : Bilin} (hB_sym : ∀ u w : E, B u w = B w u)
    (q a b : E) :
    B a b =
      B (a - ⟪a, q⟫ • q) (b - ⟪b, q⟫ • q) +
      ⟪a, q⟫ * B q (b - ⟪b, q⟫ • q) +
      ⟪b, q⟫ * B q (a - ⟪a, q⟫ • q) +
      (⟪a, q⟫ * ⟪b, q⟫) * B q q := by
  set aT : E := a - ⟪a, q⟫ • q
  set bT : E := b - ⟪b, q⟫ • q
  have ha : a = aT + ⟪a, q⟫ • q := by simp [aT]
  have hb : b = bT + ⟪b, q⟫ • q := by simp [bT]
  conv_lhs => rw [ha, hb]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hB_sym aT q]
  ring

/-- Mixed tangential-normal component expressed as a finite sum over rotation generators. -/
theorem bilin_normal_tangent_eq_sum_rotGen (B : Bilin) {q : E} (hq : ‖q‖ = 1) (a : E) :
    B q (a - ⟪a, q⟫ • q) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * a i) * B q (rotGen i j q) := by
  rw [sub_inner_smul_eq_sum_rotGen hq a]
  simp [map_sum, map_smul, smul_eq_mul]

/-- Exact formula for `D2h q a b` of a `C²`-jet vanishing on `∂B₁(0)` in terms of `Dh q q`,
the mixed rotation derivatives `D2h q q (rotGen i j q)`, and the pure normal entry `D2h q q q`. -/
theorem ball_jet_secondFDeriv_decomp {h : E → ℝ} {Dh : E → E →L[ℝ] ℝ} {D2h : E → Bilin}
    (hh_cont : ContinuousOn h (closedBall (0 : E) 1))
    (hDh_cont : ContinuousOn Dh (closedBall (0 : E) 1))
    (hD2h_cont : ContinuousOn D2h (closedBall (0 : E) 1))
    (hDh_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt h (Dh x) x)
    (hD2h_eq : ∀ x ∈ ball (0 : E) 1, HasFDerivAt Dh (D2h x) x)
    (hh_zero : ∀ q ∈ sphere (0 : E) 1, h q = 0)
    {q : E} (hq : q ∈ sphere (0 : E) 1) (a b : E) :
    D2h q a b =
      Dh q q * (⟪a, b⟫ - ⟪a, q⟫ * ⟪b, q⟫) +
      ⟪a, q⟫ * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * b i) * D2h q q (rotGen i j q)) +
      ⟪b, q⟫ * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (q j * a i) * D2h q q (rotGen i j q)) +
      (⟪a, q⟫ * ⟪b, q⟫) * D2h q q q := by
  have hq_norm : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hsym := ball_jet_secondFDeriv_symm hD2h_cont hDh_eq hD2h_eq (sphere_subset_closedBall hq)
  rw [bilin_decomp_at_sphere hsym q a b,
    bilin_normal_tangent_eq_sum_rotGen (D2h q) hq_norm b,
    bilin_normal_tangent_eq_sum_rotGen (D2h q) hq_norm a]
  have haT : ⟪q, a - ⟪a, q⟫ • q⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq_norm, one_pow,
      mul_one, real_inner_comm]
    ring
  have hbT : ⟪q, b - ⟪b, q⟫ • q⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq_norm, one_pow,
      mul_one, real_inner_comm]
    ring
  rw [ball_jet_tangential_secondFDeriv_bilin hh_cont hDh_cont hD2h_cont hDh_eq hD2h_eq hh_zero
    hq haT hbT]
  have hinner_T : ⟪a - ⟪a, q⟫ • q, b - ⟪b, q⟫ • q⟫ = ⟪a, b⟫ - ⟪a, q⟫ * ⟪b, q⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hq_norm, one_pow, mul_one, real_inner_comm q b]
    ring
  rw [hinner_T]

end TauCeti.PDE
