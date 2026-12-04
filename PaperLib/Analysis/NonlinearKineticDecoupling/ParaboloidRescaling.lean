module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DefMultilinea
public import PaperLib.Analysis.NonlinearKineticDecoupling.DefParaboloid
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceGeometry

import PaperLib.Analysis.NonlinearKineticDecoupling.DecouplingBound

/-!
# Parabolic Rescaling, Dyadic Grid Caps, and Sharp Tube Majorants

Parabolic-scaling, dyadic grid-cap, decoupling-invariance, and sharp tube-majorant
infrastructure for Bourgain–Demeter ball inflation and $\ell^2(L^p)$ paraboloid decoupling.

## Main declarations

* Parabolic rescaling: `MeasureTheory.parabLift`, `MeasureTheory.parabRescaleCLE`,
  `MeasureTheory.det_parabRescaleCLE`, `MeasureTheory.adjointEquiv_parabRescaleCLE_eq`.
* Dyadic grid caps & refinement: `MeasureTheory.ParabGridIdx`, `MeasureTheory.parabGridCenter`,
  `MeasureTheory.parabGridCap`, `MeasureTheory.parabRefineEquiv`,
  `MeasureTheory.parabGridCap_rescale_iff`, `MeasureTheory.parabGridCap_refine_subset`,
  `MeasureTheory.parabGridCap_bounded_overlap`.
* Decoupling predicate & invariance: `MeasureTheory.IsParabGridSupported`,
  `MeasureTheory.isParabGridSupported_zero`, `MeasureTheory.exists_not_isParabGridSupported_fin2`,
  `MeasureTheory.exists_nonzero_isParabGridSupported_fin2`, `MeasureTheory.StdParabDecoupling`,
  `MeasureTheory.not_stdParabDecoupling_of_lt_one`, `MeasureTheory.parabRescale_decoupling`,
  `MeasureTheory.stdParabDecoupling_trivial`, `MeasureTheory.stdParabDecoupling_aperture_boost`.
* Tube majorant & lattice splitting: `MeasureTheory.tube_majorant_lq_le`,
  `MeasureTheory.eLpNorm_prodWeightMeasure_le_tsum_cube`, `MeasureTheory.translateSchwartz`,
  `MeasureTheory.eLpNorm_translate_prodWeightMeasure_le`.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform ContinuousLinearMap
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Parabolic Rescaling Continuous Linear Equivalence -/

section ParabRescale

/-- Lifting a horizontal point $c \in \mathbb{R}^m$ to the paraboloid point
$(c, \frac{1}{2} \lVert c \rVert^2) \in \mathbb{R}^{m + 1}$. -/
noncomputable def parabLift {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (hypersurfaceStdParaboloid m c) (fun i : Fin m ↦ c i))

/-- Horizontal coordinates of `parabLift c` recover `c`. -/
@[simp] lemma parabLift_castSucc {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    parabLift c i.castSucc = c i := by simp [parabLift]

/-- Vertical coordinate of `parabLift c` equals `hypersurfaceStdParaboloid m c`. -/
@[simp] lemma parabLift_last {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) :
    parabLift c (Fin.last m) = hypersurfaceStdParaboloid m c := by simp [parabLift]

/-- Parabolic rescaling automorphism on $\mathbb{R}^{m + 1}$ sending
$(v', v_m) \mapsto (\rho v', \rho \langle c, v' \rangle + \rho^2 v_m)$. -/
noncomputable def parabRescaleCLE {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {ρ : ℝ} (hρ : 0 < ρ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ WithLp.toLp 2 (Fin.lastCases
        (ρ * (∑ i : Fin m, c i * v i.castSucc) + ρ ^ 2 * v (Fin.last m))
        (fun i : Fin m ↦ ρ * v i.castSucc))
      invFun := fun w ↦ WithLp.toLp 2 (Fin.lastCases
        (ρ⁻¹ ^ 2 * (w (Fin.last m) - ∑ i : Fin m, c i * w i.castSucc))
        (fun i : Fin m ↦ ρ⁻¹ * w i.castSucc))
      map_add' := fun u v ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [mul_add, Finset.sum_add_distrib]; ring
        · simp [mul_add]
      map_smul' := fun r v ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            Fin.lastCases_last, RingHom.id_apply]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          · ring
        · simp [mul_left_comm]
      left_inv := fun v ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          have hsum : ∑ i : Fin m, c i * (ρ * v i.castSucc) =
              ρ * ∑ i : Fin m, c i * v i.castSucc := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hsum, add_sub_cancel_left]
          field_simp [hρ.ne']
        · simp [hρ.ne']
      right_inv := fun w ↦ by
        ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          have hsum : ρ * ∑ i : Fin m, c i * (ρ⁻¹ * w i.castSucc) =
              ∑ i : Fin m, c i * w i.castSucc := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hρ.ne']
          rw [hsum]
          have hρ2 : ρ ^ 2 * ρ⁻¹ ^ 2 = 1 := by field_simp [hρ.ne']
          linear_combination (w (Fin.last m) - ∑ i : Fin m, c i * w i.castSucc) * hρ2
        · simp [hρ.ne'] }

/-- Horizontal coordinates of `parabRescaleCLE c hρ v` scale by `ρ`. -/
@[simp] lemma parabRescaleCLE_castSucc {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {ρ : ℝ} (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    parabRescaleCLE c hρ v i.castSucc = ρ * v i.castSucc := by simp [parabRescaleCLE]

/-- Vertical coordinate of `parabRescaleCLE c hρ v` equals `ρ ⟨c, v'⟩ + ρ^2 v_m`. -/
@[simp] lemma parabRescaleCLE_last {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {ρ : ℝ} (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    parabRescaleCLE c hρ v (Fin.last m) =
      ρ * (∑ i : Fin m, c i * v i.castSucc) + ρ ^ 2 * v (Fin.last m) := by simp [parabRescaleCLE]

/-- Horizontal coordinates of `(parabRescaleCLE c hρ).symm w` scale by `ρ⁻¹`. -/
@[simp] lemma parabRescaleCLE_symm_castSucc {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {ρ : ℝ}
    (hρ : 0 < ρ) (w : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    (parabRescaleCLE c hρ).symm w i.castSucc = ρ⁻¹ * w i.castSucc := by simp [parabRescaleCLE]

/-- Vertical coordinate of `(parabRescaleCLE c hρ).symm w` equals `ρ⁻¹ ^ 2 (w_m - ⟨c, w'⟩)`. -/
@[simp] lemma parabRescaleCLE_symm_last {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {ρ : ℝ} (hρ : 0 < ρ)
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    (parabRescaleCLE c hρ).symm w (Fin.last m) =
      ρ⁻¹ ^ 2 * (w (Fin.last m) - ∑ i : Fin m, c i * w i.castSucc) := by simp [parabRescaleCLE]

/-- Exact transformation of the paraboloid vertical distance under `parabRescaleCLE`. -/
lemma parabRescaleCLE_parab_diff {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {ρ : ℝ} (hρ : 0 < ρ)
    (η : EuclideanSpace ℝ (Fin (m + 1))) :
    let ξ := parabRescaleCLE c hρ η + parabLift c
    hypersurfaceHorizProj ξ = ρ • hypersurfaceHorizProj η + c ∧
      ξ (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ) =
        ρ ^ 2 * (η (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj η)) := by
  intro ξ
  have hhor : hypersurfaceHorizProj ξ = ρ • hypersurfaceHorizProj η + c := by
    ext i; simp [ξ, hypersurfaceHorizProj_apply]
  refine ⟨hhor, ?_⟩
  rw [hypersurfaceStdParaboloid_eq_sum, hypersurfaceStdParaboloid_eq_sum]
  have hlast : ξ (Fin.last m) =
      ρ * (∑ i : Fin m, c i * η i.castSucc) + ρ ^ 2 * η (Fin.last m) +
        (1 / 2 : ℝ) * ∑ i : Fin m, (c i) ^ 2 := by
    dsimp only [ξ]
    rw [WithLp.ofLp_add, Pi.add_apply, parabRescaleCLE_last, parabLift_last,
      hypersurfaceStdParaboloid_eq_sum]
  have hsq : ∑ i : Fin m, (hypersurfaceHorizProj ξ i) ^ 2 =
      ρ ^ 2 * (∑ i : Fin m, (η i.castSucc) ^ 2) +
        2 * ρ * (∑ i : Fin m, c i * η i.castSucc) + ∑ i : Fin m, (c i) ^ 2 := by
    calc ∑ i : Fin m, (hypersurfaceHorizProj ξ i) ^ 2
        = ∑ i : Fin m, (ρ ^ 2 * (η i.castSucc) ^ 2 +
            2 * ρ * (c i * η i.castSucc) + (c i) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hhor]; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, hypersurfaceHorizProj_apply]; ring
      _ = ρ ^ 2 * (∑ i : Fin m, (η i.castSucc) ^ 2) +
            2 * ρ * (∑ i : Fin m, c i * η i.castSucc) + ∑ i : Fin m, (c i) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlast, hsq]; simp only [hypersurfaceHorizProj_apply]; ring

/-- Determinant of `parabRescaleCLE c hρ` equals $\rho^{m + 2}$. -/
theorem det_parabRescaleCLE {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {ρ : ℝ} (hρ : 0 < ρ) :
    LinearMap.det (parabRescaleCLE c hρ : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (m + 1))) = ρ ^ (m + 2) := by
  let ob := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let b := ob.toBasis
  rw [← LinearMap.det_toMatrix b]
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    LinearMap.toMatrix b b (parabRescaleCLE c hρ : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] _)
  have hM_apply : ∀ i j : Fin (m + 1), M i j = (parabRescaleCLE c hρ (ob j)) i := fun i j ↦ by
    dsimp only [M, b]; rw [LinearMap.toMatrix_apply, ob.coe_toBasis, ob.coe_toBasis_repr_apply]; rfl
  have hlow : M.BlockTriangular OrderDual.toDual := fun i j hij ↦ by
    have hlt : i < j := hij
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last j)))
    rw [hM_apply, parabRescaleCLE_castSucc]
    have hbj : (ob j) i'.castSucc = 0 := by simp [ob, EuclideanSpace.basisFun_apply, ne_of_lt hlt]
    rw [hbj, mul_zero]
  change M.det = ρ ^ (m + 2)
  rw [Matrix.det_of_isLowerTriangular M hlow, Fin.prod_univ_castSucc]
  have hdiag_i : ∀ i : Fin m, M i.castSucc i.castSucc = ρ := fun i ↦ by
    rw [hM_apply, parabRescaleCLE_castSucc]; simp [ob, EuclideanSpace.basisFun_apply]
  have hdiag_last : M (Fin.last m) (Fin.last m) = ρ ^ 2 := by
    rw [hM_apply, parabRescaleCLE_last]; simp [ob, EuclideanSpace.basisFun_apply]
  simp_rw [hdiag_i]
  rw [hdiag_last, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add]

/-- Exact formula for the adjoint `(parabRescaleCLE c hρ).adjointEquiv` on horizontal and vertical
coordinates, matching `paraboloidNormalTube` to the exact sign. -/
theorem adjointEquiv_parabRescaleCLE_eq {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {ρ : ℝ}
    (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    (parabRescaleCLE c hρ).adjointEquiv u = WithLp.toLp 2 (Fin.lastCases
      (ρ ^ 2 * u (Fin.last m))
      (fun i : Fin m ↦ ρ * (u i.castSucc + c i * u (Fin.last m)))) := by
  refine ext_inner_right ℝ fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ ?_
  rw [ContinuousLinearEquiv.adjointEquiv_apply, ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
    ContinuousLinearEquiv.coe_coe, parabRescaleCLE_castSucc, parabRescaleCLE_last,
    Fin.lastCases_castSucc, Fin.lastCases_last]
  have h1 : ∑ i : Fin m, v i.castSucc * (ρ * (u i.castSucc + c i * u (Fin.last m))) =
      (∑ i : Fin m, ρ * v i.castSucc * u i.castSucc) +
        ρ * (∑ i : Fin m, c i * v i.castSucc) * u (Fin.last m) := by
    calc ∑ i : Fin m, v i.castSucc * (ρ * (u i.castSucc + c i * u (Fin.last m)))
        = ∑ i : Fin m, (ρ * v i.castSucc * u i.castSucc +
            ρ * (c i * v i.castSucc) * u (Fin.last m)) := Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin m, ρ * v i.castSucc * u i.castSucc) +
            ∑ i : Fin m, ρ * (c i * v i.castSucc) * u (Fin.last m) := Finset.sum_add_distrib
      _ = (∑ i : Fin m, ρ * v i.castSucc * u i.castSucc) +
            ρ * (∑ i : Fin m, c i * v i.castSucc) * u (Fin.last m) := by
          congr 1; rw [Finset.mul_sum, Finset.sum_mul]
  rw [h1]; ring

/-- Horizontal coordinate formula for `(parabRescaleCLE c hρ).adjointEquiv u`. -/
lemma adjointEquiv_parabRescaleCLE_castSucc {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {ρ : ℝ}
    (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    (parabRescaleCLE c hρ).adjointEquiv u i.castSucc =
      ρ * (u i.castSucc + c i * u (Fin.last m)) := by rw [adjointEquiv_parabRescaleCLE_eq]; simp

/-- Vertical coordinate formula for `(parabRescaleCLE c hρ).adjointEquiv u`. -/
lemma adjointEquiv_parabRescaleCLE_last {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {ρ : ℝ}
    (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    (parabRescaleCLE c hρ).adjointEquiv u (Fin.last m) = ρ ^ 2 * u (Fin.last m) := by
  rw [adjointEquiv_parabRescaleCLE_eq]; simp

end ParabRescale

/-! ### Section 2: Dyadic Frequency Grid Caps and Refinement -/

section ParabGrid

/-- Index type `Fin m → Fin N` for the canonical $N^m$ grid tiling of $[-1, 1]^m$. -/
abbrev ParabGridIdx (m N : ℕ) := Fin m → Fin N

/-- Center $-1 + (2 k_i + 1) / N \in (-1, 1)$ of the `idx`-th grid cap at scale $N$. -/
noncomputable def parabGridCenter (m N : ℕ) (idx : ParabGridIdx m N) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ -1 + (2 * (idx i : ℝ) + 1) / (N : ℝ)

/-- Coordinate evaluation formula for `parabGridCenter m N idx`. -/
@[simp] lemma parabGridCenter_apply (m N : ℕ) (idx : ParabGridIdx m N) (i : Fin m) :
    parabGridCenter m N idx i = -1 + (2 * (idx i : ℝ) + 1) / (N : ℝ) := rfl

/-- Every grid center coordinate lies in `[-(1 - 1 / N), 1 - 1 / N]`. -/
lemma abs_parabGridCenter_le {m N : ℕ} (hN : 1 ≤ N) (idx : ParabGridIdx m N) (i : Fin m) :
    |parabGridCenter m N idx i| ≤ 1 - 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt : ((idx i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (idx i).isLt
  have hge : (0 : ℝ) ≤ (idx i : ℝ) := Nat.cast_nonneg _
  rw [parabGridCenter_apply, abs_le]; constructor
  · linarith [div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 2 * (idx i : ℝ) + 1 by linarith) hN_pos.le]
  · have h2 := div_le_div_of_nonneg_right (show 2 * (idx i : ℝ) + 1 ≤ 2 * (N : ℝ) - 1 by linarith)
      hN_pos.le
    rw [sub_div, mul_div_cancel_right₀ 2 hN_pos.ne'] at h2; linarith

/-- Every grid center coordinate has absolute value at most `1`. -/
lemma abs_parabGridCenter_le_one {m N : ℕ} (hN : 1 ≤ N) (idx : ParabGridIdx m N) (i : Fin m) :
    |parabGridCenter m N idx i| ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  linarith [abs_parabGridCenter_le hN idx i, show (0 : ℝ) < 1 / (N : ℝ) by positivity]

/-- Aperture-$A$ vertical neighborhood of the standard paraboloid over the `idx`-th grid cap
of horizontal half-width $A / N$ and vertical thickness $A / N^2$. -/
noncomputable def parabGridCap (m N : ℕ) (A : ℝ) (idx : ParabGridIdx m N) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  hypersurfaceVerticalNbhd (hypersurfaceStdParaboloid m) (A / (N : ℝ) ^ 2)
    (hypersurfaceCube (parabGridCenter m N idx) (2 * A / (N : ℝ)))

/-- Membership characterization for `parabGridCap m N A idx`. -/
lemma mem_parabGridCap_iff {m N : ℕ} {A : ℝ} {idx : ParabGridIdx m N}
    {ξ : EuclideanSpace ℝ (Fin (m + 1))} :
    ξ ∈ parabGridCap m N A idx ↔
      (∀ i : Fin m, |ξ i.castSucc - parabGridCenter m N idx i| ≤ A / (N : ℝ)) ∧
        |ξ (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ)| ≤
          A / (N : ℝ) ^ 2 := by
  simp only [parabGridCap, mem_hypersurfaceVerticalNbhd_iff, mem_hypersurfaceCube_iff,
    hypersurfaceHorizProj_apply]
  have hdiv : 2 * A / (N : ℝ) / 2 = A / (N : ℝ) := by ring
  simp only [hdiv]

/-- Canonical grid refinement map `(a, b) ↦ (i ↦ a_i * N₂ + b_i)`. -/
def parabRefineIdx {m N₁ N₂ : ℕ} (a : ParabGridIdx m N₁) (b : ParabGridIdx m N₂) :
    ParabGridIdx m (N₁ * N₂) :=
  fun i ↦ ⟨(a i : ℕ) * N₂ + (b i : ℕ), by
    have ha : (a i : ℕ) + 1 ≤ N₁ := (a i).isLt
    have hb : (b i : ℕ) < N₂ := (b i).isLt
    calc (a i : ℕ) * N₂ + (b i : ℕ) < (a i : ℕ) * N₂ + N₂ := Nat.add_lt_add_left hb _
      _ = ((a i : ℕ) + 1) * N₂ := by ring
      _ ≤ N₁ * N₂ := Nat.mul_le_mul_right N₂ ha⟩

/-- Natural-number value of the `i`-th coordinate of `parabRefineIdx a b`. -/
lemma parabRefineIdx_val {m N₁ N₂ : ℕ} (a : ParabGridIdx m N₁) (b : ParabGridIdx m N₂)
    (i : Fin m) : (parabRefineIdx a b i : ℕ) = (a i : ℕ) * N₂ + (b i : ℕ) := rfl

/-- Bijection between pairs of grid indices at scales `N₁, N₂` and grid indices at `N₁ * N₂`. -/
def parabRefineEquiv (m N₁ N₂ : ℕ) (hN₂ : 0 < N₂) :
    ParabGridIdx m N₁ × ParabGridIdx m N₂ ≃ ParabGridIdx m (N₁ * N₂) where
  toFun p := parabRefineIdx p.1 p.2
  invFun idx := (fun i ↦ ⟨(idx i : ℕ) / N₂,
      Nat.div_lt_of_lt_mul (mul_comm N₁ N₂ ▸ (idx i).isLt)⟩,
    fun i ↦ ⟨(idx i : ℕ) % N₂, Nat.mod_lt _ hN₂⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · change ((a i : ℕ) * N₂ + (b i : ℕ)) / N₂ = (a i : ℕ)
      rw [mul_comm (a i : ℕ) N₂, Nat.mul_add_div hN₂, Nat.div_eq_of_lt (b i).isLt, add_zero]
    · change ((a i : ℕ) * N₂ + (b i : ℕ)) % N₂ = (b i : ℕ)
      rw [mul_comm (a i : ℕ) N₂, Nat.mul_add_mod, Nat.mod_eq_of_lt (b i).isLt]
  right_inv idx := by
    funext i; apply Fin.ext
    change ((idx i : ℕ) / N₂) * N₂ + (idx i : ℕ) % N₂ = (idx i : ℕ)
    rw [mul_comm, Nat.div_add_mod]

/-- Evaluation formula for `parabRefineEquiv` in terms of `parabRefineIdx`. -/
lemma parabRefineEquiv_apply {m N₁ N₂ : ℕ} (hN₂ : 0 < N₂)
    (p : ParabGridIdx m N₁ × ParabGridIdx m N₂) :
    parabRefineEquiv m N₁ N₂ hN₂ p = parabRefineIdx p.1 p.2 := rfl

/-- Exact center identity `c_{a, b} = c_a + N₁⁻¹ • c_b` for dyadic grid refinement. -/
lemma parabGridCenter_refine {m N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (a : ParabGridIdx m N₁) (b : ParabGridIdx m N₂) :
    parabGridCenter m (N₁ * N₂) (parabRefineIdx a b) =
      parabGridCenter m N₁ a + ((N₁ : ℝ)⁻¹) • parabGridCenter m N₂ b := by
  have h1 : (N₁ : ℝ) ≠ 0 := by positivity
  have h2 : (N₂ : ℝ) ≠ 0 := by positivity
  ext i
  simp only [parabGridCenter_apply, parabRefineIdx, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
  field_simp [h1, h2]; ring

/-- Exact invariance of `parabGridCap` under `parabRescaleCLE` around a coarse grid center. -/
theorem parabGridCap_rescale_iff {m N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (A : ℝ)
    (a : ParabGridIdx m N₁) (b : ParabGridIdx m N₂) (η : EuclideanSpace ℝ (Fin (m + 1))) :
    let hρ : (0 : ℝ) < (N₁ : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hN₁)
    parabRescaleCLE (parabGridCenter m N₁ a) hρ η + parabLift (parabGridCenter m N₁ a) ∈
        parabGridCap m (N₁ * N₂) A (parabRefineIdx a b) ↔
      η ∈ parabGridCap m N₂ A b := by
  intro hρ
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN₂
  have hdiff := parabRescaleCLE_parab_diff (parabGridCenter m N₁ a) hρ η
  rw [mem_parabGridCap_iff, mem_parabGridCap_iff, hdiff.2]
  have hcent := parabGridCenter_refine hN₁ hN₂ a b
  have hhor : ∀ i : Fin m,
      |(parabRescaleCLE (parabGridCenter m N₁ a) hρ η + parabLift (parabGridCenter m N₁ a))
          i.castSucc - parabGridCenter m (N₁ * N₂) (parabRefineIdx a b) i| ≤
        A / ((N₁ * N₂ : ℕ) : ℝ) ↔
      |η i.castSucc - parabGridCenter m N₂ b i| ≤ A / (N₂ : ℝ) := fun i ↦ by
    have hsub : (parabRescaleCLE (parabGridCenter m N₁ a) hρ η +
          parabLift (parabGridCenter m N₁ a)) i.castSucc -
          parabGridCenter m (N₁ * N₂) (parabRefineIdx a b) i =
        (N₁ : ℝ)⁻¹ * (η i.castSucc - parabGridCenter m N₂ b i) := by
      rw [hcent]; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, parabRescaleCLE_castSucc, parabLift_castSucc]; ring
    rw [hsub, abs_mul, abs_inv, abs_of_pos hN₁_pos, Nat.cast_mul,
      show A / ((N₁ : ℝ) * (N₂ : ℝ)) = (N₁ : ℝ)⁻¹ * (A / (N₂ : ℝ)) by
        field_simp [hN₁_pos.ne', hN₂_pos.ne']]
    exact mul_le_mul_iff_right₀ hρ
  have hvert :
      |(N₁ : ℝ)⁻¹ ^ 2 * (η (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj η))| ≤
        A / ((N₁ * N₂ : ℕ) : ℝ) ^ 2 ↔
      |η (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj η)| ≤
        A / (N₂ : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_pos (pow_pos hρ 2), Nat.cast_mul,
      show A / ((N₁ : ℝ) * (N₂ : ℝ)) ^ 2 = (N₁ : ℝ)⁻¹ ^ 2 * (A / (N₂ : ℝ) ^ 2) by
        field_simp [hN₁_pos.ne', hN₂_pos.ne']]
    exact mul_le_mul_iff_right₀ (pow_pos hρ 2)
  exact and_congr (forall_congr' hhor) hvert

/-- Zero-aperture-loss nesting of refined grid caps for all $A \ge 1$. -/
lemma parabGridCap_refine_subset {m N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {A : ℝ} (hA : 1 ≤ A) (a : ParabGridIdx m N₁) (b : ParabGridIdx m N₂) :
    parabGridCap m (N₁ * N₂) A (parabRefineIdx a b) ⊆ parabGridCap m N₁ A a := by
  intro ξ hξ
  rw [mem_parabGridCap_iff] at hξ ⊢
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN₂
  have hN₂_ge1 : (1 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hcent := congrFun (congrArg WithLp.ofLp (parabGridCenter_refine hN₁ hN₂ a b)) i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcent
    have htri : |ξ i.castSucc - parabGridCenter m N₁ a i| ≤
        |ξ i.castSucc - parabGridCenter m (N₁ * N₂) (parabRefineIdx a b) i| +
          (N₁ : ℝ)⁻¹ * |parabGridCenter m N₂ b i| := by
      calc |ξ i.castSucc - parabGridCenter m N₁ a i|
          = |(ξ i.castSucc - parabGridCenter m (N₁ * N₂) (parabRefineIdx a b) i) +
              (N₁ : ℝ)⁻¹ * parabGridCenter m N₂ b i| := by rw [hcent]; ring_nf
        _ ≤ _ := by
            simpa [abs_mul, abs_inv, abs_of_pos hN₁_pos] using
              abs_add_le (ξ i.castSucc - parabGridCenter m (N₁ * N₂) (parabRefineIdx a b) i)
                ((N₁ : ℝ)⁻¹ * parabGridCenter m N₂ b i)
    have hcb := abs_parabGridCenter_le hN₂ b i
    have h1 := hξ.1 i
    rw [Nat.cast_mul] at h1
    have hbound : A / ((N₁ : ℝ) * (N₂ : ℝ)) + (N₁ : ℝ)⁻¹ * (1 - 1 / (N₂ : ℝ)) ≤ A / (N₁ : ℝ) := by
      have hsub : A / (N₁ : ℝ) - (A / ((N₁ : ℝ) * (N₂ : ℝ)) + (N₁ : ℝ)⁻¹ * (1 - 1 / (N₂ : ℝ))) =
          (A - 1) * ((N₂ : ℝ) - 1) / ((N₁ : ℝ) * (N₂ : ℝ)) := by
        field_simp [hN₁_pos.ne', hN₂_pos.ne']; ring
      have hnn : 0 ≤ (A - 1) * ((N₂ : ℝ) - 1) / ((N₁ : ℝ) * (N₂ : ℝ)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    exact htri.trans
      ((add_le_add h1 (mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr hN₁_pos.le))).trans hbound)
  · refine hξ.2.trans ?_
    rw [Nat.cast_mul, mul_pow]
    refine div_le_div_of_nonneg_left (by linarith) (pow_pos hN₁_pos 2) ?_
    nlinarith [pow_pos hN₁_pos 2, show (1 : ℝ) ≤ (N₂ : ℝ) ^ 2 by nlinarith]

/-- Coarsening by a factor `N₂ ≥ A` absorbs arbitrary aperture $A \ge 1$ into aperture $2$. -/
lemma parabGridCap_refine_subset_two {m N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {A : ℝ} (hA : 1 ≤ A) (hAN₂ : A ≤ (N₂ : ℝ))
    (a : ParabGridIdx m N₁) (b : ParabGridIdx m N₂) :
    parabGridCap m (N₁ * N₂) A (parabRefineIdx a b) ⊆ parabGridCap m N₁ 2 a := by
  intro ξ hξ
  rw [mem_parabGridCap_iff] at hξ ⊢
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN₂
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hcent := congrFun (congrArg WithLp.ofLp (parabGridCenter_refine hN₁ hN₂ a b)) i
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcent
    have htri : |ξ i.castSucc - parabGridCenter m N₁ a i| ≤
        |ξ i.castSucc - parabGridCenter m (N₁ * N₂) (parabRefineIdx a b) i| +
          (N₁ : ℝ)⁻¹ * |parabGridCenter m N₂ b i| := by
      calc |ξ i.castSucc - parabGridCenter m N₁ a i|
          = |(ξ i.castSucc - parabGridCenter m (N₁ * N₂) (parabRefineIdx a b) i) +
              (N₁ : ℝ)⁻¹ * parabGridCenter m N₂ b i| := by rw [hcent]; ring_nf
        _ ≤ _ := by
            simpa [abs_mul, abs_inv, abs_of_pos hN₁_pos] using
              abs_add_le (ξ i.castSucc - parabGridCenter m (N₁ * N₂) (parabRefineIdx a b) i)
                ((N₁ : ℝ)⁻¹ * parabGridCenter m N₂ b i)
    have h1 := hξ.1 i
    rw [Nat.cast_mul] at h1
    have hcb := abs_parabGridCenter_le_one hN₂ b i
    have hAdiv : A / ((N₁ : ℝ) * (N₂ : ℝ)) ≤ 1 / (N₁ : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN₁_pos]; nlinarith
    have hsum : A / ((N₁ : ℝ) * (N₂ : ℝ)) + (N₁ : ℝ)⁻¹ * 1 ≤ 2 / (N₁ : ℝ) := by
      rw [mul_one, ← one_div]; linarith [show 1 / (N₁ : ℝ) + 1 / (N₁ : ℝ) = 2 / (N₁ : ℝ) by ring]
    exact htri.trans
      ((add_le_add h1 (mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr hN₁_pos.le))).trans hsum)
  · refine hξ.2.trans ?_
    rw [Nat.cast_mul, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hN₂_sq : A ≤ (N₂ : ℝ) ^ 2 := hAN₂.trans (by nlinarith)
    nlinarith [pow_pos hN₁_pos 2]

/-- Every `parabGridCap m N A idx` is contained in the image of a fixed Euclidean ball
`closedBall 0 ((m + 2) * A ^ 2)` under the parabolic rescaling map at `idx`. -/
lemma parabGridCap_subset_rescale_closedBall {m N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 1 ≤ A)
    (idx : ParabGridIdx m N) :
    let hρ : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hN)
    parabGridCap m N A idx ⊆
      (fun η ↦ parabRescaleCLE (parabGridCenter m N idx) hρ η +
        parabLift (parabGridCenter m N idx)) '' Metric.closedBall 0 (((m : ℝ) + 2) * A ^ 2) := by
  intro hρ ξ hξ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let c := parabGridCenter m N idx
  let η : EuclideanSpace ℝ (Fin (m + 1)) := (parabRescaleCLE c hρ).symm (ξ - parabLift c)
  refine ⟨η, ?_, ?_⟩
  · have hξ_eq : ξ = parabRescaleCLE c hρ η + parabLift c := by simp [η]
    have hdiff := parabRescaleCLE_parab_diff c hρ η
    rw [← hξ_eq] at hdiff
    rw [mem_parabGridCap_iff] at hξ
    have hη_i : ∀ i : Fin m, |η i.castSucc| ≤ A := fun i ↦ by
      have hi := congrFun (congrArg WithLp.ofLp hdiff.1) i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hypersurfaceHorizProj_apply] at hi
      have h1 := hξ.1 i
      have hsub : ξ i.castSucc - c i = (N : ℝ)⁻¹ * η i.castSucc := by linarith
      rw [hsub, abs_mul, abs_inv, abs_of_pos hN_pos, ← div_eq_inv_mul] at h1
      exact (div_le_div_iff_of_pos_right hN_pos).mp h1
    have hη_last : |η (Fin.last m)| ≤ ((m : ℝ) + 1) * A ^ 2 := by
      have hv := hξ.2
      rw [hdiff.2, abs_mul, abs_of_pos (pow_pos hρ 2)] at hv
      have hparab :
          |η (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj η)| ≤ A := by
        rw [inv_pow, ← div_eq_inv_mul] at hv
        exact (div_le_div_iff_of_pos_right (pow_pos hN_pos 2)).mp hv
      have hphi : |hypersurfaceStdParaboloid m (hypersurfaceHorizProj η)| ≤ (m : ℝ) * A ^ 2 := by
        rw [hypersurfaceStdParaboloid_eq_sum, abs_of_nonneg (by positivity)]
        have hsum : ∑ i : Fin m, (η i.castSucc) ^ 2 ≤ (m : ℝ) * A ^ 2 := by
          calc ∑ i : Fin m, (η i.castSucc) ^ 2
              ≤ ∑ _i : Fin m, A ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hη_i i) 2
            _ = (m : ℝ) * A ^ 2 := by simp
        simp only [hypersurfaceHorizProj_apply]
        linarith [show (0 : ℝ) ≤ (m : ℝ) * A ^ 2 by positivity]
      have htri := abs_add_le
        (η (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj η))
        (hypersurfaceStdParaboloid m (hypersurfaceHorizProj η))
      rw [sub_add_cancel] at htri
      have hA_sq : A ≤ A ^ 2 := by nlinarith
      linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖η‖ ^ 2 ≤ (((m : ℝ) + 2) * A ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsum : ∑ i : Fin m, (η i.castSucc) ^ 2 ≤ (m : ℝ) * A ^ 2 := by
        calc ∑ i : Fin m, (η i.castSucc) ^ 2
            ≤ ∑ _i : Fin m, A ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hη_i i) 2
          _ = (m : ℝ) * A ^ 2 := by simp
      have hlast_sq : (η (Fin.last m)) ^ 2 ≤ (((m : ℝ) + 1) * A ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hη_last 2
      have hA4 : A ^ 2 ≤ A ^ 4 := by
        calc A ^ 2 = A ^ 2 * 1 := by ring
          _ ≤ A ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg A)
          _ = A ^ 4 := by ring
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity, show (0 : ℝ) ≤ A ^ 2 by positivity]
    nlinarith [norm_nonneg η, show (0 : ℝ) ≤ ((m : ℝ) + 2) * A ^ 2 by positivity]
  · dsimp only [η, c]; simp

/-- Global Euclidean ball containment for all `parabGridCap m N A idx`. -/
lemma parabGridCap_subset_closedBall {m N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 1 ≤ A)
    (idx : ParabGridIdx m N) :
    parabGridCap m N A idx ⊆ Metric.closedBall 0 (((m : ℝ) + 2) * (1 + A) ^ 2) := by
  intro ξ hξ
  rw [mem_parabGridCap_iff] at hξ
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hxi : ∀ i : Fin m, |ξ i.castSucc| ≤ 1 + A := fun i ↦ by
    have h1 := hξ.1 i
    have h2 := abs_parabGridCenter_le_one hN idx i
    have hAdiv : A / (N : ℝ) ≤ A := div_le_self (by linarith) hN_ge1
    have htri := abs_add_le (ξ i.castSucc - parabGridCenter m N idx i) (parabGridCenter m N idx i)
    rw [sub_add_cancel] at htri; linarith
  have hlast : |ξ (Fin.last m)| ≤ ((m : ℝ) + 1) * (1 + A) ^ 2 := by
    have h1 := hξ.2
    have hAdiv : A / (N : ℝ) ^ 2 ≤ A := div_le_self (by linarith) (by nlinarith)
    have hphi :
        |hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ)| ≤ (m : ℝ) * (1 + A) ^ 2 := by
      rw [hypersurfaceStdParaboloid_eq_sum, abs_of_nonneg (by positivity)]
      have hsum : ∑ i : Fin m, (ξ i.castSucc) ^ 2 ≤ (m : ℝ) * (1 + A) ^ 2 := by
        calc ∑ i : Fin m, (ξ i.castSucc) ^ 2
            ≤ ∑ _i : Fin m, (1 + A) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hxi i) 2
          _ = (m : ℝ) * (1 + A) ^ 2 := by simp
      simp only [hypersurfaceHorizProj_apply]
      linarith [show (0 : ℝ) ≤ (m : ℝ) * (1 + A) ^ 2 by positivity]
    have htri := abs_add_le (ξ (Fin.last m) - hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ))
      (hypersurfaceStdParaboloid m (hypersurfaceHorizProj ξ))
    rw [sub_add_cancel] at htri
    have hA_sq : A ≤ (1 + A) ^ 2 := by nlinarith
    linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖ξ‖ ^ 2 ≤ (((m : ℝ) + 2) * (1 + A) ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsum : ∑ i : Fin m, (ξ i.castSucc) ^ 2 ≤ (m : ℝ) * (1 + A) ^ 2 := by
      calc ∑ i : Fin m, (ξ i.castSucc) ^ 2
          ≤ ∑ _i : Fin m, (1 + A) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hxi i) 2
        _ = (m : ℝ) * (1 + A) ^ 2 := by simp
    have hlast_sq : (ξ (Fin.last m)) ^ 2 ≤ (((m : ℝ) + 1) * (1 + A) ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlast 2
    have h1A : (1 + A) ^ 2 ≤ (1 + A) ^ 4 := by
      calc (1 + A) ^ 2 = (1 + A) ^ 2 * 1 := by ring
        _ ≤ (1 + A) ^ 2 * (1 + A) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        _ = (1 + A) ^ 4 := by ring
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity, show (0 : ℝ) ≤ (1 + A) ^ 2 by positivity]
  nlinarith [norm_nonneg ξ, show (0 : ℝ) ≤ ((m : ℝ) + 2) * (1 + A) ^ 2 by positivity]

/-- Bounded-overlap property for `parabGridCap m N A`: every frequency $\xi \in \mathbb{R}^{m + 1}$
is within distance $1 / N$ of at most $(2 \lceil A + 1 \rceil + 1)^m$ grid caps. -/
theorem parabGridCap_bounded_overlap {m N : ℕ} (hN : 1 ≤ N) {A : ℝ} (hA : 1 ≤ A)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ T : Finset (ParabGridIdx m N),
      T.card ≤ (2 * ⌈A + 1⌉₊ + 1) ^ m ∧
      ∀ idx : ParabGridIdx m N, idx ∉ T →
        ∀ η ∈ parabGridCap m N A idx, 1 / (N : ℝ) ≤ dist ξ η := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let R : ℕ := ⌈A + 1⌉₊
  let k₀ : Fin m → ℤ := fun i ↦ ⌊((N : ℝ) * (ξ i.castSucc + 1) - 1) / 2⌋
  let T : Finset (ParabGridIdx m N) := Finset.univ.filter fun idx ↦
    ∀ i : Fin m, |ξ i.castSucc - parabGridCenter m N idx i| < (A + 1) / (N : ℝ)
  refine ⟨T, ?_, ?_⟩
  · let box : Finset (Fin m → ℤ) :=
      Fintype.piFinset fun i : Fin m ↦ Finset.Icc (k₀ i - (R : ℤ)) (k₀ i + (R : ℤ))
    have hcard_box : box.card = (2 * R + 1) ^ m := by
      rw [Fintype.card_piFinset]
      have h1 : ∀ i : Fin m, (Finset.Icc (k₀ i - (R : ℤ)) (k₀ i + (R : ℤ))).card = 2 * R + 1 := by
        intro i; rw [Int.card_Icc]; omega
      simp [h1]
    let φ : ParabGridIdx m N → (Fin m → ℤ) := fun idx i ↦ (idx i : ℤ)
    have hinj : Function.Injective φ := fun a b hab ↦ funext fun i ↦
      Fin.ext (Int.ofNat.inj (congrFun hab i))
    have hsub : T.image φ ⊆ box := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨idx, hidx, rfl⟩
      rw [Finset.mem_filter] at hidx; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
      have hi := hidx.2 i; rw [parabGridCenter_apply] at hi
      have hmul : |(N : ℝ) * (ξ i.castSucc + 1) - (2 * (idx i : ℝ) + 1)| < A + 1 := by
        have heq : ξ i.castSucc - (-1 + (2 * (idx i : ℝ) + 1) / (N : ℝ)) =
            ((N : ℝ) * (ξ i.castSucc + 1) - (2 * (idx i : ℝ) + 1)) / (N : ℝ) := by
          field_simp [hN_pos.ne']; ring
        rw [heq, abs_div, abs_of_pos hN_pos] at hi
        exact (div_lt_div_iff_of_pos_right hN_pos).mp hi
      have hhalf : |((N : ℝ) * (ξ i.castSucc + 1) - 1) / 2 - (idx i : ℝ)| < (A + 1) / 2 := by
        rw [show ((N : ℝ) * (ξ i.castSucc + 1) - 1) / 2 - (idx i : ℝ) =
            ((N : ℝ) * (ξ i.castSucc + 1) - (2 * (idx i : ℝ) + 1)) / 2 by ring,
          abs_div, show |(2 : ℝ)| = 2 by norm_num]
        exact div_lt_div_of_pos_right hmul two_pos
      have hfl_lo : (k₀ i : ℝ) ≤ ((N : ℝ) * (ξ i.castSucc + 1) - 1) / 2 := Int.floor_le _
      have hfl_hi : ((N : ℝ) * (ξ i.castSucc + 1) - 1) / 2 < (k₀ i : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hR : A + 1 ≤ (R : ℝ) := Nat.le_ceil _
      have hlo : (k₀ i : ℝ) - (R : ℝ) < (idx i : ℝ) := by linarith [(abs_lt.mp hhalf).2]
      have hhi : (idx i : ℝ) < (k₀ i : ℝ) + (R : ℝ) + 1 := by linarith [(abs_lt.mp hhalf).1]
      have hloZ : k₀ i - (R : ℤ) < (idx i : ℤ) := by exact_mod_cast hlo
      have hhiZ : (idx i : ℤ) < k₀ i + (R : ℤ) + 1 := by exact_mod_cast hhi
      dsimp only [φ]; exact ⟨by omega, by omega⟩
    calc T.card = (T.image φ).card := (Finset.card_image_of_injective T hinj).symm
      _ ≤ box.card := Finset.card_le_card hsub
      _ = (2 * R + 1) ^ m := hcard_box
  · intro idx hidx η hη
    rw [Finset.mem_filter] at hidx; push Not at hidx
    obtain ⟨i, hi⟩ := hidx (Finset.mem_univ idx)
    have hηi := (mem_parabGridCap_iff.mp hη).1 i
    have hdiff : 1 / (N : ℝ) ≤ |ξ i.castSucc - η i.castSucc| := by
      have htri := abs_add_le (ξ i.castSucc - η i.castSucc)
        (η i.castSucc - parabGridCenter m N idx i)
      rw [sub_add_sub_cancel] at htri
      have hadd : (A + 1) / (N : ℝ) = A / (N : ℝ) + 1 / (N : ℝ) := add_div A 1 (N : ℝ)
      linarith
    have hcoord : |ξ i.castSucc - η i.castSucc| ≤ dist ξ η := by
      rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ - η) i.castSucc
    exact hdiff.trans hcoord

end ParabGrid

/-! ### Section 3: Standard Paraboloid Decoupling and Rescaling Invariance -/

section StdParabDecoupling

/-- Fourier support predicate for a grid-indexed family of Schwartz functions on `parabGridCap`. -/
def IsParabGridSupported {m N : ℕ} (A : ℝ)
    (f : ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : Prop :=
  ∀ idx : ParabGridIdx m N,
    Function.support ((𝓕 (f idx) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
      EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m N A idx

/-- The zero family is Fourier-supported on every grid cap at any aperture `A`. -/
lemma isParabGridSupported_zero {m N : ℕ} (A : ℝ) :
    IsParabGridSupported (m := m) (N := N) A 0 := by intro idx ξ hξ; simp at hξ

/-- Nonzero Schwartz wave-packet witness satisfying `IsParabGridSupported 1` on `ℝ^3`. -/
theorem exists_nonzero_isParabGridSupported_fin2 :
    ∃ f : ParabGridIdx 2 1 → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      f ≠ 0 ∧ IsParabGridSupported (m := 2) (N := 1) 1 f := by
  obtain ⟨⟨g, hg0⟩, hgsupp⟩ := exists_isHypersurfaceDecouplingSupported_fin2
  refine ⟨fun _ ↦ g 0, fun h0 ↦ hg0 (congrFun h0 fun _ ↦ 0), fun idx ξ hξ ↦ ?_⟩
  have hmem := hgsupp 0 (Finset.mem_singleton_self 0) (subset_tsupport _ hξ)
  have hcenter : parabGridCenter 2 1 idx = 0 := by ext i; simp [parabGridCenter]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  refine (mem_parabGridCap_iff (m := 2) (N := 1) (A := 1) (idx := idx) (ξ := ξ)).mpr
    ⟨fun i ↦ ?_, ?_⟩
  · have hi := hmem.1.2 i
    rw [one_mul, hsqrt, PiLp.zero_apply, sub_zero, hypersurfaceHorizProj_apply] at hi
    rw [hcenter, PiLp.zero_apply, sub_zero, Nat.cast_one, div_one]; linarith
  · have hl := hmem.2; rw [one_mul] at hl
    rw [Nat.cast_one, one_pow, div_one, hypersurfaceStdParaboloid_apply]; linarith

/-- Negative witness refuting `IsParabGridSupported 1` for an off-shell frequency bump on `ℝ^3`. -/
theorem exists_not_isParabGridSupported_fin2 :
    ∃ f : ParabGridIdx 2 1 → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      ¬ IsParabGridSupported (m := 2) (N := 1) 1 f := by
  let ζ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) 10
  let χ := bourgainDemeterRadialBump 3 (by positivity : (0 : ℝ) < 1 / 8)
  let Φ : EuclideanSpace ℝ (Fin 3) → ℂ := fun w ↦ (χ w : ℂ)
  have hΦs : HasCompactSupport Φ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hΦc : ContDiff ℝ (⊤ : ℕ∞) Φ := Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := (⊤ : ℕ∞)))
  let W := bourgainDemeterWavePacket hΦs hΦc zero_lt_one ζ
  refine ⟨fun _ ↦ W, fun h ↦ ?_⟩
  have hWζ : (𝓕 W : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ζ = 1 := by
    rw [bourgainDemeterWavePacket_fourier_apply hΦs hΦc zero_lt_one ζ ζ]
    simp [Φ, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
  have hsuppζ : ζ ∈ Function.support ((𝓕 W : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
      EuclideanSpace ℝ (Fin 3) → ℂ) := Function.mem_support.mpr (by rw [hWζ]; exact one_ne_zero)
  have hcap := (mem_parabGridCap_iff.mp (h (fun _ ↦ 0) hsuppζ)).2
  have hproj : hypersurfaceHorizProj ζ = 0 := by
    ext i; fin_cases i <;> simp [hypersurfaceHorizProj_apply, ζ]
  have hlast : ζ (Fin.last 2) = 10 := by simp [ζ]
  rw [hproj, hlast, hypersurfaceStdParaboloid_apply] at hcap; norm_num at hcap

/-- Global $\ell^2(L^p)$ decoupling predicate for the standard paraboloid at grid scale $N$
and aperture $A$. -/
def StdParabDecoupling (m : ℕ) (p A : ℝ) (N : ℕ) (D : ℝ) : Prop :=
  ∀ f : ParabGridIdx m N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
    IsParabGridSupported A f →
    eLpNorm (∑ idx : ParabGridIdx m N, (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal D *
        (∑ idx : ParabGridIdx m N,
          eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

/-- Negative witness refuting `StdParabDecoupling 2 p 1 1 D` whenever `0 < p` and `D < 1`. -/
theorem not_stdParabDecoupling_of_lt_one {p D : ℝ} (hp : 0 < p) (hD : D < 1) :
    ¬ StdParabDecoupling 2 p 1 1 D := by
  obtain ⟨f, hfne, hfsupp⟩ := exists_nonzero_isParabGridSupported_fin2
  intro hdec
  let idx₀ : ParabGridIdx 2 1 := fun _ ↦ 0
  have huniq : ∀ idx : ParabGridIdx 2 1, idx = idx₀ := fun idx ↦ funext fun i ↦ Fin.eq_zero (idx i)
  have hf0 : f idx₀ ≠ 0 := fun h0 ↦ hfne <| funext fun idx ↦ by rw [huniq idx]; exact h0
  refine not_hypersurfaceDecouplingBound_single_tile_of_lt_one idx₀ f hf0 hp two_pos hD ?_
  have huniv : (Finset.univ : Finset (ParabGridIdx 2 1)) = {idx₀} :=
    Finset.ext fun idx ↦ by simp [huniq idx, idx₀]
  simpa [hypersurfaceDecouplingBound_iff, huniv] using hdec f hfsupp

/-- Exact parabolic rescaling of `StdParabDecoupling` onto any coarse grid cap `a`. -/
theorem parabRescale_decoupling {m N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {p A D : ℝ} (hp : 0 < p) (hdec : StdParabDecoupling m p A N₂ D)
    (a : ParabGridIdx m N₁)
    (f : ParabGridIdx m N₂ → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hsupp : ∀ b : ParabGridIdx m N₂,
      Function.support ((𝓕 (f b) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m (N₁ * N₂) A (parabRefineIdx a b)) :
    eLpNorm (∑ b : ParabGridIdx m N₂, (f b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal D *
        (∑ b : ParabGridIdx m N₂,
          eLpNorm (f b : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hρ : (0 : ℝ) < (N₁ : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hN₁)
  let B := parabRescaleCLE (parabGridCenter m N₁ a) hρ
  let ξ₀ := parabLift (parabGridCenter m N₁ a)
  rw [← decoupling_iff_freqAffineSchwartz B ξ₀ Finset.univ f hp two_pos]
  refine hdec (fun b ↦ freqAffineSchwartz B ξ₀ (f b)) fun b η hη ↦ ?_
  rw [mem_support_fourier_freqAffineSchwartz_iff] at hη
  exact (parabGridCap_rescale_iff hN₁ hN₂ A a b η).mp (hsupp b hη)

/-- Trivial Cauchy–Schwarz bound for an $L^p$ sum of finitely many functions. -/
lemma eLpNorm_finset_sum_le_cs {n : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n) → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (∑ i ∈ S, f i) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((S.card : ℝ) ^ (1 / 2 : ℝ)) *
        (∑ i ∈ S, eLpNorm (f i) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have htri : eLpNorm (∑ i ∈ S, f i) (ENNReal.ofReal p) volume ≤
      ∑ i ∈ S, eLpNorm (f i) (ENNReal.ofReal p) volume :=
    eLpNorm_sum_le hp_enn
  refine htri.trans ?_
  have hcs : (∑ i ∈ S, eLpNorm (f i) (ENNReal.ofReal p) volume) ^ (2 : ℝ) ≤
      (S.card : ℝ≥0∞) * ∑ i ∈ S, eLpNorm (f i) (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
    by_cases htop : ∃ i ∈ S, eLpNorm (f i) (ENNReal.ofReal p) volume = ⊤
    · obtain ⟨i₀, hi₀, htop₀⟩ := htop
      have hcard_pos : (0 : ℝ≥0∞) < (S.card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_pos.mpr ⟨i₀, hi₀⟩
      have hsum_top : ∑ i ∈ S, eLpNorm (f i) (ENNReal.ofReal p) volume ^ (2 : ℝ) = ⊤ :=
        top_unique <| le_trans (by simp [htop₀])
          (Finset.single_le_sum (fun _ _ ↦ zero_le) hi₀)
      rw [hsum_top, ENNReal.mul_top hcard_pos.ne']; exact le_top
    · push Not at htop
      have hreal : (∑ i ∈ S, (eLpNorm (f i) (ENNReal.ofReal p) volume).toReal) ^ 2 ≤
          (S.card : ℝ) * ∑ i ∈ S, (eLpNorm (f i) (ENNReal.ofReal p) volume).toReal ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
          (fun i ↦ (eLpNorm (f i) (ENNReal.ofReal p) volume).toReal)
        simpa using h
      have hLHS : (∑ i ∈ S, eLpNorm (f i) (ENNReal.ofReal p) volume) ^ (2 : ℝ) =
          ENNReal.ofReal ((∑ i ∈ S, (eLpNorm (f i) (ENNReal.ofReal p) volume).toReal) ^ 2) := by
        rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (by norm_num),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦ (ENNReal.ofReal_toReal (htop i hi)).symm
      have hRHS : (S.card : ℝ≥0∞) * ∑ i ∈ S, eLpNorm (f i) (ENNReal.ofReal p) volume ^ (2 : ℝ) =
          ENNReal.ofReal ((S.card : ℝ) *
            ∑ i ∈ S, (eLpNorm (f i) (ENNReal.ofReal p) volume).toReal ^ 2) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_toReal (htop i hi)]
      rw [hLHS, hRHS]; exact ENNReal.ofReal_le_ofReal hreal
  have hhalf := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num)] at hhalf
  exact hhalf

/-- Trivial Cauchy–Schwarz bound `StdParabDecoupling m p A N (N ^ (m / 2))`. -/
theorem stdParabDecoupling_trivial {m N : ℕ} {p : ℝ} (hp : 1 ≤ p) (A : ℝ) :
    StdParabDecoupling m p A N ((N : ℝ) ^ ((m : ℝ) / 2)) := by
  intro f _
  have h := eLpNorm_finset_sum_le_cs Finset.univ
    (fun idx : ParabGridIdx m N ↦ (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp
  refine h.trans_eq ?_
  congr 2
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    ← Real.rpow_natCast (N : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg N), mul_one_div]

/-- Coarsening by a factor `N₂ ≥ A` boosts `StdParabDecoupling m p 2 N₁ D` to aperture $A$ at
scale `N₁ * N₂` with constant `N₂ ^ (m / 2) * D`. -/
theorem stdParabDecoupling_aperture_boost {m N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {p A D : ℝ} (hp : 1 ≤ p) (hA : 1 ≤ A) (hAN₂ : A ≤ (N₂ : ℝ))
    (hdec : StdParabDecoupling m p 2 N₁ D) :
    StdParabDecoupling m p A (N₁ * N₂) ((N₂ : ℝ) ^ ((m : ℝ) / 2) * D) := by
  intro f hsupp
  let e := parabRefineEquiv m N₁ N₂ hN₂
  let g : ParabGridIdx m N₁ → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun a ↦ ∑ b : ParabGridIdx m N₂, f (parabRefineIdx a b)
  have hsum_eq : (∑ idx : ParabGridIdx m (N₁ * N₂), (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
      ∑ a : ParabGridIdx m N₁, (g a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
    ext x
    simp only [Finset.sum_apply, g, sum_apply]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp [e, parabRefineEquiv]
  have hg_supp : IsParabGridSupported 2 g := by
    intro a ξ hξ
    rw [Function.mem_support, FourierTransform.fourier_sum, sum_apply] at hξ
    have hex : ∃ b : ParabGridIdx m N₂,
        (𝓕 (f (parabRefineIdx a b)) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) ξ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hξ (Finset.sum_eq_zero fun b _ ↦ hall b)
    obtain ⟨b, hb⟩ := hex
    exact parabGridCap_refine_subset_two hN₁ hN₂ hA hAN₂ a b (hsupp (parabRefineIdx a b) hb)
  rw [hsum_eq]
  refine (hdec g hg_supp).trans ?_
  have hga : ∀ a : ParabGridIdx m N₁,
      eLpNorm (g a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal ((N₂ : ℝ) ^ m) *
          ∑ b : ParabGridIdx m N₂,
            eLpNorm (f (parabRefineIdx a b) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun a ↦ by
    have hcoe : (g a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
        ∑ b : ParabGridIdx m N₂, (f (parabRefineIdx a b) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      ext x; simp [g, Finset.sum_apply]
    rw [hcoe]
    have hcs := eLpNorm_finset_sum_le_cs Finset.univ
      (fun b : ParabGridIdx m N₂ ↦ (f (parabRefineIdx a b) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp
    have hsq := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at hsq
    exact hsq
  calc ENNReal.ofReal D * (∑ a : ParabGridIdx m N₁,
          eLpNorm (g a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^
            (1 / 2 : ℝ)
      ≤ ENNReal.ofReal D * (∑ a : ParabGridIdx m N₁,
          ENNReal.ofReal ((N₂ : ℝ) ^ m) * ∑ b : ParabGridIdx m N₂,
            eLpNorm (f (parabRefineIdx a b) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun a _ ↦ hga a) (by norm_num)) _
    _ = ENNReal.ofReal ((N₂ : ℝ) ^ ((m : ℝ) / 2) * D) *
          (∑ idx : ParabGridIdx m (N₁ * N₂),
            eLpNorm (f idx : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← mul_assoc, mul_comm (ENNReal.ofReal D),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.rpow_natCast (N₂ : ℝ) m, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← e.sum_comp, Fintype.sum_prod_type]
        simp [e, parabRefineEquiv]

end StdParabDecoupling

/-! ### Section 4: Sharp Tube-Constant Majorant and Weighted Cube Splitting -/

section TubeMajorant

/-- Finite tube index box `Fin m → Icc (-N) (2 * N)` covering all $c$-normal tubes meeting
`x₀ + [0, N^2)^{m + 1}` when `|c_i| ≤ 1`. -/
def tubeIndexGrid (m N : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(N : ℤ)) (2 * (N : ℤ))

/-- Base point in `x₀ + [0, N^2)^{m + 1}` for tube index `k` at scale `N`. -/
def tubeBasePoint {m : ℕ} (x₀ : EuclideanSpace ℝ (Fin (m + 1))) (N : ℕ) (k : Fin m → ℤ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  x₀ + WithLp.toLp 2 (Fin.lastCases 0 fun i : Fin m ↦ (k i : ℝ) * (N : ℝ))

/-- Rescaled unit-scale tube base point `(k, 0)` for `paraboloidNormalTube c · 1`. -/
def tubeUnitPoint {m : ℕ} (k : Fin m → ℤ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.lastCases 0 fun i : Fin m ↦ (k i : ℝ))

/-- Horizontal coordinates of `tubeBasePoint x₀ N k` shift `x₀` by `k_i * N`. -/
@[simp] lemma tubeBasePoint_castSucc {m : ℕ} (x₀ : EuclideanSpace ℝ (Fin (m + 1))) (N : ℕ)
    (k : Fin m → ℤ) (i : Fin m) :
    tubeBasePoint x₀ N k i.castSucc = x₀ i.castSucc + (k i : ℝ) * (N : ℝ) := by simp [tubeBasePoint]

/-- Vertical coordinate of `tubeBasePoint x₀ N k` agrees with `x₀ (Fin.last m)`. -/
@[simp] lemma tubeBasePoint_last {m : ℕ} (x₀ : EuclideanSpace ℝ (Fin (m + 1))) (N : ℕ)
    (k : Fin m → ℤ) : tubeBasePoint x₀ N k (Fin.last m) = x₀ (Fin.last m) := by simp [tubeBasePoint]

/-- Horizontal coordinates of `tubeUnitPoint k` equal `(k i : ℝ)`. -/
@[simp] lemma tubeUnitPoint_castSucc {m : ℕ} (k : Fin m → ℤ) (i : Fin m) :
    tubeUnitPoint k i.castSucc = (k i : ℝ) := by simp [tubeUnitPoint]

/-- Vertical coordinate of `tubeUnitPoint k` is `0`. -/
@[simp] lemma tubeUnitPoint_last {m : ℕ} (k : Fin m → ℤ) :
    tubeUnitPoint k (Fin.last m) = 0 := by simp [tubeUnitPoint]

/-- **Sharp Tube-Constant Majorant**: for `g` supported in `parabGridCap m N A idx`, the average of
`‖g‖^q` on any `N`-subcube `Q_b ⊆ x₀ + [0, N^2)^{m + 1}` is dominated at every point `x ∈ Q_b` by
a weighted sum of unit-radius `paraboloidNormalTube` indicators (in rescaled coordinates
`N⁻¹ • (x - x₀) ∈ [0, N)^{m + 1}`), whose total weight sum is controlled by
`N^{-(m + 2)} * ‖g‖_{L^q(prodWeightMeasure E_out x₀ (N^2))}^q`. -/
theorem tube_majorant_lq_le {m : ℕ} (E_out q A : ℝ) (hE : 0 ≤ E_out) (hq : 1 < q) (hA : 1 ≤ A) :
    ∃ C_pt C_wt : ℝ, 0 < C_pt ∧ 0 < C_wt ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ (x₀ : EuclideanSpace ℝ (Fin (m + 1)))
        (idx : ParabGridIdx m N) (g : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        Function.support ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m N A idx →
        ∃ W : (Fin m → ℤ) → ℝ≥0∞,
          (∀ b : Fin (m + 1) → Fin N, ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
            (∀ i : Fin (m + 1), x₀ i + (b i : ℝ) * (N : ℝ) ≤ x i ∧
              x i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)) →
            ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
              (∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
                  ∀ i, x₀ i + (b i : ℝ) * (N : ℝ) ≤ y i ∧
                    y i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)}, ‖g y‖ₑ ^ q) ≤
              ENNReal.ofReal C_pt *
                ∑ k ∈ tubeIndexGrid m N, W k *
                  (paraboloidNormalTube (parabGridCenter m N idx) (tubeUnitPoint k) 1).indicator
                    1 ((N : ℝ)⁻¹ • (x - x₀))) ∧
          ∑ k ∈ tubeIndexGrid m N, W k ≤
            ENNReal.ofReal (C_wt * ((N : ℝ) ^ (m + 2))⁻¹) *
              eLpNorm (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
                (prodWeightMeasure E_out x₀ ((N : ℝ) ^ 2)) ^ q := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let E_in : ℝ := ((m : ℝ) + 1) * E_out + 2
  have hE_in : 0 ≤ E_in := by positivity
  let R_A : ℝ := ((m : ℝ) + 2) * A ^ 2
  have hR_A : 0 < R_A := by positivity
  obtain ⟨C_B, hC_B_pos, hC_B⟩ := anisotropic_bernstein_lq_pointwise (m + 1) hE_in hq hR_A
  let C_pt : ℝ := C_B * (6 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ))
  let C_wt : ℝ := (3 : ℝ) ^ ((m : ℝ) * E_out) * (4 : ℝ) ^ m
  refine ⟨C_pt, C_wt, by positivity, by positivity, fun {N} hN x₀ idx g hsupp ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hρ : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  let c := parabGridCenter m N idx
  let A_op := parabRescaleCLE c hρ
  let W : (Fin m → ℤ) → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (((N : ℝ) ^ (m + 2))⁻¹) *
      ∫⁻ z, ENNReal.ofReal (prodWeight E_in 0 1 (A_op.adjointEquiv (tubeBasePoint x₀ N k - z))) *
        ‖g z‖ₑ ^ q
  refine ⟨W, ?_, ?_⟩
  · intro b x hx
    let Q_b : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      {y | ∀ i, x₀ i + (b i : ℝ) * (N : ℝ) ≤ y i ∧ y i < x₀ i + ((b i : ℝ) + 1) * (N : ℝ)}
    have hvol_Qb : volume Q_b = ENNReal.ofReal ((N : ℝ) ^ (m + 1)) := by
      have hmp := PiLp.volume_preserving_toLp (Fin (m + 1))
      have hQ_meas : MeasurableSet Q_b := by
        rw [show Q_b = ⋂ i : Fin (m + 1), (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y i) ⁻¹'
            Set.Ico (x₀ i + (b i : ℝ) * (N : ℝ)) (x₀ i + ((b i : ℝ) + 1) * (N : ℝ)) by
          ext y; simp [Q_b]]
        exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage
          (PiLp.continuous_apply 2 _ i).measurable
      have hpre : (@WithLp.toLp 2 (Fin (m + 1) → ℝ)) ⁻¹' Q_b =
          Set.univ.pi fun i : Fin (m + 1) ↦
            Set.Ico (x₀ i + (b i : ℝ) * (N : ℝ)) (x₀ i + ((b i : ℝ) + 1) * (N : ℝ)) := by
        ext y; simp [Q_b]
      rw [← hmp.measure_preimage hQ_meas.nullMeasurableSet, hpre, volume_pi_pi]
      simp [show ∀ i : Fin (m + 1),
        x₀ i + ((b i : ℝ) + 1) * (N : ℝ) - (x₀ i + (b i : ℝ) * (N : ℝ)) = (N : ℝ) from
          fun _ ↦ by ring, ENNReal.ofReal_pow hN_pos.le]
    let x' : EuclideanSpace ℝ (Fin (m + 1)) := (N : ℝ)⁻¹ • (x - x₀)
    have hx'_range : ∀ i : Fin (m + 1), 0 ≤ x' i ∧ x' i < (N : ℝ) := fun i ↦ by
      have h1 := hx i
      have hb_lt : ((b i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (b i).isLt
      have hb_nn : (0 : ℝ) ≤ (b i : ℝ) := Nat.cast_nonneg _
      simp only [x', WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        ← div_eq_inv_mul]
      exact ⟨div_nonneg (by nlinarith) hN_pos.le, (div_lt_iff₀ hN_pos).mpr (by nlinarith)⟩
    let k₀ : Fin m → ℤ := fun i ↦ ⌊x' i.castSucc + c i * x' (Fin.last m)⌋
    have hk₀_mem : k₀ ∈ tubeIndexGrid m N := by
      rw [tubeIndexGrid, Fintype.mem_piFinset]
      intro i; rw [Finset.mem_Icc]
      have hci := abs_le.mp (abs_parabGridCenter_le_one hN idx i)
      have hxi := hx'_range i.castSucc
      have hxm := hx'_range (Fin.last m)
      have hlo : -((N : ℝ)) ≤ x' i.castSucc + c i * x' (Fin.last m) := by nlinarith
      have hhi : x' i.castSucc + c i * x' (Fin.last m) < 2 * (N : ℝ) := by nlinarith
      have hhi' : x' i.castSucc + c i * x' (Fin.last m) < ((2 * (N : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      exact ⟨Int.le_floor.mpr (by exact_mod_cast hlo),
        Int.le_of_lt_add_one (by exact_mod_cast (Int.floor_le _).trans_lt hhi')⟩
    have hx'_tube : x' ∈ paraboloidNormalTube c (tubeUnitPoint k₀) 1 := by
      intro i
      simp only [tubeUnitPoint_castSucc, tubeUnitPoint_last, sub_zero]
      have hlo := Int.floor_le (x' i.castSucc + c i * x' (Fin.last m))
      have hhi := Int.lt_floor_add_one (x' i.castSucc + c i * x' (Fin.last m))
      rw [abs_le]; exact ⟨by dsimp [k₀]; linarith, by dsimp [k₀]; linarith⟩
    have hdetA : |LinearMap.det (A_op : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)))| = ((N : ℝ) ^ (m + 2))⁻¹ := by
      rw [det_parabRescaleCLE, inv_pow, abs_of_pos (inv_pos.mpr (pow_pos hN_pos _))]
    have hpt_y : ∀ y ∈ Q_b, ‖g y‖ₑ ^ q ≤ ENNReal.ofReal C_pt * W k₀ := by
      intro y hy
      have hbern := hC_B A_op (parabLift c) g
        (hsupp.trans (parabGridCap_subset_rescale_closedBall hN hA idx)) y
      rw [hdetA] at hbern
      have hclose : ∀ j : Fin (m + 1),
          |A_op.adjointEquiv (y - tubeBasePoint x₀ N k₀) j| ≤ 5 := fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [adjointEquiv_parabRescaleCLE_last]
          have h1 := hy (Fin.last m)
          have hb_lt : ((b (Fin.last m) : ℕ) : ℝ) + 1 ≤ (N : ℝ) :=
            by exact_mod_cast (b (Fin.last m)).isLt
          have hb_nn : (0 : ℝ) ≤ (b (Fin.last m) : ℝ) := Nat.cast_nonneg _
          simp only [WithLp.ofLp_sub, Pi.sub_apply, tubeBasePoint_last]
          rw [abs_mul, abs_of_pos (pow_pos hρ 2), inv_pow, ← div_eq_inv_mul]
          have habs : |y (Fin.last m) - x₀ (Fin.last m)| ≤ (N : ℝ) ^ 2 := by
            rw [abs_le]; exact ⟨by nlinarith, by nlinarith⟩
          exact ((div_le_one (pow_pos hN_pos 2)).mpr habs).trans (by norm_num)
        · rw [adjointEquiv_parabRescaleCLE_castSucc]
          simp only [WithLp.ofLp_sub, Pi.sub_apply, tubeBasePoint_castSucc, tubeBasePoint_last]
          have hdiff_i : |y i.castSucc - x i.castSucc| ≤ (N : ℝ) := by
            rw [abs_le]; exact ⟨by linarith [(hy i.castSucc).1, (hx i.castSucc).2],
              by linarith [(hy i.castSucc).2, (hx i.castSucc).1]⟩
          have hdiff_m : |y (Fin.last m) - x (Fin.last m)| ≤ (N : ℝ) := by
            rw [abs_le]; exact ⟨by linarith [(hy (Fin.last m)).1, (hx (Fin.last m)).2],
              by linarith [(hy (Fin.last m)).2, (hx (Fin.last m)).1]⟩
          have hci := abs_parabGridCenter_le_one hN idx i
          have hx_tube_i := hx'_tube i
          simp only [x', tubeUnitPoint_castSucc, tubeUnitPoint_last, sub_zero, WithLp.ofLp_smul,
            WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hx_tube_i
          have heq : (N : ℝ)⁻¹ * (y i.castSucc - (x₀ i.castSucc + (k₀ i : ℝ) * (N : ℝ)) +
              c i * (y (Fin.last m) - x₀ (Fin.last m))) =
            (N : ℝ)⁻¹ * (y i.castSucc - x i.castSucc) +
              c i * ((N : ℝ)⁻¹ * (y (Fin.last m) - x (Fin.last m))) +
              ((N : ℝ)⁻¹ * (x i.castSucc - x₀ i.castSucc) - (k₀ i : ℝ) +
                c i * ((N : ℝ)⁻¹ * (x (Fin.last m) - x₀ (Fin.last m)))) := by
            field_simp [hN_pos.ne']; ring
          rw [heq]
          have h1 : |(N : ℝ)⁻¹ * (y i.castSucc - x i.castSucc)| ≤ 1 := by
            rw [abs_mul, abs_inv, abs_of_pos hN_pos, ← div_eq_inv_mul]
            exact (div_le_one hN_pos).mpr hdiff_i
          have h2 : |c i * ((N : ℝ)⁻¹ * (y (Fin.last m) - x (Fin.last m)))| ≤ 1 := by
            rw [abs_mul, abs_mul, abs_inv, abs_of_pos hN_pos, ← div_eq_inv_mul]
            refine (mul_le_mul hci ((div_le_one hN_pos).mpr hdiff_m)
              (by positivity) zero_le_one).trans (by norm_num)
          have htri1 := abs_add_le
            ((N : ℝ)⁻¹ * (y i.castSucc - x i.castSucc) +
              c i * ((N : ℝ)⁻¹ * (y (Fin.last m) - x (Fin.last m))))
            ((N : ℝ)⁻¹ * (x i.castSucc - x₀ i.castSucc) - (k₀ i : ℝ) +
              c i * ((N : ℝ)⁻¹ * (x (Fin.last m) - x₀ (Fin.last m))))
          have htri2 := abs_add_le ((N : ℝ)⁻¹ * (y i.castSucc - x i.castSucc))
            (c i * ((N : ℝ)⁻¹ * (y (Fin.last m) - x (Fin.last m))))
          linarith
      have hpw_cmp : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
          prodWeight E_in 0 1 (A_op.adjointEquiv (y - z)) ≤
            (6 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ)) *
              prodWeight E_in 0 1 (A_op.adjointEquiv (tubeBasePoint x₀ N k₀ - z)) := by
        intro z
        have hpeet := prodWeight_peetre hE_in zero_lt_one (0 : EuclideanSpace ℝ (Fin (m + 1)))
          (A_op.adjointEquiv (y - z)) (A_op.adjointEquiv (tubeBasePoint x₀ N k₀ - z))
        have hsub : A_op.adjointEquiv (y - z) - A_op.adjointEquiv (tubeBasePoint x₀ N k₀ - z) =
            A_op.adjointEquiv (y - tubeBasePoint x₀ N k₀) := by
          rw [← map_sub]; congr 1; abel
        rw [hsub] at hpeet
        have hge : (6 : ℝ) ^ (-E_in * ((m + 1 : ℕ) : ℝ)) ≤
            prodWeight E_in 0 1 (A_op.adjointEquiv (y - tubeBasePoint x₀ N k₀)) := by
          rw [prodWeight_def]
          have hprod : ∏ _j : Fin (m + 1), (6 : ℝ) ^ (-E_in) ≤
              ∏ j : Fin (m + 1),
                (1 + |A_op.adjointEquiv (y - tubeBasePoint x₀ N k₀) j - 0| / 1) ^ (-E_in) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by norm_num) _) fun j _ ↦ ?_
            simp only [sub_zero, div_one]
            rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) (by linarith [hclose j]) hE_in)
          refine le_trans ?_ hprod
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_natCast ((6 : ℝ) ^ (-E_in)), ← Real.rpow_mul (by norm_num)]
        have hmul := mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left hge (prodWeight_nonneg zero_lt_one _ _)) hpeet)
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (E_in * ((m + 1 : ℕ) : ℝ)))
        have hcancel : (6 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ)) *
            (6 : ℝ) ^ (-E_in * ((m + 1 : ℕ) : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 6)]
          simp [neg_mul]
        calc prodWeight E_in 0 1 (A_op.adjointEquiv (y - z))
            = (6 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ)) *
                (prodWeight E_in 0 1 (A_op.adjointEquiv (y - z)) *
                  (6 : ℝ) ^ (-E_in * ((m + 1 : ℕ) : ℝ))) := by
              rw [mul_comm (prodWeight _ _ _ _), ← mul_assoc, hcancel, one_mul]
          _ ≤ (6 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ)) *
                prodWeight E_in 0 1 (A_op.adjointEquiv (tubeBasePoint x₀ N k₀ - z)) := hmul
      refine hbern.trans ?_
      have hint : ∫⁻ z, ENNReal.ofReal (prodWeight E_in 0 1 (A_op.adjointEquiv (y - z))) *
            ‖g z‖ₑ ^ q ≤
          ENNReal.ofReal ((6 : ℝ) ^ (E_in * ((m + 1 : ℕ) : ℝ))) *
            ∫⁻ z, ENNReal.ofReal
              (prodWeight E_in 0 1 (A_op.adjointEquiv (tubeBasePoint x₀ N k₀ - z))) *
                ‖g z‖ₑ ^ q := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun z ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hpw_cmp z)) _
      refine (mul_le_mul_right hint _).trans_eq ?_
      dsimp only [W, C_pt]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    have havg : ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) * (∫⁻ y in Q_b, ‖g y‖ₑ ^ q) ≤
        ENNReal.ofReal C_pt * W k₀ := by
      calc ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) * (∫⁻ y in Q_b, ‖g y‖ₑ ^ q)
          ≤ ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
              (∫⁻ _y in Q_b, ENNReal.ofReal C_pt * W k₀) :=
            mul_le_mul_right (setLIntegral_mono_ae (by fun_prop)
              (Filter.Eventually.of_forall hpt_y)) _
        _ = ENNReal.ofReal (((N : ℝ) ^ (m + 1))⁻¹) *
              (ENNReal.ofReal C_pt * W k₀ * volume Q_b) := by rw [setLIntegral_const]
        _ = ENNReal.ofReal C_pt * W k₀ := by
            rw [hvol_Qb, mul_comm (ENNReal.ofReal C_pt * W k₀), ← mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hN_pos.le _)),
              inv_mul_cancel₀ (pow_pos hN_pos _).ne', ENNReal.ofReal_one, one_mul]
    refine havg.trans (mul_le_mul_right ?_ _)
    have hterm : W k₀ = W k₀ * (paraboloidNormalTube c (tubeUnitPoint k₀) 1).indicator 1 x' := by
      simp [Set.indicator_of_mem hx'_tube]
    dsimp only [c, x'] at hterm
    rw [hterm]
    exact Finset.single_le_sum (f := fun k ↦ W k *
      (paraboloidNormalTube (parabGridCenter m N idx) (tubeUnitPoint k) 1).indicator 1
        ((N : ℝ)⁻¹ • (x - x₀))) (fun _ _ ↦ zero_le) hk₀_mem
  · have hmeas_k : ∀ k : Fin m → ℤ, Measurable fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ENNReal.ofReal (prodWeight E_in 0 1 (A_op.adjointEquiv (tubeBasePoint x₀ N k - z))) *
          ‖g z‖ₑ ^ q := fun k ↦
      ((measurable_prodWeight E_in 0 zero_lt_one).comp
        (A_op.adjointEquiv.continuous.measurable.comp
          (measurable_const.sub measurable_id))).ennreal_ofReal.mul
        (g.continuous.eNorm.measurable.pow_const q)
    calc ∑ k ∈ tubeIndexGrid m N, W k
        = ENNReal.ofReal (((N : ℝ) ^ (m + 2))⁻¹) *
            ∫⁻ z, (∑ k ∈ tubeIndexGrid m N, ENNReal.ofReal
              (prodWeight E_in 0 1 (A_op.adjointEquiv (tubeBasePoint x₀ N k - z)))) *
              ‖g z‖ₑ ^ q := by
          dsimp only [W]
          rw [← Finset.mul_sum, ← lintegral_finsetSum (tubeIndexGrid m N) fun k _ ↦ hmeas_k k]
          congr 1; exact lintegral_congr fun z ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ENNReal.ofReal (((N : ℝ) ^ (m + 2))⁻¹) *
            ∫⁻ z, (ENNReal.ofReal C_wt * ENNReal.ofReal (prodWeight E_out x₀ ((N : ℝ) ^ 2) z)) *
              ‖g z‖ₑ ^ q := by
          refine mul_le_mul_right (lintegral_mono fun z ↦ mul_le_mul_left ?_ _) _
          have hpw_k : ∀ k ∈ tubeIndexGrid m N,
              prodWeight E_in 0 1 (A_op.adjointEquiv (tubeBasePoint x₀ N k - z)) ≤
                (3 : ℝ) ^ ((m : ℝ) * E_out) * prodWeight E_out x₀ ((N : ℝ) ^ 2) z *
                  ∏ i : Fin m,
                    (1 + |(k i : ℝ) - (N : ℝ)⁻¹ * ((z i.castSucc - x₀ i.castSucc) +
                      c i * (z (Fin.last m) - x₀ (Fin.last m)))|) ^ (-2 : ℝ) := by
            intro k hk
            rw [tubeIndexGrid, Fintype.mem_piFinset] at hk
            have hv_last : |A_op.adjointEquiv (tubeBasePoint x₀ N k - z) (Fin.last m)| =
                |z (Fin.last m) - x₀ (Fin.last m)| / (N : ℝ) ^ 2 := by
              rw [adjointEquiv_parabRescaleCLE_last]
              simp only [WithLp.ofLp_sub, Pi.sub_apply, tubeBasePoint_last]
              rw [abs_mul, abs_of_pos (pow_pos hρ 2), inv_pow, ← div_eq_inv_mul, abs_sub_comm]
            have hv_i : ∀ i : Fin m,
                |A_op.adjointEquiv (tubeBasePoint x₀ N k - z) i.castSucc| =
                  |(k i : ℝ) - (N : ℝ)⁻¹ * ((z i.castSucc - x₀ i.castSucc) +
                    c i * (z (Fin.last m) - x₀ (Fin.last m)))| := fun i ↦ by
              rw [adjointEquiv_parabRescaleCLE_castSucc]
              simp only [WithLp.ofLp_sub, Pi.sub_apply, tubeBasePoint_castSucc, tubeBasePoint_last]
              rw [show (N : ℝ)⁻¹ * (x₀ i.castSucc + (k i : ℝ) * (N : ℝ) - z i.castSucc +
                    c i * (x₀ (Fin.last m) - z (Fin.last m))) =
                  (k i : ℝ) - (N : ℝ)⁻¹ * ((z i.castSucc - x₀ i.castSucc) +
                    c i * (z (Fin.last m) - x₀ (Fin.last m))) by field_simp [hN_pos.ne']; ring]
            set b_m : ℝ := 1 + |z (Fin.last m) - x₀ (Fin.last m)| / (N : ℝ) ^ 2
            have hb_m_ge1 : 1 ≤ b_m := le_add_of_nonneg_right (by positivity)
            have hcoord_ineq : ∀ i : Fin m,
                1 + |z i.castSucc - x₀ i.castSucc| / (N : ℝ) ^ 2 ≤
                  3 * (1 + |A_op.adjointEquiv (tubeBasePoint x₀ N k - z) i.castSucc|) * b_m := by
              intro i
              have hki := Finset.mem_Icc.mp (hk i)
              have hki_abs : |(k i : ℝ)| ≤ 2 * (N : ℝ) := by
                rw [abs_le]
                exact ⟨by exact_mod_cast (by omega : -(2 * (N : ℤ)) ≤ k i),
                  by exact_mod_cast hki.2⟩
              have hci := abs_parabGridCenter_le_one hN idx i
              have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              set d_i := (k i : ℝ) - (N : ℝ)⁻¹ * ((z i.castSucc - x₀ i.castSucc) +
                c i * (z (Fin.last m) - x₀ (Fin.last m)))
              have hid : (z i.castSucc - x₀ i.castSucc) / (N : ℝ) ^ 2 =
                  (k i : ℝ) / (N : ℝ) - d_i / (N : ℝ) -
                    c i * ((z (Fin.last m) - x₀ (Fin.last m)) / (N : ℝ) ^ 2) := by
                dsimp only [d_i]; field_simp [hN_pos.ne']; ring
              have h1 : |(k i : ℝ) / (N : ℝ)| ≤ 2 := by
                rw [abs_div, abs_of_pos hN_pos]
                exact (div_le_iff₀ hN_pos).mpr hki_abs
              have h2 : |d_i / (N : ℝ)| ≤ |d_i| := by
                rw [abs_div, abs_of_pos hN_pos]
                exact div_le_self (abs_nonneg _) hN_ge1
              have h3 : |c i * ((z (Fin.last m) - x₀ (Fin.last m)) / (N : ℝ) ^ 2)| ≤
                  |z (Fin.last m) - x₀ (Fin.last m)| / (N : ℝ) ^ 2 := by
                rw [abs_mul, abs_div, abs_of_pos (pow_pos hN_pos 2)]
                exact mul_le_of_le_one_left (by positivity) hci
              have htri1 := abs_sub ((k i : ℝ) / (N : ℝ) - d_i / (N : ℝ))
                (c i * ((z (Fin.last m) - x₀ (Fin.last m)) / (N : ℝ) ^ 2))
              have htri2 := abs_sub ((k i : ℝ) / (N : ℝ)) (d_i / (N : ℝ))
              have hz_le : |z i.castSucc - x₀ i.castSucc| / (N : ℝ) ^ 2 ≤
                  2 + |d_i| + |z (Fin.last m) - x₀ (Fin.last m)| / (N : ℝ) ^ 2 := by
                have hdiv : |z i.castSucc - x₀ i.castSucc| / (N : ℝ) ^ 2 =
                    |(z i.castSucc - x₀ i.castSucc) / (N : ℝ) ^ 2| := by
                  rw [abs_div, abs_of_pos (pow_pos hN_pos 2)]
                rw [hdiv, hid]; linarith
              rw [hv_i i]
              have hdi_nn : 0 ≤ |d_i| := abs_nonneg _
              have hzm_nn : 0 ≤ |z (Fin.last m) - x₀ (Fin.last m)| / (N : ℝ) ^ 2 := by positivity
              dsimp only [b_m]; nlinarith
            have hfac_i : ∀ i : Fin m,
                (1 + |A_op.adjointEquiv (tubeBasePoint x₀ N k - z) i.castSucc|) ^ (-E_in) *
                  b_m ^ (-E_out) ≤
                (3 : ℝ) ^ E_out *
                  (1 + |z i.castSucc - x₀ i.castSucc| / (N : ℝ) ^ 2) ^ (-E_out) *
                  (1 + |(k i : ℝ) - (N : ℝ)⁻¹ * ((z i.castSucc - x₀ i.castSucc) +
                    c i * (z (Fin.last m) - x₀ (Fin.last m)))|) ^ (-2 : ℝ) := fun i ↦ by
              set a_i := 1 + |A_op.adjointEquiv (tubeBasePoint x₀ N k - z) i.castSucc|
              have ha_i_ge1 : 1 ≤ a_i := le_add_of_nonneg_right (abs_nonneg _)
              have hE_split : a_i ^ (-E_in) ≤ a_i ^ (-E_out) * a_i ^ (-2 : ℝ) := by
                rw [← Real.rpow_add (by linarith)]
                exact Real.rpow_le_rpow_of_exponent_le ha_i_ge1 (by
                  dsimp only [E_in]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity])
              have h3_ineq : a_i ^ (-E_out) * b_m ^ (-E_out) ≤
                  (3 : ℝ) ^ E_out *
                    (1 + |z i.castSucc - x₀ i.castSucc| / (N : ℝ) ^ 2) ^ (-E_out) := by
                rw [← Real.mul_rpow (by linarith) (by linarith),
                  Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
                  ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _),
                  inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _),
                  ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ a_i * b_m) (by norm_num)]
                have hci' : 1 + |z i.castSucc - x₀ i.castSucc| / (N : ℝ) ^ 2 ≤ a_i * b_m * 3 := by
                  linarith [hcoord_ineq i]
                exact Real.rpow_le_rpow (by positivity) hci' hE
              rw [← hv_i i]
              calc a_i ^ (-E_in) * b_m ^ (-E_out)
                  ≤ (a_i ^ (-E_out) * a_i ^ (-2 : ℝ)) * b_m ^ (-E_out) :=
                    mul_le_mul_of_nonneg_right hE_split (Real.rpow_nonneg (by linarith) _)
                _ = (a_i ^ (-E_out) * b_m ^ (-E_out)) * a_i ^ (-2 : ℝ) := by ring
                _ ≤ ((3 : ℝ) ^ E_out *
                      (1 + |z i.castSucc - x₀ i.castSucc| / (N : ℝ) ^ 2) ^ (-E_out)) *
                    a_i ^ (-2 : ℝ) :=
                    mul_le_mul_of_nonneg_right h3_ineq (Real.rpow_nonneg (by linarith) _)
            have hbm_split : b_m ^ (-E_in) ≤ b_m ^ (-E_out) * ∏ _i : Fin m, b_m ^ (-E_out) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← Real.rpow_natCast (b_m ^ (-E_out)), ← Real.rpow_mul (by linarith),
                ← Real.rpow_add (by linarith)]
              exact Real.rpow_le_rpow_of_exponent_le hb_m_ge1
                (by dsimp only [E_in]; ring_nf; linarith)
            rw [prodWeight_def, Fin.prod_univ_castSucc, prodWeight_def, Fin.prod_univ_castSucc]
            simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, div_one, hv_last]
            calc (∏ i : Fin m, (1 + |A_op.adjointEquiv (tubeBasePoint x₀ N k - z) i.castSucc|) ^
                    (-E_in)) * b_m ^ (-E_in)
                ≤ (∏ i : Fin m, (1 + |A_op.adjointEquiv (tubeBasePoint x₀ N k - z) i.castSucc|) ^
                    (-E_in)) * (b_m ^ (-E_out) * ∏ _i : Fin m, b_m ^ (-E_out)) :=
                  mul_le_mul_of_nonneg_left hbm_split
                    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
              _ = (∏ i : Fin m,
                    ((1 + |A_op.adjointEquiv (tubeBasePoint x₀ N k - z) i.castSucc|) ^ (-E_in) *
                      b_m ^ (-E_out))) * b_m ^ (-E_out) := by
                  rw [Finset.prod_mul_distrib]; ring
              _ ≤ (∏ i : Fin m, ((3 : ℝ) ^ E_out *
                      (1 + |z i.castSucc - x₀ i.castSucc| / (N : ℝ) ^ 2) ^ (-E_out) *
                      (1 + |(k i : ℝ) - (N : ℝ)⁻¹ * ((z i.castSucc - x₀ i.castSucc) +
                        c i * (z (Fin.last m) - x₀ (Fin.last m)))|) ^ (-2 : ℝ))) *
                    b_m ^ (-E_out) :=
                  mul_le_mul_of_nonneg_right
                    (Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
                      (Real.rpow_nonneg (by linarith) _)) fun i _ ↦ hfac_i i)
                    (Real.rpow_nonneg (by linarith) _)
              _ = (3 : ℝ) ^ ((m : ℝ) * E_out) *
                    ((∏ i : Fin m, (1 + |z i.castSucc - x₀ i.castSucc| / (N : ℝ) ^ 2) ^ (-E_out)) *
                      b_m ^ (-E_out)) *
                    ∏ i : Fin m, (1 + |(k i : ℝ) - (N : ℝ)⁻¹ * ((z i.castSucc - x₀ i.castSucc) +
                      c i * (z (Fin.last m) - x₀ (Fin.last m)))|) ^ (-2 : ℝ) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                    Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast ((3 : ℝ) ^ E_out),
                    ← Real.rpow_mul (by norm_num), mul_comm E_out (m : ℝ)]; ring
          let t_z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i : Fin m ↦
            (N : ℝ)⁻¹ * ((z i.castSucc - x₀ i.castSucc) + c i * (z (Fin.last m) - x₀ (Fin.last m)))
          calc ∑ k ∈ tubeIndexGrid m N, ENNReal.ofReal
                  (prodWeight E_in 0 1 (A_op.adjointEquiv (tubeBasePoint x₀ N k - z)))
              ≤ ∑ k ∈ tubeIndexGrid m N,
                  ENNReal.ofReal ((3 : ℝ) ^ ((m : ℝ) * E_out) *
                      prodWeight E_out x₀ ((N : ℝ) ^ 2) z) *
                    ENNReal.ofReal (prodWeight 2 (0 + intPoint 1 k) 1 t_z) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                  (prodWeight_nonneg (pow_pos hN_pos 2) _ _))]
                refine ENNReal.ofReal_le_ofReal ((hpw_k k hk).trans_eq ?_)
                congr 1; rw [prodWeight_def]
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                simp only [t_z, intPoint_apply, zero_add, one_mul, div_one, abs_sub_comm]
            _ = ENNReal.ofReal ((3 : ℝ) ^ ((m : ℝ) * E_out) * prodWeight E_out x₀ ((N : ℝ) ^ 2) z) *
                  ∑ k ∈ tubeIndexGrid m N, ENNReal.ofReal (prodWeight 2 (0 + intPoint 1 k) 1 t_z) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ ENNReal.ofReal ((3 : ℝ) ^ ((m : ℝ) * E_out) * prodWeight E_out x₀ ((N : ℝ) ^ 2) z) *
                  ∑' k : Fin m → ℤ, ENNReal.ofReal (prodWeight 2 (0 + intPoint 1 k) 1 t_z) :=
                mul_le_mul_right (sum_le_tsum _) _
            _ ≤ ENNReal.ofReal ((3 : ℝ) ^ ((m : ℝ) * E_out) * prodWeight E_out x₀ ((N : ℝ) ^ 2) z) *
                  ENNReal.ofReal (4 ^ m) :=
                mul_le_mul_right (tsum_prodWeight_intPoint_le le_rfl zero_lt_one 0 t_z) _
            _ = ENNReal.ofReal C_wt * ENNReal.ofReal (prodWeight E_out x₀ ((N : ℝ) ^ 2) z) := by
                rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), mul_right_comm,
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      _ = ENNReal.ofReal (C_wt * ((N : ℝ) ^ (m + 2))⁻¹) *
            eLpNorm (g : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal q)
              (prodWeightMeasure E_out x₀ ((N : ℝ) ^ 2)) ^ q := by
          rw [eLpNorm_prodWeightMeasure_rpow_of_continuous (pow_pos hN_pos 2) hq0 x₀ g.continuous]
          have hpull : ∫⁻ z, (ENNReal.ofReal C_wt *
                ENNReal.ofReal (prodWeight E_out x₀ ((N : ℝ) ^ 2) z)) * ‖g z‖ₑ ^ q =
              ENNReal.ofReal C_wt *
                ∫⁻ z, ENNReal.ofReal (prodWeight E_out x₀ ((N : ℝ) ^ 2) z) * ‖g z‖ₑ ^ q := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr fun z ↦ mul_assoc _ _ _
          rw [hpull, ← mul_assoc, mul_comm (ENNReal.ofReal (((N : ℝ) ^ (m + 2))⁻¹)),
            ← ENNReal.ofReal_mul (by positivity)]

/-- Splitting a weighted $L^q$ norm at scale $L$ into a decaying $\mathbb{Z}^n$-sum of sharp
$L$-cube integrals. -/
theorem eLpNorm_prodWeightMeasure_le_tsum_cube {n : ℕ} {E L q : ℝ} (hE : 0 ≤ E) (hL : 0 < L)
    (hq : 0 < q) (k : Fin n → ℤ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal q)
        (prodWeightMeasure E (intPoint L k) L) ^ q ≤
      ENNReal.ofReal ((2 : ℝ) ^ (E * (n : ℝ))) *
        ∑' r : Fin n → ℤ, ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 r)) *
          ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) |
              ∀ i, L * ((k i + r i : ℤ) : ℝ) ≤ x i ∧ x i < L * (((k i + r i : ℤ) : ℝ) + 1)},
            ‖g x‖ₑ ^ q := by
  let Q : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) := fun r ↦
    {x | ∀ i, L * ((k i + r i : ℤ) : ℝ) ≤ x i ∧ x i < L * (((k i + r i : ℤ) : ℝ) + 1)}
  have hQ_meas : ∀ r, MeasurableSet (Q r) := fun r ↦ by
    rw [show Q r = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
        Set.Ico (L * ((k i + r i : ℤ) : ℝ)) (L * (((k i + r i : ℤ) : ℝ) + 1)) by ext x; simp [Q]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage
      (PiLp.continuous_apply 2 _ i).measurable
  have hdisj : Pairwise (fun r₁ r₂ : Fin n → ℤ ↦ Disjoint (Q r₁) (Q r₂)) := by
    intro r₁ r₂ hne; rw [Set.disjoint_left]; intro x hx1 hx2
    apply hne; funext i
    have h1 := (hx1 i).1; have h2 := (hx2 i).2
    have h3 := (hx2 i).1; have h4 := (hx1 i).2
    have hlt1 : k i + r₁ i < k i + r₂ i + 1 := by exact_mod_cast (by nlinarith :
      ((k i + r₁ i : ℤ) : ℝ) < ((k i + r₂ i : ℤ) : ℝ) + 1)
    have hlt2 : k i + r₂ i < k i + r₁ i + 1 := by exact_mod_cast (by nlinarith :
      ((k i + r₂ i : ℤ) : ℝ) < ((k i + r₁ i : ℤ) : ℝ) + 1)
    omega
  have hunion : (⋃ r : Fin n → ℤ, Q r) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i ↦ ⌊x i / L⌋ - k i, fun i ↦ ?_⟩
    have hadd : k i + (⌊x i / L⌋ - k i) = ⌊x i / L⌋ := by omega
    rw [hadd]
    exact ⟨(le_div_iff₀' hL).mp (Int.floor_le (x i / L)),
      (div_lt_iff₀' hL).mp (Int.lt_floor_add_one (x i / L))⟩
  have hpw_Q : ∀ (r : Fin n → ℤ), ∀ x ∈ Q r,
      prodWeight E (intPoint L k) L x ≤
        (2 : ℝ) ^ (E * (n : ℝ)) * prodWeight E 0 1 (intPoint 1 r) := by
    intro r x hx
    have h1 : ∀ i : Fin n, 1 + |(r i : ℝ)| ≤ 2 * (1 + |x i - L * (k i : ℝ)| / L) := fun i ↦ by
      have hlo := (hx i).1; have hhi := (hx i).2
      rw [Int.cast_add] at hlo hhi
      have hdiff : |(x i - L * (k i : ℝ)) / L - (r i : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor
        · have : 0 ≤ (x i - L * (k i : ℝ)) / L - (r i : ℝ) := by
            rw [sub_nonneg, le_div_iff₀ hL]; linarith
          linarith
        · have : (x i - L * (k i : ℝ)) / L - (r i : ℝ) < 1 := by
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hL]; linarith
          linarith
      have htri := abs_add_le ((x i - L * (k i : ℝ)) / L - (r i : ℝ)) (-((x i - L * (k i : ℝ)) / L))
      rw [show (x i - L * (k i : ℝ)) / L - (r i : ℝ) + -((x i - L * (k i : ℝ)) / L) = -(r i : ℝ)
        by ring, abs_neg, abs_neg, abs_div, abs_of_pos hL] at htri
      linarith [div_nonneg (abs_nonneg (x i - L * (k i : ℝ))) hL.le]
    have hprod : ∏ i : Fin n, (1 + |x i - L * (k i : ℝ)| / L) ^ (-E) ≤
        ∏ i : Fin n, ((2 : ℝ) ^ E * (1 + |(r i : ℝ)|) ^ (-E)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ ?_
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _),
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _),
        ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + |x i - L * (k i : ℝ)| / L) (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) (by linarith [h1 i]) hE
    refine hprod.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast ((2 : ℝ) ^ E), ← Real.rpow_mul (by norm_num), prodWeight_def]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp [intPoint_apply]
  rw [eLpNorm_prodWeightMeasure_rpow_of_continuous hL hq _ g.continuous,
    ← setLIntegral_univ, ← hunion, lintegral_iUnion hQ_meas hdisj, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun r ↦ ?_
  calc ∫⁻ x in Q r, ENNReal.ofReal (prodWeight E (intPoint L k) L x) * ‖g x‖ₑ ^ q
      ≤ ∫⁻ x in Q r, ENNReal.ofReal ((2 : ℝ) ^ (E * (n : ℝ)) *
            prodWeight E 0 1 (intPoint 1 r)) * ‖g x‖ₑ ^ q :=
        setLIntegral_mono' (hQ_meas r) fun x hx ↦
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (hpw_Q r x hx)) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (E * (n : ℝ))) *
          (ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 r)) * ∫⁻ x in Q r, ‖g x‖ₑ ^ q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), mul_assoc]

/-- Spatial translation `x ↦ g (x + v)` on Schwartz space. -/
noncomputable def translateSchwartz {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun x : EuclideanSpace ℝ (Fin n) ↦ x + v)
    (by fun_prop) (isometry_add_right v).antilipschitzWith g

/-- Pointwise evaluation formula `translateSchwartz v g x = g (x + v)`. -/
lemma translateSchwartz_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    translateSchwartz v g x = g (x + v) := rfl

/-- Fourier transform of `translateSchwartz v g` modulates `𝓕 g` by `Real.fourierChar ⟪v, ξ⟫`. -/
lemma fourier_translateSchwartz_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    (𝓕 (translateSchwartz v g) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ =
      Real.fourierChar ⟪v, ξ⟫ • (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have htr := integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.fourierChar (-⟪y - v, ξ⟫) • g y) v
  have heq : ∫ x, Real.fourierChar (-⟪x, ξ⟫) • translateSchwartz v g x =
      ∫ y, Real.fourierChar (-⟪y - v, ξ⟫) • g y := by
    simpa only [translateSchwartz_apply, add_sub_cancel_right] using htr
  rw [heq]
  have hsmul : ∀ (u : Circle) (h : EuclideanSpace ℝ (Fin n) → ℂ),
      ∫ y, u • h y = u • ∫ y, h y := fun u h ↦ by
    let c : ℂ := u; exact integral_const_mul c h
  rw [← hsmul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [inner_sub_left, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_smul]

/-- Spatial translation preserves the Fourier support of a Schwartz function. -/
lemma mem_support_fourier_translateSchwartz_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ Function.support ((𝓕 (translateSchwartz v g) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        EuclideanSpace ℝ (Fin n) → ℂ) ↔
      ξ ∈ Function.support ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        EuclideanSpace ℝ (Fin n) → ℂ) := by
  rw [Function.mem_support, Function.mem_support, fourier_translateSchwartz_apply, Circle.smul_def]
  simp

/-- Peetre shift comparison for `prodWeightMeasure` when translating a Schwartz function by
`intPoint L r` at coarser scale `L' ≥ L`. -/
lemma eLpNorm_translate_prodWeightMeasure_le {n : ℕ} {E L L' q : ℝ} (hE : 0 ≤ E) (hL : 0 < L)
    (hLL' : L ≤ L') (hq : 0 < q) (c : EuclideanSpace ℝ (Fin n)) (r : Fin n → ℤ)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    eLpNorm (translateSchwartz (intPoint L r) g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal q)
        (prodWeightMeasure E c L') ^ q ≤
      ENNReal.ofReal ((prodWeight E 0 1 (intPoint 1 r))⁻¹) *
        eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal q)
          (prodWeightMeasure E c L') ^ q := by
  have hL' : 0 < L' := lt_of_lt_of_le hL hLL'
  rw [eLpNorm_prodWeightMeasure_rpow_of_continuous hL' hq c
      (translateSchwartz (intPoint L r) g).continuous,
    eLpNorm_prodWeightMeasure_rpow_of_continuous hL' hq c g.continuous]
  simp_rw [translateSchwartz_apply]
  have htr : ∫⁻ x, ENNReal.ofReal (prodWeight E c L' x) * ‖g (x + intPoint L r)‖ₑ ^ q =
      ∫⁻ z, ENNReal.ofReal (prodWeight E c L' (z - intPoint L r)) * ‖g z‖ₑ ^ q := by
    rw [← lintegral_add_right_eq_self
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (prodWeight E c L' (z - intPoint L r)) * ‖g z‖ₑ ^ q) (intPoint L r)]
    simp only [add_sub_cancel_right]
  rw [htr]
  have hpw_pos : 0 < prodWeight E 0 1 (intPoint 1 r) := prodWeight_pos zero_lt_one _ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpw_pos.le)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hpeet := prodWeight_peetre hE hL' c (z - intPoint L r) z
  have hsub : z - intPoint L r - z = -intPoint L r := by abel
  rw [hsub] at hpeet
  have hmono : prodWeight E 0 1 (intPoint 1 r) ≤ prodWeight E 0 L' (-intPoint L r) := by
    have hneg : prodWeight E 0 L' (-intPoint L r) = prodWeight E 0 L' (intPoint L r) := by
      simp [prodWeight_def]
    rw [hneg, prodWeight_def, prodWeight_def]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ ?_
    simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, intPoint_apply, one_mul, div_one,
      abs_mul, abs_of_pos hL]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) ?_ hE)
    have hdiv : L * |(r i : ℝ)| / L' ≤ |(r i : ℝ)| := by
      rw [div_le_iff₀ hL', mul_comm |(r i : ℝ)| L']
      exact mul_le_mul_of_nonneg_right hLL' (abs_nonneg _)
    linarith
  have hmul : prodWeight E c L' (z - intPoint L r) * prodWeight E 0 1 (intPoint 1 r) ≤
      prodWeight E c L' z :=
    (mul_le_mul_of_nonneg_left hmono (prodWeight_nonneg hL' _ _)).trans hpeet
  calc prodWeight E c L' (z - intPoint L r)
      = (prodWeight E 0 1 (intPoint 1 r))⁻¹ *
          (prodWeight E c L' (z - intPoint L r) * prodWeight E 0 1 (intPoint 1 r)) := by
        field_simp [hpw_pos.ne']
    _ ≤ (prodWeight E 0 1 (intPoint 1 r))⁻¹ * prodWeight E c L' z :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpw_pos.le)

end TubeMajorant

end MeasureTheory
