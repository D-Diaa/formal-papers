module

public import PaperLib.Analysis.RotationalWaterWaves.HeightProblem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Unit-Strip Elliptic Maximum Principles and Hopf Boundary-Point Lemmas

This module establishes the second-order non-divergence elliptic maximum principles and boundary
derivative estimates on the unit strip $\overline{S} = \mathbb{R} \times [0, 1]$ used in the
proof of Hur's exponential far-field decay theorem for rotational solitary water waves:

- Bridging strip functions $u \in C^2(\overline{S})$ to `EuclideanSpace ℝ (Fin 2)` so that
  `TauCeti.PDE` non-divergence weak/strong maximum principles and Hopf's boundary-point lemma apply
  directly to `stripEllipticOp`;
- A compact-rectangle weak minimum principle and a Phragmén–Lindelöf weak minimum principle on the
  whole unit strip $\overline{S}$;
- Non-attainment of interior local minima for strict supersolutions $L u < 0$, the interior strong
  minimum principle on $\overline{S}$, and local Hopf boundary-point lemmas at the top ($p = 1$)
  and bottom ($p = 0$) boundaries of the strip.

## Main declarations

- `WaterWave.stripEllipticOp`, `WaterWave.stripEllipticOp_add_smul`: non-divergence second-order
  linear elliptic operator on the unit strip and linearity on $C^2(\overline{S})$.
- `WaterWave.strip_rect_nonneg_of_elliptic_le_zero`,
  `WaterWave.strip_nonneg_of_elliptic_le_zero`: compact-rectangle and Phragmén–Lindelöf whole-strip
  weak minimum principles.
- `WaterWave.strip_not_interior_min_of_elliptic_lt_zero`, `WaterWave.strip_strong_min_principle`,
  `WaterWave.strip_hopf_top`, `WaterWave.strip_hopf_bot`: strict supersolution non-attainment,
  strong minimum principle, and Hopf boundary-point lemmas on the strip.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Metric Set Topology

/-! ### Non-divergence elliptic operator on the unit strip and Euclidean bridge -/

section StripEllipticBridge

/-- Non-divergence linear second-order operator on the unit strip:
$L u = a_{11} u_{qq} + 2 a_{12} u_{qp} + a_{22} u_{pp} + b_1 u_q + b_2 u_p$. -/
noncomputable def stripEllipticOp (a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  a₁₁ q p * stripDerivQQ u q p + 2 * a₁₂ q p * stripDerivQP u q p +
    a₂₂ q p * stripDerivPP u q p + b₁ q p * stripDerivQ u q p + b₂ q p * stripDerivP u q p

/-- Pointwise evaluation of `stripEllipticOp`. -/
@[simp, grind =] lemma stripEllipticOp_apply (a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ) (q p : ℝ) :
    stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p =
      a₁₁ q p * stripDerivQQ u q p + 2 * a₁₂ q p * stripDerivQP u q p +
        a₂₂ q p * stripDerivPP u q p + b₁ q p * stripDerivQ u q p +
        b₂ q p * stripDerivP u q p :=
  rfl

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
private noncomputable def eucl2ToProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

private lemma eucl2ToProd_apply (x : EuclideanSpace ℝ (Fin 2)) :
    eucl2ToProd x = (x 0, x 1) := rfl

private lemma eucl2ToProd_symm_apply (z : ℝ × ℝ) :
    (eucl2ToProd.symm z) 0 = z.1 ∧ (eucl2ToProd.symm z) 1 = z.2 := ⟨rfl, rfl⟩

private lemma norm_sq_eucl2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Pull a strip function $u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ back to
`EuclideanSpace ℝ (Fin 2)`. -/
private def toEucl2 (u : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u (x 0) (x 1)

private lemma openStripEucl_eq_preimage :
    {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Ioo (0 : ℝ) 1} =
      eucl2ToProd ⁻¹' openUnitStrip := by
  ext x
  simp [eucl2ToProd_apply, mem_openUnitStrip_iff]

private lemma contDiffAt_toEucl2_of_mem_open {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 2 (toEucl2 u) x := by
  have hmem : eucl2ToProd x ∈ openUnitStrip := by
    simpa [eucl2ToProd_apply, mem_openUnitStrip_iff] using hx
  have hu_at : ContDiffAt ℝ 2 (Function.uncurry u) (eucl2ToProd x) :=
    hu.contDiffAt (Filter.mem_of_superset (isOpen_openUnitStrip.mem_nhds hmem)
      openUnitStrip_subset_closedUnitStrip)
  exact hu_at.comp x eucl2ToProd.contDiff.contDiffAt

private lemma fderiv_toEucl2_single_zero {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (toEucl2 u) x (EuclideanSpace.single 0 1) = stripDerivQ u (x 0) (x 1) := by
  have hcd := contDiffAt_toEucl2_of_mem_open hu hx
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e0) e0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add x
  have hcomp := (hcd.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
    (by simp)
  change HasDerivAt (fun t : ℝ ↦ toEucl2 u (x + t • e0)) _ 0 at hcomp
  have hfun : (fun t : ℝ ↦ toEucl2 u (x + t • e0)) = fun t : ℝ ↦ u (x 0 + t) (x 1) := by
    funext t
    simp [toEucl2, e0]
  rw [hfun] at hcomp
  have hd : HasDerivAt (fun t : ℝ ↦ u (x 0 + t) (x 1)) (stripDerivQ u (x 0) (x 1)) 0 := by
    have hq := hasDerivAt_stripDerivQ_of_contDiffOn_one (hu.of_le one_le_two) (q := x 0)
      (Ioo_subset_Icc_self hx)
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one (hu.of_le one_le_two)
      (Ioo_subset_Icc_self hx)] at hq
    exact (hq.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
      (add_zero _).symm).congr_deriv (mul_one _)
  exact hcomp.unique hd

private lemma fderiv_toEucl2_single_one {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (toEucl2 u) x (EuclideanSpace.single 1 1) = stripDerivP u (x 0) (x 1) := by
  have hcd := contDiffAt_toEucl2_of_mem_open hu hx
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e1) e1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add x
  have hcomp := (hcd.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
    (by simp)
  change HasDerivAt (fun t : ℝ ↦ toEucl2 u (x + t • e1)) _ 0 at hcomp
  have hfun : (fun t : ℝ ↦ toEucl2 u (x + t • e1)) = fun t : ℝ ↦ u (x 0) (x 1 + t) := by
    funext t
    simp [toEucl2, e1]
  rw [hfun] at hcomp
  have hp_nhds : Icc (0 : ℝ) 1 ∈ 𝓝 (x 1) := Icc_mem_nhds hx.1 hx.2
  have hd : HasDerivAt (fun t : ℝ ↦ u (x 0) (x 1 + t)) (stripDerivP u (x 0) (x 1)) 0 := by
    have hp := (hasDerivWithinAt_stripDerivP_of_contDiffOn_one (hu.of_le one_le_two) (q := x 0)
      (Ioo_subset_Icc_self hx)).hasDerivAt hp_nhds
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one (hu.of_le one_le_two)
      (Ioo_subset_Icc_self hx)] at hp
    exact (hp.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 1))
      (add_zero _).symm).congr_deriv (mul_one _)
  exact hcomp.unique hd

private lemma fderiv_fderiv_toEucl2_single {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (fderiv ℝ (toEucl2 u)) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
        stripDerivQQ u (x 0) (x 1) ∧
      fderiv ℝ (fderiv ℝ (toEucl2 u)) x (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1) = stripDerivQP u (x 0) (x 1) ∧
      fderiv ℝ (fderiv ℝ (toEucl2 u)) x (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 0 1) = stripDerivQP u (x 0) (x 1) ∧
      fderiv ℝ (fderiv ℝ (toEucl2 u)) x (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) = stripDerivPP u (x 0) (x 1) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 1 ∈ Ioo (0 : ℝ) 1} := by
    rw [openStripEucl_eq_preimage]
    exact isOpen_openUnitStrip.preimage eucl2ToProd.continuous
  have hnhds : {z : EuclideanSpace ℝ (Fin 2) | z 1 ∈ Ioo (0 : ℝ) 1} ∈ 𝓝 x :=
    hopen.mem_nhds hx
  have hcd := contDiffAt_toEucl2_of_mem_open hu hx
  have hdf : HasFDerivAt (fderiv ℝ (toEucl2 u)) (fderiv ℝ (fderiv ℝ (toEucl2 u)) x) x :=
    ((hcd.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hQ_ev : (fun z ↦ fderiv ℝ (toEucl2 u) z e0) =ᶠ[𝓝 x] toEucl2 (stripDerivQ u) :=
    Filter.mem_of_superset hnhds fun z hz ↦ fderiv_toEucl2_single_zero hu hz
  have hP_ev : (fun z ↦ fderiv ℝ (toEucl2 u) z e1) =ᶠ[𝓝 x] toEucl2 (stripDerivP u) :=
    Filter.mem_of_superset hnhds fun z hz ↦ fderiv_toEucl2_single_one hu hz
  have hQ_fderiv : HasFDerivAt (toEucl2 (stripDerivQ u))
      ((ContinuousLinearMap.apply ℝ ℝ e0).comp (fderiv ℝ (fderiv ℝ (toEucl2 u)) x)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ e0).hasFDerivAt.comp x hdf).congr_of_eventuallyEq hQ_ev.symm
  have hP_fderiv : HasFDerivAt (toEucl2 (stripDerivP u))
      ((ContinuousLinearMap.apply ℝ ℝ e1).comp (fderiv ℝ (fderiv ℝ (toEucl2 u)) x)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ e1).hasFDerivAt.comp x hdf).congr_of_eventuallyEq hP_ev.symm
  have hQ1 := contDiffOn_stripDerivQ_of_contDiffOn_two hu
  have hP1 := contDiffOn_stripDerivP_of_contDiffOn_two hu
  have hline0 : HasDerivAt (fun t : ℝ ↦ x + t • e0) e0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add x
  have hline1 : HasDerivAt (fun t : ℝ ↦ x + t • e1) e1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add x
  have h00 : fderiv ℝ (fderiv ℝ (toEucl2 u)) x e0 e0 = stripDerivQQ u (x 0) (x 1) := by
    have hcomp := hQ_fderiv.comp_hasDerivAt_of_eq (0 : ℝ) hline0 (by simp)
    change HasDerivAt (fun t : ℝ ↦ toEucl2 (stripDerivQ u) (x + t • e0)) _ 0 at hcomp
    have hfun : (fun t : ℝ ↦ toEucl2 (stripDerivQ u) (x + t • e0)) =
        fun t : ℝ ↦ stripDerivQ u (x 0 + t) (x 1) := by
      funext t; simp [toEucl2, e0]
    rw [hfun] at hcomp
    have hq := hasDerivAt_stripDerivQ_of_contDiffOn_one hQ1 (q := x 0) (Ioo_subset_Icc_self hx)
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hQ1 (Ioo_subset_Icc_self hx)] at hq
    have hd : HasDerivAt (fun t : ℝ ↦ stripDerivQ u (x 0 + t) (x 1))
        (stripDerivQQ u (x 0) (x 1)) 0 :=
      (hq.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
        (add_zero _).symm).congr_deriv (by rw [mul_one]; rfl)
    exact hcomp.unique hd
  have h01 : fderiv ℝ (fderiv ℝ (toEucl2 u)) x e0 e1 = stripDerivQP u (x 0) (x 1) := by
    have hcomp := hP_fderiv.comp_hasDerivAt_of_eq (0 : ℝ) hline0 (by simp)
    change HasDerivAt (fun t : ℝ ↦ toEucl2 (stripDerivP u) (x + t • e0)) _ 0 at hcomp
    have hfun : (fun t : ℝ ↦ toEucl2 (stripDerivP u) (x + t • e0)) =
        fun t : ℝ ↦ stripDerivP u (x 0 + t) (x 1) := by
      funext t; simp [toEucl2, e0]
    rw [hfun] at hcomp
    have hq := hasDerivAt_stripDerivQ_of_contDiffOn_one hP1 (q := x 0) (Ioo_subset_Icc_self hx)
    rw [← stripDerivQ_eq_fderivWithin_of_contDiffOn_one hP1 (Ioo_subset_Icc_self hx)] at hq
    have hd : HasDerivAt (fun t : ℝ ↦ stripDerivP u (x 0 + t) (x 1))
        (stripDerivQP u (x 0) (x 1)) 0 :=
      (hq.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
        (add_zero _).symm).congr_deriv (by rw [mul_one]; rfl)
    exact hcomp.unique hd
  have h10 : fderiv ℝ (fderiv ℝ (toEucl2 u)) x e1 e0 = stripDerivQP u (x 0) (x 1) := by
    rw [(hcd.isSymmSndFDerivAt (by simp)).eq]
    exact h01
  have h11 : fderiv ℝ (fderiv ℝ (toEucl2 u)) x e1 e1 = stripDerivPP u (x 0) (x 1) := by
    have hcomp := hP_fderiv.comp_hasDerivAt_of_eq (0 : ℝ) hline1 (by simp)
    change HasDerivAt (fun t : ℝ ↦ toEucl2 (stripDerivP u) (x + t • e1)) _ 0 at hcomp
    have hfun : (fun t : ℝ ↦ toEucl2 (stripDerivP u) (x + t • e1)) =
        fun t : ℝ ↦ stripDerivP u (x 0) (x 1 + t) := by
      funext t; simp [toEucl2, e1]
    rw [hfun] at hcomp
    have hp := (hasDerivWithinAt_stripDerivP_of_contDiffOn_one hP1 (q := x 0)
      (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hP1 (Ioo_subset_Icc_self hx)] at hp
    have hd : HasDerivAt (fun t : ℝ ↦ stripDerivP u (x 0) (x 1 + t))
        (stripDerivPP u (x 0) (x 1)) 0 :=
      (hp.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 1))
        (add_zero _).symm).congr_deriv (by rw [mul_one]; rfl)
    exact hcomp.unique hd
  exact ⟨h00, h01, h10, h11⟩

private def coeffMatrix (a₁₁ a₁₂ a₂₂ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a₁₁ (x 0) (x 1), a₁₂ (x 0) (x 1)],
    ![a₁₂ (x 0) (x 1), a₂₂ (x 0) (x 1)]]

private noncomputable def driftVec (b₁ b₂ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  eucl2ToProd.symm (b₁ (x 0) (x 1), b₂ (x 0) (x 1))

private lemma coeffMatrix_toQuadraticForm' (a₁₁ a₁₂ a₂₂ : ℝ → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    (coeffMatrix a₁₁ a₁₂ a₂₂ x).toQuadraticForm' ξ =
      a₁₁ (x 0) (x 1) * ξ 0 ^ 2 + 2 * a₁₂ (x 0) (x 1) * ξ 0 * ξ 1 +
        a₂₂ (x 0) (x 1) * ξ 1 ^ 2 := by
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, coeffMatrix,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma coeffMatrix_trace (a₁₁ a₁₂ a₂₂ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (coeffMatrix a₁₁ a₁₂ a₂₂ x).trace = a₁₁ (x 0) (x 1) + a₂₂ (x 0) (x 1) := by
  simp [Matrix.trace, Matrix.diag, coeffMatrix, Fin.sum_univ_two]

private lemma norm_driftVec_le {b₁ b₂ : ℝ → ℝ → ℝ} {β : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hb₁ : |b₁ (x 0) (x 1)| ≤ β) (hb₂ : |b₂ (x 0) (x 1)| ≤ β) :
    ‖driftVec b₁ b₂ x‖ ≤ 2 * β := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans hb₁
  have hsq : ‖driftVec b₁ b₂ x‖ ^ 2 ≤ (2 * β) ^ 2 := by
    rw [norm_sq_eucl2]
    have h0 : (driftVec b₁ b₂ x) 0 = b₁ (x 0) (x 1) := rfl
    have h1 : (driftVec b₁ b₂ x) 1 = b₂ (x 0) (x 1) := rfl
    rw [h0, h1]
    have hs1 : b₁ (x 0) (x 1) ^ 2 ≤ β ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hβ])
    have hs2 : b₂ (x 0) (x 1) ^ 2 ≤ β ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hβ])
    nlinarith
  nlinarith [norm_nonneg (driftVec b₁ b₂ x)]

private lemma euclOp_eq_stripEllipticOp {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo (0 : ℝ) 1) :
    (∑ i : Fin 2, ∑ j : Fin 2, coeffMatrix a₁₁ a₁₂ a₂₂ x i j *
      fderiv ℝ (fderiv ℝ (toEucl2 u)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) + fderiv ℝ (toEucl2 u) x (driftVec b₁ b₂ x) =
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u (x 0) (x 1) := by
  obtain ⟨h00, h01, h10, h11⟩ := fderiv_fderiv_toEucl2_single hu hx
  have hdecomp : driftVec b₁ b₂ x =
      b₁ (x 0) (x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b₂ (x 0) (x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [driftVec, eucl2ToProd_symm_apply]
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    fderiv_toEucl2_single_zero hu hx, fderiv_toEucl2_single_one hu hx,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [coeffMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    h00, h01, h10, h11, stripEllipticOp_apply]
  ring

/-- Linearity of `stripEllipticOp` on interior points of the strip for $C^2(\overline{S})$
functions. -/
theorem stripEllipticOp_add_smul {a₁₁ a₁₂ a₂₂ b₁ b₂ f g : ℝ → ℝ → ℝ} (c : ℝ)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) closedUnitStrip)
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) closedUnitStrip)
    {q p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ (fun q' p' ↦ f q' p' + c * g q' p') q p =
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ f q p +
        c * stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ g q p := by
  let x : EuclideanSpace ℝ (Fin 2) := eucl2ToProd.symm (q, p)
  have hx1 : x 1 ∈ Ioo (0 : ℝ) 1 := hp
  have hto : toEucl2 (fun q' p' ↦ f q' p' + c * g q' p') = toEucl2 f + c • toEucl2 g := rfl
  have hcd : ContDiffOn ℝ 2
      (Function.uncurry fun q' p' ↦ f q' p' + c * g q' p') closedUnitStrip :=
    hf.add (contDiffOn_const.mul hg)
  have h1 := euclOp_eq_stripEllipticOp (a₁₁ := a₁₁) (a₁₂ := a₁₂) (a₂₂ := a₂₂) (b₁ := b₁)
    (b₂ := b₂) (u := fun q' p' ↦ f q' p' + c * g q' p') hcd hx1
  rw [hto, TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_add_smul
    (contDiffAt_toEucl2_of_mem_open hf hx1) (contDiffAt_toEucl2_of_mem_open hg hx1),
    euclOp_eq_stripEllipticOp hf hx1, euclOp_eq_stripEllipticOp hg hx1] at h1
  simpa [x, eucl2ToProd_symm_apply] using h1.symm

end StripEllipticBridge

/-! ### Weak, Phragmén–Lindelöf, strong maximum principles, and Hopf lemmas on the strip -/

section StripMaximumPrinciples

/-- **Compact-rectangle weak minimum principle** on $[q_1, q_2] \times [0, 1]$ for a uniformly
elliptic non-divergence operator with bounded drift and zero zeroth-order term. -/
theorem strip_rect_nonneg_of_elliptic_le_zero {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ}
    {q₁ q₂ lam β : ℝ} (hq : q₁ ≤ q₂) (hlam : 0 < lam)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
    (hell : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ ξ₁ ξ₂ : ℝ,
      lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤
        a₁₁ q p * ξ₁ ^ 2 + 2 * a₁₂ q p * ξ₁ * ξ₂ + a₂₂ q p * ξ₂ ^ 2)
    (hb : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, |b₁ q p| ≤ β ∧ |b₂ q p| ≤ β)
    (hL : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1,
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p ≤ 0)
    (hbot : ∀ q ∈ Icc q₁ q₂, 0 ≤ u q 0) (htop : ∀ q ∈ Icc q₁ q₂, 0 ≤ u q 1)
    (hleft : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ u q₁ p)
    (hright : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ u q₂ p)
    {q p : ℝ} (hqm : q ∈ Icc q₁ q₂) (hpm : p ∈ Icc (0 : ℝ) 1) : 0 ≤ u q p := by
  by_cases hqeq : q₁ = q₂
  · subst hqeq
    have hqe : q = q₁ := le_antisymm hqm.2 hqm.1
    rw [hqe]
    exact hleft p hpm
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    eucl2ToProd ⁻¹' (Icc q₁ q₂ ×ˢ Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := by
    have heq : K = eucl2ToProd.symm '' (Icc q₁ q₂ ×ˢ Icc (0 : ℝ) 1) := by
      ext x
      simp [K, Set.mem_image, eucl2ToProd.symm_apply_eq]
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image eucl2ToProd.symm.continuous
  have hint_eq : interior K = eucl2ToProd ⁻¹' (Ioo q₁ q₂ ×ˢ Ioo (0 : ℝ) 1) := by
    have h1 := eucl2ToProd.toHomeomorph.preimage_interior (Icc q₁ q₂ ×ˢ Icc (0 : ℝ) 1)
    rw [interior_prod_eq, interior_Icc, interior_Icc] at h1
    exact h1.symm
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hcontK : ContinuousOn (-toEucl2 u) K :=
    (hu.continuousOn.comp eucl2ToProd.continuous.continuousOn
      (fun x (hx : x ∈ K) ↦ ⟨mem_univ _, hx.2⟩)).neg
  have hneg := TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier
    (K := K) hK_comp (a := coeffMatrix a₁₁ a₁₂ a₂₂) (b := driftVec b₁ b₂) (c := 0)
    (f := -toEucl2 u) (lam := lam) (β := 2 * β) (m := 0) hlam
    (fun x hx ξ ↦ by
      rw [hint_eq] at hx
      have hxm : x 0 ∈ Ioo q₁ q₂ ∧ x 1 ∈ Ioo (0 : ℝ) 1 := hx
      rw [norm_sq_eucl2, coeffMatrix_toQuadraticForm']
      exact hell (x 0) hxm.1 (x 1) hxm.2 (ξ 0) (ξ 1))
    (fun x hx ↦ by
      rw [hint_eq] at hx
      have hxm : x 0 ∈ Ioo q₁ q₂ ∧ x 1 ∈ Ioo (0 : ℝ) 1 := hx
      exact norm_driftVec_le (hb (x 0) hxm.1 (x 1) hxm.2).1 (hb (x 0) hxm.1 (x 1) hxm.2).2)
    (fun _ _ ↦ le_rfl) le_rfl hcontK
    (fun x hx ↦ by
      rw [hint_eq] at hx
      exact (contDiffAt_toEucl2_of_mem_open hu hx.2).neg)
    (fun x hx ↦ by
      rw [hint_eq] at hx
      have hxm : x 0 ∈ Ioo q₁ q₂ ∧ x 1 ∈ Ioo (0 : ℝ) 1 := hx
      rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg, euclOp_eq_stripEllipticOp hu hxm.2]
      simp only [Pi.zero_apply, zero_mul, Left.nonneg_neg_iff]
      exact hL (x 0) hxm.1 (x 1) hxm.2)
    (fun x hx ↦ by
      have hxK : x ∈ K := hK_closed.frontier_subset hx
      have hx_not_int : x ∉ interior K := hx.2
      rw [hint_eq] at hx_not_int
      have hxm : x 0 ∈ Icc q₁ q₂ ∧ x 1 ∈ Icc (0 : ℝ) 1 := hxK
      simp only [Pi.neg_apply, Left.neg_nonpos_iff, toEucl2]
      by_cases h0 : x 0 = q₁
      · rw [h0]; exact hleft (x 1) hxm.2
      · by_cases h1 : x 0 = q₂
        · rw [h1]; exact hright (x 1) hxm.2
        · by_cases h2 : x 1 = 0
          · rw [h2]; exact hbot (x 0) hxm.1
          · by_cases h3 : x 1 = 1
            · rw [h3]; exact htop (x 0) hxm.1
            · exfalso
              exact hx_not_int ⟨⟨lt_of_le_of_ne hxm.1.1 (Ne.symm h0),
                lt_of_le_of_ne hxm.1.2 h1⟩,
                ⟨lt_of_le_of_ne hxm.2.1 (Ne.symm h2), lt_of_le_of_ne hxm.2.2 h3⟩⟩)
  have hx0 : eucl2ToProd.symm (q, p) ∈ K := ⟨hqm, hpm⟩
  have hres := hneg hx0
  simpa [toEucl2, eucl2ToProd_symm_apply] using hres

/-- Explicit Phragmén–Lindelöf strip barrier
$\psi(q, p) = \cosh(\varepsilon q)(e^\alpha + 1 - e^{\alpha p})$. -/
private noncomputable def stripPLBarrier (ε α q p : ℝ) : ℝ :=
  Real.cosh (ε * q) * (Real.exp α + 1 - Real.exp (α * p))

private lemma contDiffOn_two_stripPLBarrier (ε α : ℝ) :
    ContDiffOn ℝ 2 (Function.uncurry (stripPLBarrier ε α)) closedUnitStrip := by
  have hc : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ Real.cosh (ε * z.1)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)
  have hg : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ Real.exp α + 1 - Real.exp (α * z.2)) :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))
  exact (hc.mul hg).contDiffOn

private lemma stripDerivs_stripPLBarrier (ε α q p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivQ (stripPLBarrier ε α) q p =
        ε * Real.sinh (ε * q) * (Real.exp α + 1 - Real.exp (α * p)) ∧
      stripDerivP (stripPLBarrier ε α) q p =
        Real.cosh (ε * q) * (-α * Real.exp (α * p)) ∧
      stripDerivQQ (stripPLBarrier ε α) q p =
        ε ^ 2 * Real.cosh (ε * q) * (Real.exp α + 1 - Real.exp (α * p)) ∧
      stripDerivQP (stripPLBarrier ε α) q p =
        ε * Real.sinh (ε * q) * (-α * Real.exp (α * p)) ∧
      stripDerivPP (stripPLBarrier ε α) q p =
        Real.cosh (ε * q) * (-(α ^ 2) * Real.exp (α * p)) := by
  have hmul_e : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ ε * x) ε t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul ε
  have hmul_a : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ α * x) α t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_mul α
  have hd_cosh : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ ↦ Real.cosh (ε * x)) (ε * Real.sinh (ε * t)) t := fun t ↦
    ((Real.hasDerivAt_cosh (ε * t)).comp t (hmul_e t)).congr_deriv (by ring)
  have hd_sinh : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ ↦ Real.sinh (ε * x)) (ε * Real.cosh (ε * t)) t := fun t ↦
    ((Real.hasDerivAt_sinh (ε * t)).comp t (hmul_e t)).congr_deriv (by ring)
  have hd_exp : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ ↦ Real.exp (α * x)) (α * Real.exp (α * t)) t := fun t ↦
    ((Real.hasDerivAt_exp (α * t)).comp t (hmul_a t)).congr_deriv (by ring)
  have hQ : ∀ q' p' : ℝ, stripDerivQ (stripPLBarrier ε α) q' p' =
      ε * Real.sinh (ε * q') * (Real.exp α + 1 - Real.exp (α * p')) := fun q' p' ↦
    ((hd_cosh q').mul_const _).deriv
  have hP : ∀ q' : ℝ, ∀ p' ∈ Icc (0 : ℝ) 1, stripDerivP (stripPLBarrier ε α) q' p' =
      Real.cosh (ε * q') * (-α * Real.exp (α * p')) := fun q' p' hp' ↦ by
    have hd : HasDerivAt (fun x ↦ stripPLBarrier ε α q' x)
        (Real.cosh (ε * q') * (-α * Real.exp (α * p'))) p' := by
      have h1 := ((hasDerivAt_const p' (Real.exp α + 1)).sub (hd_exp p')).const_mul
        (Real.cosh (ε * q'))
      exact h1.congr_deriv (by ring)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one p' hp')
  have hQQ : stripDerivQQ (stripPLBarrier ε α) q p =
      ε ^ 2 * Real.cosh (ε * q) * (Real.exp α + 1 - Real.exp (α * p)) := by
    rw [stripDerivQQ_apply, show (fun q' ↦ stripDerivQ (stripPLBarrier ε α) q' p) =
      fun q' ↦ ε * Real.sinh (ε * q') * (Real.exp α + 1 - Real.exp (α * p)) from
        funext fun q' ↦ hQ q' p]
    have hd := (((hd_sinh q).const_mul ε).mul_const (Real.exp α + 1 - Real.exp (α * p)))
    simpa [sq, mul_assoc] using hd.deriv
  have hQP : stripDerivQP (stripPLBarrier ε α) q p =
      ε * Real.sinh (ε * q) * (-α * Real.exp (α * p)) := by
    rw [stripDerivQP_apply, show (fun q' ↦ stripDerivP (stripPLBarrier ε α) q' p) =
      fun q' ↦ Real.cosh (ε * q') * (-α * Real.exp (α * p)) from
        funext fun q' ↦ hP q' p hp]
    exact ((hd_cosh q).mul_const _).deriv
  have hPP : stripDerivPP (stripPLBarrier ε α) q p =
      Real.cosh (ε * q) * (-(α ^ 2) * Real.exp (α * p)) := by
    have heq : EqOn (fun p' ↦ stripDerivP (stripPLBarrier ε α) q p')
        (fun p' ↦ Real.cosh (ε * q) * (-α * Real.exp (α * p'))) (Icc (0 : ℝ) 1) :=
      fun p' hp' ↦ hP q p' hp'
    rw [stripDerivPP_apply, derivWithin_congr heq (heq hp)]
    have hd : HasDerivAt (fun p' ↦ Real.cosh (ε * q) * (-α * Real.exp (α * p')))
        (Real.cosh (ε * q) * (-(α ^ 2) * Real.exp (α * p))) p := by
      have h1 := ((hd_exp p).const_mul (-α)).const_mul (Real.cosh (ε * q))
      exact h1.congr_deriv (by ring)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  exact ⟨hQ q p, hP q p hp, hQQ, hQP, hPP⟩

/-- **Phragmén–Lindelöf weak minimum principle on the unit strip $\overline{S}$**: a
$C^2(\overline{S})$ supersolution $L u \le 0$ that is bounded below on $\overline{S}$ and
nonnegative on $p = 0, 1$ is nonnegative throughout $\overline{S}$. -/
theorem strip_nonneg_of_elliptic_le_zero {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ}
    {lam Λ β M : ℝ} (hlam : 0 < lam)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
    (hbdd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, -M ≤ u q p)
    (hell : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ ξ₁ ξ₂ : ℝ,
      lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤
        a₁₁ q p * ξ₁ ^ 2 + 2 * a₁₂ q p * ξ₁ * ξ₂ + a₂₂ q p * ξ₂ ^ 2)
    (ha_bdd : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, |a₁₁ q p| ≤ Λ ∧ |a₁₂ q p| ≤ Λ)
    (hb : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, |b₁ q p| ≤ β ∧ |b₂ q p| ≤ β)
    (hL : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1,
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p ≤ 0)
    (hbot : ∀ q : ℝ, 0 ≤ u q 0) (htop : ∀ q : ℝ, 0 ≤ u q 1)
    {q p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ u q p := by
  have hΛ : 0 ≤ Λ := by
    have h0 := ha_bdd 0 (1 / 2) ⟨by norm_num, by norm_num⟩
    exact (abs_nonneg _).trans h0.1
  have hβ : 0 ≤ β := by
    have h0 := hb 0 (1 / 2) ⟨by norm_num, by norm_num⟩
    exact (abs_nonneg _).trans h0.1
  let α : ℝ := (β + 1) / lam + 1
  have hα_pos : 0 < α := by positivity
  have hα_ell : lam * α ≥ β + 1 := by
    dsimp [α]
    rw [mul_add, mul_div_cancel₀ _ hlam.ne']
    linarith
  let Kcoeff : ℝ := (Λ + 2 * Λ * α + β) * (Real.exp α + 1) + 1
  have hKcoeff_pos : 0 < Kcoeff := by positivity
  let ε : ℝ := min 1 (α / (2 * Kcoeff))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_small : ε * Kcoeff ≤ α / 2 := by
    have h1 : ε ≤ α / (2 * Kcoeff) := min_le_right _ _
    have h2 : ε * (2 * Kcoeff) ≤ α := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hL_bar : ∀ q' : ℝ, ∀ p' ∈ Ioo (0 : ℝ) 1,
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ (stripPLBarrier ε α) q' p' ≤ 0 := by
    intro q' p' hp'
    obtain ⟨hQ, hP, hQQ, hQP, hPP⟩ :=
      stripDerivs_stripPLBarrier ε α q' p' (Ioo_subset_Icc_self hp')
    have ha₂₂ : lam ≤ a₂₂ q' p' := by
      simpa using hell q' p' hp' 0 1
    have hcosh_pos : 0 < Real.cosh (ε * q') := Real.cosh_pos _
    have hsinh_le : |Real.sinh (ε * q')| ≤ Real.cosh (ε * q') := by
      rw [abs_le, Real.sinh_eq, Real.cosh_eq]
      exact ⟨by linarith [Real.exp_pos (ε * q')], by linarith [Real.exp_pos (-(ε * q'))]⟩
    have hexp_ge_one : 1 ≤ Real.exp (α * p') :=
      Real.one_le_exp (mul_nonneg hα_pos.le hp'.1.le)
    have hexp_le : Real.exp (α * p') ≤ Real.exp α :=
      Real.exp_le_exp.mpr (by nlinarith [hp'.2])
    have hg_nonneg : 0 ≤ Real.exp α + 1 - Real.exp (α * p') := by linarith
    have hg_le : Real.exp α + 1 - Real.exp (α * p') ≤ Real.exp α + 1 := by
      linarith [Real.exp_pos (α * p')]
    obtain ⟨ha11, ha12⟩ := ha_bdd q' p' hp'
    obtain ⟨hb1, hb2⟩ := hb q' p' hp'
    let Cq : ℝ := Real.cosh (ε * q')
    let gVal : ℝ := Real.exp α + 1 - Real.exp (α * p')
    have hterm1 : a₁₁ q' p' * (ε ^ 2 * Cq * gVal) ≤ ε * Λ * Cq * (Real.exp α + 1) := by
      have hsq : ε ^ 2 ≤ ε := by nlinarith
      calc a₁₁ q' p' * (ε ^ 2 * Cq * gVal)
          ≤ |a₁₁ q' p'| * (ε ^ 2 * Cq * gVal) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ Λ * (ε * Cq * (Real.exp α + 1)) := by gcongr
        _ = ε * Λ * Cq * (Real.exp α + 1) := by ring
    have hterm2 : 2 * a₁₂ q' p' * (ε * Real.sinh (ε * q') * (-α * Real.exp (α * p'))) ≤
        ε * (2 * Λ * α) * Cq * (Real.exp α + 1) := by
      have habs : |2 * a₁₂ q' p' * (ε * Real.sinh (ε * q') * (-α * Real.exp (α * p')))| =
          2 * |a₁₂ q' p'| * (ε * |Real.sinh (ε * q')| * (α * Real.exp (α * p'))) := by
        simp [abs_mul, abs_of_pos hε_pos, abs_of_pos hα_pos, abs_of_pos (Real.exp_pos _)]
      calc 2 * a₁₂ q' p' * (ε * Real.sinh (ε * q') * (-α * Real.exp (α * p')))
          ≤ |2 * a₁₂ q' p' * (ε * Real.sinh (ε * q') * (-α * Real.exp (α * p')))| :=
            le_abs_self _
        _ = 2 * |a₁₂ q' p'| * (ε * |Real.sinh (ε * q')| * (α * Real.exp (α * p'))) := habs
        _ ≤ 2 * Λ * (ε * Cq * (α * (Real.exp α + 1))) := by gcongr; linarith
        _ = ε * (2 * Λ * α) * Cq * (Real.exp α + 1) := by ring
    have hterm3 : b₁ q' p' * (ε * Real.sinh (ε * q') * gVal) ≤
        ε * β * Cq * (Real.exp α + 1) := by
      have hgVal_nonneg : 0 ≤ gVal := hg_nonneg
      have habs : |b₁ q' p' * (ε * Real.sinh (ε * q') * gVal)| =
          |b₁ q' p'| * (ε * |Real.sinh (ε * q')| * gVal) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_nonneg hgVal_nonneg]
      calc b₁ q' p' * (ε * Real.sinh (ε * q') * gVal)
          ≤ |b₁ q' p' * (ε * Real.sinh (ε * q') * gVal)| := le_abs_self _
        _ = |b₁ q' p'| * (ε * |Real.sinh (ε * q')| * gVal) := habs
        _ ≤ β * (ε * Cq * (Real.exp α + 1)) := by gcongr
        _ = ε * β * Cq * (Real.exp α + 1) := by ring
    have hterm4 : a₂₂ q' p' * (Cq * (-(α ^ 2) * Real.exp (α * p'))) +
        b₂ q' p' * (Cq * (-α * Real.exp (α * p'))) ≤ -α * Cq := by
      have hb2_le : -b₂ q' p' ≤ β := by linarith [(abs_le.mp hb2).1]
      have hcoef : -(a₂₂ q' p' * α ^ 2 + b₂ q' p' * α) ≤ -α := by
        have h1 : lam * α ^ 2 ≤ a₂₂ q' p' * α ^ 2 :=
          mul_le_mul_of_nonneg_right ha₂₂ (sq_nonneg α)
        have h2 : (β + 1) * α ≤ lam * α * α :=
          mul_le_mul_of_nonneg_right hα_ell hα_pos.le
        have h3 : -b₂ q' p' * α ≤ β * α :=
          mul_le_mul_of_nonneg_right hb2_le hα_pos.le
        linarith [show lam * α * α = lam * α ^ 2 by ring]
      have hfactor : a₂₂ q' p' * (Cq * (-(α ^ 2) * Real.exp (α * p'))) +
          b₂ q' p' * (Cq * (-α * Real.exp (α * p'))) =
          (-(a₂₂ q' p' * α ^ 2 + b₂ q' p' * α)) * (Cq * Real.exp (α * p')) := by
        ring
      rw [hfactor]
      calc (-(a₂₂ q' p' * α ^ 2 + b₂ q' p' * α)) * (Cq * Real.exp (α * p'))
          ≤ (-α) * (Cq * Real.exp (α * p')) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ ≤ (-α) * (Cq * 1) :=
            mul_le_mul_of_nonpos_left
              (mul_le_mul_of_nonneg_left hexp_ge_one hcosh_pos.le) (by linarith)
        _ = -α * Cq := by ring
    have hsum_eps : ε * Λ * Cq * (Real.exp α + 1) +
        ε * (2 * Λ * α) * Cq * (Real.exp α + 1) +
        ε * β * Cq * (Real.exp α + 1) ≤ (α / 2) * Cq := by
      have hfactor : ε * Λ * Cq * (Real.exp α + 1) +
          ε * (2 * Λ * α) * Cq * (Real.exp α + 1) +
          ε * β * Cq * (Real.exp α + 1) =
          ε * ((Λ + 2 * Λ * α + β) * (Real.exp α + 1)) * Cq := by ring
      rw [hfactor]
      have hK : (Λ + 2 * Λ * α + β) * (Real.exp α + 1) ≤ Kcoeff := by dsimp [Kcoeff]; linarith
      have h1 : ε * ((Λ + 2 * Λ * α + β) * (Real.exp α + 1)) * Cq ≤ ε * Kcoeff * Cq :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hε_pos.le) hcosh_pos.le
      have h2 : ε * Kcoeff * Cq ≤ (α / 2) * Cq :=
        mul_le_mul_of_nonneg_right hε_small hcosh_pos.le
      linarith
    rw [stripEllipticOp_apply, hQ, hP, hQQ, hQP, hPP]
    have hpos_half : 0 ≤ (α / 2) * Cq := by positivity
    linarith [hterm1, hterm2, hterm3, hterm4, hsum_eps]
  have hbar_ge_cosh : ∀ q' : ℝ, ∀ p' ∈ Icc (0 : ℝ) 1,
      Real.cosh (ε * q') ≤ stripPLBarrier ε α q' p' := by
    intro q' p' hp'
    have hexp_le : Real.exp (α * p') ≤ Real.exp α :=
      Real.exp_le_exp.mpr (by nlinarith [hp'.2])
    have hg1 : 1 ≤ Real.exp α + 1 - Real.exp (α * p') := by linarith
    simpa [stripPLBarrier] using mul_le_mul_of_nonneg_left hg1 (Real.cosh_pos (ε * q')).le
  have hdelta : ∀ δ > 0, 0 ≤ u q p + δ * stripPLBarrier ε α q p := by
    intro δ hδ
    let R : ℝ := max (|q| + 1) ((2 * max M 0 + 2) / (δ * ε) + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hq_mem : q ∈ Icc (-R) R :=
      abs_le.mp (le_trans (by linarith) (le_max_left _ _))
    have hcosh_R : max M 0 / δ ≤ Real.cosh (ε * R) := by
      have h1 : (2 * max M 0 + 2) / (δ * ε) ≤ R :=
        le_trans (by linarith) (le_max_right _ _)
      have h2 : 2 * max M 0 + 2 ≤ R * (δ * ε) := (div_le_iff₀ (by positivity)).mp h1
      have h3 : (1 + ε * R) / 2 ≤ Real.cosh (ε * R) := by
        rw [Real.cosh_eq]
        linarith [Real.add_one_le_exp (ε * R), Real.exp_pos (-(ε * R))]
      rw [div_le_iff₀ hδ]
      have h4 : δ * ((1 + ε * R) / 2) ≤ δ * Real.cosh (ε * R) :=
        mul_le_mul_of_nonneg_left h3 hδ.le
      have h5 : δ * (ε * R) = R * (δ * ε) := by ring
      linarith
    have hv_cd : ContDiffOn ℝ 2
        (Function.uncurry fun q' p' ↦ u q' p' + δ * stripPLBarrier ε α q' p') closedUnitStrip :=
      hu.add (contDiffOn_const.mul (contDiffOn_two_stripPLBarrier ε α))
    refine strip_rect_nonneg_of_elliptic_le_zero (a₁₁ := a₁₁) (a₁₂ := a₁₂) (a₂₂ := a₂₂)
      (b₁ := b₁) (b₂ := b₂)
      (u := fun q' p' ↦ u q' p' + δ * stripPLBarrier ε α q' p')
      (q₁ := -R) (q₂ := R) (lam := lam) (β := β) (by linarith) hlam hv_cd
      (fun q' _ p' hp' ↦ hell q' p' hp')
      (fun q' _ p' hp' ↦ hb q' p' hp')
      (fun q' _ p' hp' ↦ by
        rw [stripEllipticOp_add_smul δ hu (contDiffOn_two_stripPLBarrier ε α) hp']
        nlinarith [hL q' p' hp', hL_bar q' p' hp'])
      (fun q' _ ↦ by
        have hpos_b : 0 ≤ stripPLBarrier ε α q' 0 :=
          (Real.cosh_pos _).le.trans (hbar_ge_cosh q' 0 (left_mem_Icc.mpr zero_le_one))
        nlinarith [hbot q'])
      (fun q' _ ↦ by
        have hpos_b : 0 ≤ stripPLBarrier ε α q' 1 :=
          (Real.cosh_pos _).le.trans (hbar_ge_cosh q' 1 (right_mem_Icc.mpr zero_le_one))
        nlinarith [htop q'])
      (fun p' hp' ↦ by
        have hbR : Real.cosh (ε * R) ≤ stripPLBarrier ε α (-R) p' := by
          simpa [mul_neg, Real.cosh_neg] using hbar_ge_cosh (-R) p' hp'
        have h1 : max M 0 ≤ δ * Real.cosh (ε * R) := by
          linarith [(div_le_iff₀ hδ).mp hcosh_R]
        have hM : M ≤ δ * stripPLBarrier ε α (-R) p' :=
          (le_max_left M 0).trans (h1.trans (mul_le_mul_of_nonneg_left hbR hδ.le))
        linarith [hbdd (-R) p' hp'])
      (fun p' hp' ↦ by
        have hbR : Real.cosh (ε * R) ≤ stripPLBarrier ε α R p' := hbar_ge_cosh R p' hp'
        have h1 : max M 0 ≤ δ * Real.cosh (ε * R) := by
          linarith [(div_le_iff₀ hδ).mp hcosh_R]
        have hM : M ≤ δ * stripPLBarrier ε α R p' :=
          (le_max_left M 0).trans (h1.trans (mul_le_mul_of_nonneg_left hbR hδ.le))
        linarith [hbdd R p' hp'])
      hq_mem hp
  exact le_of_forall_pos_le_add fun δ hδ ↦ by
    have hpos_b : 0 < stripPLBarrier ε α q p :=
      (Real.cosh_pos _).trans_le (hbar_ge_cosh q p hp)
    have h0 := hdelta (δ / stripPLBarrier ε α q p) (by positivity)
    rw [div_mul_cancel₀ _ hpos_b.ne'] at h0
    linarith

/-- A $C^2(\overline{S})$ strict supersolution $L u(q_0, p_0) < 0$ at an interior point
$(q_0, p_0) \in S$ cannot attain a local minimum at $(q_0, p_0)$. -/
theorem strip_not_interior_min_of_elliptic_lt_zero {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ}
    {q₀ p₀ lam : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (hlam : 0 < lam)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
    (hell : ∀ ξ₁ ξ₂ : ℝ, lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤
      a₁₁ q₀ p₀ * ξ₁ ^ 2 + 2 * a₁₂ q₀ p₀ * ξ₁ * ξ₂ + a₂₂ q₀ p₀ * ξ₂ ^ 2)
    (hL : stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q₀ p₀ < 0)
    (hmin : IsLocalMin (Function.uncurry u) (q₀, p₀)) : False := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := eucl2ToProd.symm (q₀, p₀)
  have hx₀1 : x₀ 1 ∈ Ioo (0 : ℝ) 1 := hp₀
  have hcomp : IsLocalMin (toEucl2 u) x₀ := by
    have h1 : IsLocalMin (Function.uncurry u) (eucl2ToProd x₀) := hmin
    exact eucl2ToProd.continuous.continuousAt.eventually h1
  have hmax : IsLocalMax (-toEucl2 u) x₀ := hcomp.neg
  have hpos : 0 < ∑ i : Fin 2, ∑ j : Fin 2, coeffMatrix a₁₁ a₁₂ a₂₂ x₀ i j *
      fderiv ℝ (fderiv ℝ (-toEucl2 u)) x₀ (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (-toEucl2 u) x₀ (driftVec b₁ b₂ x₀) := by
    rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg, euclOp_eq_stripEllipticOp hu hx₀1]
    have h0 : x₀ 0 = q₀ := rfl
    have h1 : x₀ 1 = p₀ := rfl
    rw [h0, h1]
    linarith [hL]
  exact TauCeti.PDE.not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos
    (A := coeffMatrix a₁₁ a₁₂ a₂₂ x₀) (f := -toEucl2 u) (v := driftVec b₁ b₂ x₀)
    (fun ξ ↦ by
      rw [coeffMatrix_toQuadraticForm']
      have h0 : x₀ 0 = q₀ := rfl
      have h1 : x₀ 1 = p₀ := rfl
      rw [h0, h1]
      exact (mul_nonneg hlam.le (by positivity)).trans (hell (ξ 0) (ξ 1)))
    (contDiffAt_toEucl2_of_mem_open hu hx₀1).neg hpos hmax

/-- **Strong minimum principle on the unit strip $\overline{S}$**: if $u \in C^2(\overline{S})$
satisfies $L u \le 0$ on $S$ for a uniformly elliptic operator with bounded trace and drift,
$u \ge 0$ on $\overline{S}$, and $u(q_0, p_0) = 0$ at an interior point $(q_0, p_0) \in S$, then
$u \equiv 0$ on $\overline{S}$. -/
theorem strip_strong_min_principle {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ}
    {lam Λ β q₀ p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (hlam : 0 < lam)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
    (hell : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ ξ₁ ξ₂ : ℝ,
      lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤
        a₁₁ q p * ξ₁ ^ 2 + 2 * a₁₂ q p * ξ₁ * ξ₂ + a₂₂ q p * ξ₂ ^ 2)
    (htr : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, a₁₁ q p + a₂₂ q p ≤ Λ)
    (hb : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, |b₁ q p| ≤ β ∧ |b₂ q p| ≤ β)
    (hL : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1,
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p ≤ 0)
    (hnonneg : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ u q p)
    (hzero : u q₀ p₀ = 0) :
    ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, u q p = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ∈ Ioo (0 : ℝ) 1}
  have hU_open : IsOpen U := by
    rw [show U = eucl2ToProd ⁻¹' openUnitStrip from openStripEucl_eq_preimage]
    exact isOpen_openUnitStrip.preimage eucl2ToProd.continuous
  have hU_conn : IsPreconnected U := by
    have heq : U = eucl2ToProd.symm '' openUnitStrip := by
      ext x
      simp [U, openStripEucl_eq_preimage, Set.mem_image, eucl2ToProd.symm_apply_eq]
    rw [heq]
    exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
      eucl2ToProd.symm.continuous.continuousOn
  let x₀ : EuclideanSpace ℝ (Fin 2) := eucl2ToProd.symm (q₀, p₀)
  have hx₀ : x₀ ∈ U := hp₀
  have hconst := TauCeti.PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
    (u := -toEucl2 u) (a := coeffMatrix a₁₁ a₁₂ a₂₂) (b := driftVec b₁ b₂)
    hU_open hx₀ hU_conn
    (fun x hx ↦ (contDiffAt_toEucl2_of_mem_open hu hx).neg)
    (fun x hx ↦ ⟨lam, hlam, Filter.mem_of_superset (hU_open.mem_nhds hx) fun z hz ξ ↦ by
      rw [norm_sq_eucl2, coeffMatrix_toQuadraticForm']
      exact hell (z 0) (z 1) hz (ξ 0) (ξ 1)⟩)
    (fun x hx ↦ ⟨Λ, Filter.eventually_map.mpr <| Filter.mem_of_superset (hU_open.mem_nhds hx)
      fun z hz ↦ by
        change (coeffMatrix a₁₁ a₁₂ a₂₂ z).trace ≤ Λ
        rw [coeffMatrix_trace]
        exact htr (z 0) (z 1) hz⟩)
    (fun x hx ↦ ⟨2 * β, Filter.eventually_map.mpr <| Filter.mem_of_superset (hU_open.mem_nhds hx)
      fun z hz ↦ norm_driftVec_le (hb (z 0) (z 1) hz).1 (hb (z 0) (z 1) hz).2⟩)
    (fun x hx ↦ by
      rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg, euclOp_eq_stripEllipticOp hu hx]
      exact neg_nonneg.mpr (hL (x 0) (x 1) hx))
    (fun x hx ↦ by
      simp only [Pi.neg_apply, toEucl2, x₀, eucl2ToProd_symm_apply, hzero, neg_zero,
        Left.neg_nonpos_iff]
      exact hnonneg (x 0) (x 1) (Ioo_subset_Icc_self hx))
  have hopen_zero : ∀ z ∈ openUnitStrip, Function.uncurry u z = 0 := by
    intro z hz
    have hzx : eucl2ToProd.symm z ∈ U := mem_openUnitStrip_iff.mp hz
    have h1 := hconst hzx
    simp only [Pi.neg_apply, Function.const_apply, toEucl2, x₀, eucl2ToProd_symm_apply,
      hzero, neg_zero, neg_eq_zero] at h1
    exact h1
  intro q p hp
  have hcl : (q, p) ∈ closure openUnitStrip := by
    rw [closure_openUnitStrip]; exact ⟨mem_univ q, hp⟩
  obtain ⟨zSeq, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp hcl
  have ht_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_tend
    (Eventually.of_forall fun n ↦ openUnitStrip_subset_closedUnitStrip (hz_mem n))
  have hz0 : (Function.uncurry u ∘ zSeq) = fun _ ↦ 0 :=
    funext fun n ↦ hopen_zero (zSeq n) (hz_mem n)
  exact tendsto_nhds_unique ((hu.continuousOn (q, p) ⟨mem_univ q, hp⟩).tendsto.comp ht_within)
    (hz0 ▸ tendsto_const_nhds)

/-- **Hopf boundary-point lemma at the top boundary $p = 1$** on an open horizontal interval
$(q_1, q_2) \ni q_0$: if $u \in C^2(\overline{S})$ satisfies $L u \le 0$ and $u > 0$ on
$(q_1, q_2) \times (0, 1)$, and $u(q_0, 1) = 0$, then $u_p(q_0, 1) < 0$. -/
theorem strip_hopf_top {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ}
    {q₁ q₂ q₀ lam Λ β : ℝ} (hq₀ : q₀ ∈ Ioo q₁ q₂) (hlam : 0 < lam)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
    (hell : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ ξ₁ ξ₂ : ℝ,
      lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤
        a₁₁ q p * ξ₁ ^ 2 + 2 * a₁₂ q p * ξ₁ * ξ₂ + a₂₂ q p * ξ₂ ^ 2)
    (htr : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, a₁₁ q p + a₂₂ q p ≤ Λ)
    (hb : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, |b₁ q p| ≤ β ∧ |b₂ q p| ≤ β)
    (hL : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1,
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p ≤ 0)
    (hpos : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, 0 < u q p)
    (hzero : u q₀ 1 = 0) :
    stripDerivP u q₀ 1 < 0 := by
  let R : ℝ := min (1 / 4) (min (q₀ - q₁) (q₂ - q₀) / 2)
  have hR_pos : 0 < R :=
    lt_min (by norm_num) (half_pos (lt_min (sub_pos.mpr hq₀.1) (sub_pos.mpr hq₀.2)))
  have hR_le1 : R ≤ 1 / 4 := min_le_left _ _
  have hR_lq1 : R < q₀ - q₁ := by
    have h1 : R ≤ (q₀ - q₁) / 2 :=
      (min_le_right _ _).trans (by linarith [min_le_left (q₀ - q₁) (q₂ - q₀)])
    linarith [hq₀.1]
  have hR_lq2 : R < q₂ - q₀ := by
    have h1 : R ≤ (q₂ - q₀) / 2 :=
      (min_le_right _ _).trans (by linarith [min_le_right (q₀ - q₁) (q₂ - q₀)])
    linarith [hq₀.2]
  let y : EuclideanSpace ℝ (Fin 2) := eucl2ToProd.symm (q₀, 1 - R)
  let x₀ : EuclideanSpace ℝ (Fin 2) := eucl2ToProd.symm (q₀, 1)
  have hx₀y : x₀ - y = R • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [x₀, y, eucl2ToProd_symm_apply]
  have hx₀_sph : x₀ ∈ sphere y R := by
    rw [mem_sphere, dist_eq_norm, hx₀y, norm_smul, Real.norm_of_nonneg hR_pos.le]
    simp
  have hball_sub : ∀ x ∈ ball y R, x 0 ∈ Ioo q₁ q₂ ∧ x 1 ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - q₀| < R := by
      have hle : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 2)
      exact hle.trans_lt hx
    have h1 : |x 1 - (1 - R)| < R := by
      have hle : |x 1 - y 1| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
      exact hle.trans_lt hx
    exact ⟨⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2]⟩,
      ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩
  have hdir : R⁻¹ • (x₀ - y) = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [hx₀y, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
  have hderiv_line : HasDerivWithinAt
      (fun t : ℝ ↦ (-toEucl2 u) (x₀ + t • (R⁻¹ • (x₀ - y))))
      (-stripDerivP u q₀ 1) (Iic 0) 0 := by
    rw [hdir]
    have hfun : (fun t : ℝ ↦ (-toEucl2 u) (x₀ + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        fun t : ℝ ↦ -u q₀ (1 + t) := by
      funext t
      simp [toEucl2, x₀, eucl2ToProd_symm_apply]
    rw [hfun]
    have hp := hasDerivWithinAt_stripDerivP_of_contDiffOn_one (hu.of_le one_le_two) (q := q₀)
      (right_mem_Icc.mpr zero_le_one)
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one (hu.of_le one_le_two)
      (right_mem_Icc.mpr zero_le_one)] at hp
    have hp' : HasDerivWithinAt (fun p' ↦ u q₀ p') (stripDerivP u q₀ 1) (Icc (0 : ℝ) 1) (1 + 0) :=
      by simpa using hp
    have hmap : MapsTo (fun t : ℝ ↦ 1 + t) (Icc (-1 : ℝ) 0) (Icc (0 : ℝ) 1) := by
      intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hline : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) 1 (Icc (-1 : ℝ) 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add 1).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun t : ℝ ↦ -u q₀ (1 + t))
        (-stripDerivP u q₀ 1) (Icc (-1 : ℝ) 0) 0 :=
      ((hp'.comp (0 : ℝ) hline hmap).neg).congr_deriv (by ring)
    have hmem_nhds : Icc (-1 : ℝ) 0 ∈ 𝓝[Iic (0 : ℝ)] 0 :=
      mem_nhdsWithin.mpr ⟨Ioi (-1 : ℝ), isOpen_Ioi, by norm_num, fun t ht ↦ ⟨ht.1.le, ht.2⟩⟩
    exact hcomp.mono_of_mem_nhdsWithin hmem_nhds
  have hcont_at : ContinuousWithinAt (-toEucl2 u) (ball y R) x₀ := by
    have h1 : ContinuousWithinAt (Function.uncurry u) closedUnitStrip (eucl2ToProd x₀) :=
      hu.continuousOn (q₀, 1) ⟨mem_univ q₀, right_mem_Icc.mpr zero_le_one⟩
    have h2 : ContinuousWithinAt (Function.uncurry u ∘ eucl2ToProd) (ball y R) x₀ :=
      h1.comp eucl2ToProd.continuous.continuousWithinAt
        (fun x hx ↦ ⟨mem_univ _, Ioo_subset_Icc_self (hball_sub x hx).2⟩)
    exact h2.neg
  have hhopf := TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (a := coeffMatrix a₁₁ a₁₂ a₂₂) (b := driftVec b₁ b₂) (c := 0) (u := -toEucl2 u)
    (Λ := Λ) (β := 2 * β) (γ := 0) hR_pos hx₀_sph hlam
    (fun x hx ξ ↦ by
      obtain ⟨hx0, hx1⟩ := hball_sub x hx
      rw [norm_sq_eucl2, coeffMatrix_toQuadraticForm']
      exact hell (x 0) hx0 (x 1) hx1 (ξ 0) (ξ 1))
    (fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hball_sub x hx
      rw [coeffMatrix_trace]
      exact htr (x 0) hx0 (x 1) hx1)
    (fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hball_sub x hx
      exact norm_driftVec_le (hb (x 0) hx0 (x 1) hx1).1 (hb (x 0) hx0 (x 1) hx1).2)
    (fun _ _ ↦ le_rfl)
    (fun x hx ↦ (contDiffAt_toEucl2_of_mem_open hu (hball_sub x hx).2).neg)
    hcont_at
    (fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hball_sub x hx
      rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg, euclOp_eq_stripEllipticOp hu hx1]
      simp only [Pi.zero_apply, zero_mul, Left.nonneg_neg_iff]
      exact hL (x 0) hx0 (x 1) hx1)
    (fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hball_sub x hx
      simp only [Pi.neg_apply, toEucl2, x₀, eucl2ToProd_symm_apply, hzero, neg_zero,
        Left.neg_neg_iff]
      exact hpos (x 0) hx0 (x 1) hx1)
    (Or.inl fun _ _ ↦ rfl)
    hderiv_line
  linarith

/-- **Hopf boundary-point lemma at the bottom boundary $p = 0$** on an open horizontal interval
$(q_1, q_2) \ni q_0$: if $u \in C^2(\overline{S})$ satisfies $L u \le 0$ and $u > 0$ on
$(q_1, q_2) \times (0, 1)$, and $u(q_0, 0) = 0$, then $u_p(q_0, 0) > 0$. -/
theorem strip_hopf_bot {a₁₁ a₁₂ a₂₂ b₁ b₂ u : ℝ → ℝ → ℝ}
    {q₁ q₂ q₀ lam Λ β : ℝ} (hq₀ : q₀ ∈ Ioo q₁ q₂) (hlam : 0 < lam)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) closedUnitStrip)
    (hell : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ ξ₁ ξ₂ : ℝ,
      lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤
        a₁₁ q p * ξ₁ ^ 2 + 2 * a₁₂ q p * ξ₁ * ξ₂ + a₂₂ q p * ξ₂ ^ 2)
    (htr : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, a₁₁ q p + a₂₂ q p ≤ Λ)
    (hb : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, |b₁ q p| ≤ β ∧ |b₂ q p| ≤ β)
    (hL : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1,
      stripEllipticOp a₁₁ a₁₂ a₂₂ b₁ b₂ u q p ≤ 0)
    (hpos : ∀ q ∈ Ioo q₁ q₂, ∀ p ∈ Ioo (0 : ℝ) 1, 0 < u q p)
    (hzero : u q₀ 0 = 0) :
    0 < stripDerivP u q₀ 0 := by
  let R : ℝ := min (1 / 4) (min (q₀ - q₁) (q₂ - q₀) / 2)
  have hR_pos : 0 < R :=
    lt_min (by norm_num) (half_pos (lt_min (sub_pos.mpr hq₀.1) (sub_pos.mpr hq₀.2)))
  have hR_le1 : R ≤ 1 / 4 := min_le_left _ _
  have hR_lq1 : R < q₀ - q₁ := by
    have h1 : R ≤ (q₀ - q₁) / 2 :=
      (min_le_right _ _).trans (by linarith [min_le_left (q₀ - q₁) (q₂ - q₀)])
    linarith [hq₀.1]
  have hR_lq2 : R < q₂ - q₀ := by
    have h1 : R ≤ (q₂ - q₀) / 2 :=
      (min_le_right _ _).trans (by linarith [min_le_right (q₀ - q₁) (q₂ - q₀)])
    linarith [hq₀.2]
  let y : EuclideanSpace ℝ (Fin 2) := eucl2ToProd.symm (q₀, R)
  let x₀ : EuclideanSpace ℝ (Fin 2) := eucl2ToProd.symm (q₀, 0)
  have hx₀y : x₀ - y = (-R) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [x₀, y, eucl2ToProd_symm_apply]
  have hx₀_sph : x₀ ∈ sphere y R := by
    rw [mem_sphere, dist_eq_norm, hx₀y, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hR_pos.le]
    simp
  have hball_sub : ∀ x ∈ ball y R, x 0 ∈ Ioo q₁ q₂ ∧ x 1 ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - q₀| < R := by
      have hle : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 2)
      exact hle.trans_lt hx
    have h1 : |x 1 - R| < R := by
      have hle : |x 1 - y 1| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
      exact hle.trans_lt hx
    exact ⟨⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2]⟩,
      ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩
  have hdir : R⁻¹ • (x₀ - y) = -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [hx₀y, smul_smul, mul_neg, inv_mul_cancel₀ hR_pos.ne', neg_one_smul]
  have hderiv_line : HasDerivWithinAt
      (fun t : ℝ ↦ (-toEucl2 u) (x₀ + t • (R⁻¹ • (x₀ - y))))
      (stripDerivP u q₀ 0) (Iic 0) 0 := by
    rw [hdir]
    have hfun : (fun t : ℝ ↦
        (-toEucl2 u) (x₀ + t • (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) =
        fun t : ℝ ↦ -u q₀ (-t) := by
      funext t
      simp [toEucl2, x₀, eucl2ToProd_symm_apply]
    rw [hfun]
    have hp := hasDerivWithinAt_stripDerivP_of_contDiffOn_one (hu.of_le one_le_two) (q := q₀)
      (left_mem_Icc.mpr zero_le_one)
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one (hu.of_le one_le_two)
      (left_mem_Icc.mpr zero_le_one)] at hp
    have hp' : HasDerivWithinAt (fun p' ↦ u q₀ p') (stripDerivP u q₀ 0) (Icc (0 : ℝ) 1)
        (-(0 : ℝ)) := by simpa using hp
    have hmap : MapsTo (fun t : ℝ ↦ -t) (Icc (-1 : ℝ) 0) (Icc (0 : ℝ) 1) := by
      intro t ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hline : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Icc (-1 : ℝ) 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun t : ℝ ↦ -u q₀ (-t))
        (stripDerivP u q₀ 0) (Icc (-1 : ℝ) 0) 0 :=
      ((hp'.comp (0 : ℝ) hline hmap).neg).congr_deriv (by ring)
    have hmem_nhds : Icc (-1 : ℝ) 0 ∈ 𝓝[Iic (0 : ℝ)] 0 :=
      mem_nhdsWithin.mpr ⟨Ioi (-1 : ℝ), isOpen_Ioi, by norm_num,
        fun t ht ↦ ⟨ht.1.le, ht.2⟩⟩
    exact hcomp.mono_of_mem_nhdsWithin hmem_nhds
  have hcont_at : ContinuousWithinAt (-toEucl2 u) (ball y R) x₀ := by
    have h1 : ContinuousWithinAt (Function.uncurry u) closedUnitStrip (eucl2ToProd x₀) :=
      hu.continuousOn (q₀, 0) ⟨mem_univ q₀, left_mem_Icc.mpr zero_le_one⟩
    have h2 : ContinuousWithinAt (Function.uncurry u ∘ eucl2ToProd) (ball y R) x₀ :=
      h1.comp eucl2ToProd.continuous.continuousWithinAt
        (fun x hx ↦ ⟨mem_univ _, Ioo_subset_Icc_self (hball_sub x hx).2⟩)
    exact h2.neg
  exact TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (a := coeffMatrix a₁₁ a₁₂ a₂₂) (b := driftVec b₁ b₂) (c := 0) (u := -toEucl2 u)
    (Λ := Λ) (β := 2 * β) (γ := 0) hR_pos hx₀_sph hlam
    (fun x hx ξ ↦ by
      obtain ⟨hx0, hx1⟩ := hball_sub x hx
      rw [norm_sq_eucl2, coeffMatrix_toQuadraticForm']
      exact hell (x 0) hx0 (x 1) hx1 (ξ 0) (ξ 1))
    (fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hball_sub x hx
      rw [coeffMatrix_trace]
      exact htr (x 0) hx0 (x 1) hx1)
    (fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hball_sub x hx
      exact norm_driftVec_le (hb (x 0) hx0 (x 1) hx1).1 (hb (x 0) hx0 (x 1) hx1).2)
    (fun _ _ ↦ le_rfl)
    (fun x hx ↦ (contDiffAt_toEucl2_of_mem_open hu (hball_sub x hx).2).neg)
    hcont_at
    (fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hball_sub x hx
      rw [TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_neg, euclOp_eq_stripEllipticOp hu hx1]
      simp only [Pi.zero_apply, zero_mul, Left.nonneg_neg_iff]
      exact hL (x 0) hx0 (x 1) hx1)
    (fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hball_sub x hx
      simp only [Pi.neg_apply, toEucl2, x₀, eucl2ToProd_symm_apply, hzero, neg_zero,
        Left.neg_neg_iff]
      exact hpos (x 0) hx0 (x 1) hx1)
    (Or.inl fun _ _ ↦ rfl)
    hderiv_line

end StripMaximumPrinciples

end WaterWave
