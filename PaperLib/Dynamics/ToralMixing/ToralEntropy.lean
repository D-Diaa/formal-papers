module

public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import PaperLib.Dynamics.ToralMixing.PositiveConeEntropy
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Dynamics.ToralMixing.AnalyticSpace
import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.OfCompactT2
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Topological and Metric Entropy of Positive Toral Automorphisms and Anosov Maps

This module establishes exact topological and Kolmogorov–Sinai metric entropy for positive
$\mathrm{SL}_2(\mathbb{Z})$ toral automorphisms, conjugacy transfer to positive-cone Anosov
diffeomorphisms on `UnitAddTorus (Fin 2)`, and reusable combinatorial, geometric, and
partition-entropy infrastructure for the uniqueness of the measure of maximal entropy:

1. **Exact topological and metric entropy of positive $\mathrm{SL}_2(\mathbb{Z})$ toral
   automorphisms** (`Dynamics.coverEntropy_toralAuto`, `Dynamics.coverEntropy_matrixEndomorphism`,
   `Dynamics.kolmogorovSinaiEntropy_matrixEndomorphism_volume`): for every positive matrix
   $A_0 \in \mathrm{SL}_2(\mathbb{Z})$, both the Bowen–Dinaburg topological entropy and the
   Kolmogorov–Sinai metric entropy with respect to Haar measure equal $\log \rho(A_0)$.
2. **Topological-conjugacy transfer for positive-cone Anosov diffeomorphisms**
   (`Dynamics.coverEntropy_unitAddTorusHomeomorphOfLift`,
   `Dynamics.kolmogorovSinaiEntropy_unitAddTorusHomeomorphOfLift_le`): every smooth
   positive-cone Anosov diffeomorphism in the homology class of $A_0$ has topological entropy
   $\log \rho(A_0)$ and metric entropy at most $\log \rho(A_0)$.
3. **Hyperplane-arrangement cell counting, shifted grid partitions, two-sided Bowen-ball diameter,
   Jensen partition-entropy splitting, and grid-boundary measure bounds**: reusable estimates
   powering `PaperLib.Dynamics.ToralMixing.UniqueMME`.

## Main declarations

- `Dynamics.abs_det_eq_one_of_det_eq_one`, `Dynamics.coverEntropy_toralAuto`,
  `Dynamics.coverEntropy_matrixEndomorphism`,
  `Dynamics.kolmogorovSinaiEntropy_matrixEndomorphism_volume`.
- `Dynamics.coverEntropy_unitAddTorusHomeomorphOfLift`,
  `Dynamics.kolmogorovSinaiEntropy_unitAddTorusHomeomorphOfLift_le`.
- `Dynamics.card_signPattern_2d_le`, `Dynamics.gl2OfDetOne`, `Dynamics.shiftedGridPartition`,
  `Dynamics.shiftedGridPartition_props`, `Dynamics.twoSided_bowen_diam_le`,
  `Dynamics.jensen_split_partitionEntropy`, `Dynamics.volume_shift_hits_grid_le`.
-/

@[expose] public section

namespace Dynamics

open ENNReal ExpGrowth Filter Function Matrix MeasureTheory Metric Set Topology
open scoped Uniformity symmDiff

private def πU : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun x i ↦ (x i : UnitAddCircle)

/-! ### 1. Eigenbasis and Exact Topological & Metric Entropy -/

section EigenbasisAndEntropy

/-- Unimodularity `|A₀.det| = 1` of a determinant-one integer matrix `A₀`. -/
theorem abs_det_eq_one_of_det_eq_one {d : Type*} [Fintype d] [DecidableEq d]
    {A₀ : Matrix d d ℤ} (hdet : A₀.det = 1) : |A₀.det| = 1 := by
  rw [hdet]; norm_num

/-- Full positive $\mathrm{SL}_2(\mathbb{Z})$ eigenbasis decomposition with uniform coordinate
bounds. -/
lemma sl2_positive_eigenbasis_full {A₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j) :
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := A₀.map (Int.cast : ℤ → ℝ)
    let M₀i : Matrix (Fin 2) (Fin 2) ℝ := (unimodularInvMatrix A₀).map (Int.cast : ℤ → ℝ)
    let Λ₀ : ℝ := perronEigenvalue2x2 M₀
    1 < Λ₀ ∧
      ∃ (vu vs : Fin 2 → ℝ) (αu αs : (Fin 2 → ℝ) → ℝ) (Cinv : ℝ),
        0 < Cinv ∧
        (∀ x, x = αu x • vu + αs x • vs) ∧
        (∀ x, |αu x| ≤ Cinv * ‖WithLp.toLp 2 x‖ ∧ |αs x| ≤ Cinv * ‖WithLp.toLp 2 x‖) ∧
        (∀ m : ℕ, ∀ x, αu ((M₀ ^ m) *ᵥ x) = Λ₀ ^ m * αu x ∧
          αs ((M₀ ^ m) *ᵥ x) = Λ₀⁻¹ ^ m * αs x) ∧
        (∀ m : ℕ, ∀ x, αu ((M₀i ^ m) *ᵥ x) = Λ₀⁻¹ ^ m * αu x ∧
          αs ((M₀i ^ m) *ᵥ x) = Λ₀ ^ m * αs x) := by
  intro M₀ M₀i Λ₀
  have hM₀_pos : ∀ i j, 0 < M₀ i j := fun i j ↦ by
    simp only [M₀, Matrix.map_apply]; exact_mod_cast hpos i j
  have hM₀_ge1 : ∀ i j, (1 : ℝ) ≤ M₀ i j := fun i j ↦ by
    simp only [M₀, Matrix.map_apply]; exact_mod_cast Int.add_one_le_of_lt (hpos i j)
  have hM₀_det : M₀.det = 1 := by
    have h1 := ((Int.castRingHom ℝ).map_det A₀).symm; simpa [M₀, hdet] using h1
  have hΛ₀_gt : 1 < Λ₀ := one_lt_perronEigenvalue2x2 hM₀_pos
    (by linarith [hM₀_ge1 0 0, hM₀_ge1 1 0]) (by linarith [hM₀_ge1 0 1, hM₀_ge1 1 1])
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  have hΔ : 0 ≤ (M₀ 0 0 - M₀ 1 1) ^ 2 + 4 * M₀ 0 1 * M₀ 1 0 := by
    nlinarith [sq_nonneg (M₀ 0 0 - M₀ 1 1), hM₀_pos 0 1, hM₀_pos 1 0]
  have hch := perronEigenvalue2x2_charpoly hΔ
  have hdet_exp : M₀ 0 0 * M₀ 1 1 - M₀ 0 1 * M₀ 1 0 = 1 := by rwa [Matrix.det_fin_two] at hM₀_det
  have htrace : Λ₀ + Λ₀⁻¹ = M₀ 0 0 + M₀ 1 1 := by
    field_simp [hΛ₀_pos.ne']; nlinarith
  have hch_inv : (Λ₀⁻¹ - M₀ 0 0) * (Λ₀⁻¹ - M₀ 1 1) = M₀ 0 1 * M₀ 1 0 := by
    have h2 := congrArg (· * Λ₀⁻¹) htrace
    have h3 : Λ₀ * Λ₀⁻¹ = 1 := mul_inv_cancel₀ hΛ₀_pos.ne'
    nlinarith
  let vu : Fin 2 → ℝ := ![M₀ 0 1, Λ₀ - M₀ 0 0]
  let vs : Fin 2 → ℝ := ![M₀ 0 1, Λ₀⁻¹ - M₀ 0 0]
  have hvu_eig : M₀ *ᵥ vu = Λ₀ • vu := by
    ext i; fin_cases i
    · simp [vu, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp only [Fin.mk_one, vu, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  have hvs_eig : M₀ *ᵥ vs = Λ₀⁻¹ • vs := by
    ext i; fin_cases i
    · simp [vs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp only [Fin.mk_one, vs, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  have hM₀i_mul : M₀i * M₀ = 1 := by
    have h1 : unimodularInvMatrix A₀ * A₀ = 1 :=
      unimodularInvMatrix_mul_of_abs_det_eq_one (abs_det_eq_one_of_det_eq_one hdet)
    change (unimodularInvMatrix A₀).map (Int.castRingHom ℝ) * A₀.map (Int.castRingHom ℝ) = 1
    rw [← Matrix.map_mul, h1]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hvu_inv : M₀i *ᵥ vu = Λ₀⁻¹ • vu := by
    have h1 : M₀i *ᵥ (M₀ *ᵥ vu) = vu := by rw [Matrix.mulVec_mulVec, hM₀i_mul, Matrix.one_mulVec]
    rw [hvu_eig, Matrix.mulVec_smul] at h1
    simpa [smul_smul, inv_mul_cancel₀ hΛ₀_pos.ne'] using congrArg (Λ₀⁻¹ • ·) h1
  have hvs_inv : M₀i *ᵥ vs = Λ₀ • vs := by
    have h1 : M₀i *ᵥ (M₀ *ᵥ vs) = vs := by rw [Matrix.mulVec_mulVec, hM₀i_mul, Matrix.one_mulVec]
    rw [hvs_eig, Matrix.mulVec_smul] at h1
    simpa [smul_smul, mul_inv_cancel₀ hΛ₀_pos.ne'] using congrArg (Λ₀ • ·) h1
  let D : ℝ := M₀ 0 1 * (Λ₀⁻¹ - Λ₀)
  have hD_ne : D ≠ 0 := mul_ne_zero (hM₀_pos 0 1).ne'
    (sub_ne_zero.mpr ((inv_lt_one_of_one_lt₀ hΛ₀_gt).trans hΛ₀_gt).ne)
  let αu : (Fin 2 → ℝ) → ℝ := fun x ↦ ((Λ₀⁻¹ - M₀ 0 0) * x 0 - M₀ 0 1 * x 1) / D
  let αs : (Fin 2 → ℝ) → ℝ := fun x ↦ (-(Λ₀ - M₀ 0 0) * x 0 + M₀ 0 1 * x 1) / D
  have hdecomp : ∀ x : Fin 2 → ℝ, x = αu x • vu + αs x • vs := fun x ↦ by
    ext i; fin_cases i
    · have hnum : (((Λ₀⁻¹ - M₀ 0 0) * x 0 - M₀ 0 1 * x 1) +
          (-(Λ₀ - M₀ 0 0) * x 0 + M₀ 0 1 * x 1)) * M₀ 0 1 = x 0 * D := by
        dsimp only [D]; ring
      simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vu, vs,
        Matrix.cons_val_zero, αu, αs]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_mul, hnum,
        mul_div_cancel_right₀ _ hD_ne]
    · have hnum : ((Λ₀⁻¹ - M₀ 0 0) * x 0 - M₀ 0 1 * x 1) * (Λ₀ - M₀ 0 0) +
          (-(Λ₀ - M₀ 0 0) * x 0 + M₀ 0 1 * x 1) * (Λ₀⁻¹ - M₀ 0 0) = x 1 * D := by
        dsimp only [D]; ring
      simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vu, vs,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, αu, αs]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hnum,
        mul_div_cancel_right₀ _ hD_ne]
  have huniq : ∀ {x : Fin 2 → ℝ} {a b : ℝ}, x = a • vu + b • vs → αu x = a ∧ αs x = b :=
    fun {x a b} hxb ↦ by
      have hx0 : x 0 = a * M₀ 0 1 + b * M₀ 0 1 := by simpa [vu, vs] using congrFun hxb 0
      have hx1 : x 1 = a * (Λ₀ - M₀ 0 0) + b * (Λ₀⁻¹ - M₀ 0 0) := by
        simpa [vu, vs] using congrFun hxb 1
      refine ⟨?_, ?_⟩
      · dsimp only [αu]; rw [div_eq_iff hD_ne, hx0, hx1]; dsimp only [D]; ring
      · dsimp only [αs]; rw [div_eq_iff hD_ne, hx0, hx1]; dsimp only [D]; ring
  have hstep : ∀ {B : Matrix (Fin 2) (Fin 2) ℝ} {cu cs : ℝ},
      B *ᵥ vu = cu • vu → B *ᵥ vs = cs • vs → ∀ (m : ℕ) (x : Fin 2 → ℝ),
      αu ((B ^ m) *ᵥ x) = cu ^ m * αu x ∧ αs ((B ^ m) *ᵥ x) = cs ^ m * αs x :=
    fun {B cu cs} hu hs m ↦ by
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        have h1 : αu (B *ᵥ ((B ^ m) *ᵥ x)) = cu * αu ((B ^ m) *ᵥ x) ∧
            αs (B *ᵥ ((B ^ m) *ᵥ x)) = cs * αs ((B ^ m) *ᵥ x) := huniq (by
          conv_lhs => rw [hdecomp ((B ^ m) *ᵥ x)]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hs,
            smul_smul, smul_smul, mul_comm (αu _), mul_comm (αs _)])
        rw [pow_succ', ← Matrix.mulVec_mulVec, h1.1, h1.2, (ih x).1, (ih x).2]
        exact ⟨by rw [pow_succ', mul_assoc], by rw [pow_succ', mul_assoc]⟩
  let Cinv : ℝ := (|Λ₀⁻¹ - M₀ 0 0| + |Λ₀ - M₀ 0 0| + M₀ 0 1 + 1) / |D|
  have hM01_pos : 0 < M₀ 0 1 := hM₀_pos 0 1
  have hDpos : 0 < |D| := abs_pos.mpr hD_ne
  have hCinv_pos : 0 < Cinv := div_pos
    (by linarith [abs_nonneg (Λ₀⁻¹ - M₀ 0 0), abs_nonneg (Λ₀ - M₀ 0 0), hM01_pos]) hDpos
  have habs_coord : ∀ (x : Fin 2 → ℝ) (k : Fin 2), |x k| ≤ ‖WithLp.toLp 2 x‖ := fun x k ↦ by
    have hsq : (x k) ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, sq_abs] <;>
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    nlinarith [sq_abs (x k), abs_nonneg (x k), norm_nonneg (WithLp.toLp 2 x)]
  refine ⟨hΛ₀_gt, vu, vs, αu, αs, Cinv, hCinv_pos, hdecomp, fun x ↦ ?_,
    hstep hvu_eig hvs_eig, hstep hvu_inv hvs_inv⟩
  have h0 := habs_coord x 0; have h1 := habs_coord x 1
  have hCmul : Cinv * ‖WithLp.toLp 2 x‖ * |D| =
      (|Λ₀⁻¹ - M₀ 0 0| + |Λ₀ - M₀ 0 0| + M₀ 0 1 + 1) * ‖WithLp.toLp 2 x‖ := by
    dsimp only [Cinv]; field_simp [hDpos.ne']
  refine ⟨?_, ?_⟩
  · rw [show αu x = ((Λ₀⁻¹ - M₀ 0 0) * x 0 - M₀ 0 1 * x 1) / D from rfl, abs_div,
      div_le_iff₀ hDpos, hCmul]
    have hnum : |(Λ₀⁻¹ - M₀ 0 0) * x 0 - M₀ 0 1 * x 1| ≤
        |Λ₀⁻¹ - M₀ 0 0| * |x 0| + M₀ 0 1 * |x 1| :=
      (abs_sub _ _).trans_eq (by rw [_root_.abs_mul, _root_.abs_mul, abs_of_pos hM01_pos])
    nlinarith [abs_nonneg (Λ₀⁻¹ - M₀ 0 0), abs_nonneg (Λ₀ - M₀ 0 0), norm_nonneg (WithLp.toLp 2 x)]
  · rw [show αs x = (-(Λ₀ - M₀ 0 0) * x 0 + M₀ 0 1 * x 1) / D from rfl, abs_div,
      div_le_iff₀ hDpos, hCmul]
    have hnum : |-(Λ₀ - M₀ 0 0) * x 0 + M₀ 0 1 * x 1| ≤
        |Λ₀ - M₀ 0 0| * |x 0| + M₀ 0 1 * |x 1| :=
      (abs_add_le _ _).trans_eq (by
        rw [_root_.abs_mul, abs_neg, _root_.abs_mul, abs_of_pos hM01_pos])
    nlinarith [abs_nonneg (Λ₀⁻¹ - M₀ 0 0), abs_nonneg (Λ₀ - M₀ 0 0), norm_nonneg (WithLp.toLp 2 x)]

private lemma coverEntropy_eq_of_homeomorph_semiconj
    {X Y : Type*} [UniformSpace X] [CompactSpace X] [UniformSpace Y] [CompactSpace Y]
    {f : X → X} {g : Y → Y} (h : X ≃ₜ Y) (hconj : Function.Semiconj h f g) :
    coverEntropy f Set.univ = coverEntropy g Set.univ := by
  have hconj_symm : Function.Semiconj h.symm g f := fun y ↦
    h.injective (by rw [h.apply_symm_apply, hconj.eq (h.symm y), h.apply_symm_apply])
  have hle1 := coverEntropy_image_le_of_uniformContinuous hconj
    (CompactSpace.uniformContinuous_of_continuous h.continuous) Set.univ
  have hle2 := coverEntropy_image_le_of_uniformContinuous hconj_symm
    (CompactSpace.uniformContinuous_of_continuous h.symm.continuous) Set.univ
  rw [Set.image_univ, h.surjective.range_eq] at hle1
  rw [Set.image_univ, h.symm.surjective.range_eq] at hle2
  exact le_antisymm hle2 hle1

private lemma hasPositiveDetOneJacobian_linear
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j) :
    HasPositiveDetOneJacobian (euclideanLinearHomeomorph (abs_det_eq_one_of_det_eq_one hdet))
      A₀ (A₀.map (Int.cast : ℤ → ℝ)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := A₀.map (Int.cast : ℤ → ℝ)
  have hM_pos : ∀ i j, 0 < M i j := fun i j ↦ by
    simp only [M, Matrix.map_apply]; exact_mod_cast hpos i j
  have hM_ge1 : ∀ i j, (1 : ℝ) ≤ M i j := fun i j ↦ by
    simp only [M, Matrix.map_apply]; exact_mod_cast Int.add_one_le_of_lt (hpos i j)
  have hM_det : M.det = 1 := by
    have h1 := ((Int.castRingHom ℝ).map_det A₀).symm; simpa [M, hdet] using h1
  have h00 := hM_ge1 0 0; have h01 := hM_ge1 0 1; have h10 := hM_ge1 1 0; have h11 := hM_ge1 1 1
  refine ⟨fun x k ↦ by
      rw [euclideanLinearHomeomorph_apply, euclideanLinearHomeomorph_apply, map_add,
        euclideanMatrixCLM_euclideanIntCastHom],
    abs_det_eq_one_of_det_eq_one hdet,
    (euclideanMatrixCLM A₀).contDiff, (euclideanMatrixCLM (unimodularInvMatrix A₀)).contDiff,
    hM_pos, by linarith, by linarith, by linarith, by linarith,
    fun x ↦ ⟨by rw [jacobianMatrix2_euclideanLinearHomeomorph]; exact hM_det,
      fun i j ↦ by rw [jacobianMatrix2_euclideanLinearHomeomorph]⟩⟩

private lemma unitAddTorusHomeomorphOfLift_linear_eq
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j) :
    ⇑(unitAddTorusHomeomorphOfLift (euclideanLinearHomeomorph (abs_det_eq_one_of_det_eq_one hdet))
        (hasPositiveDetOneJacobian_linear hdet hpos).1
        (hasPositiveDetOneJacobian_linear hdet hpos).2.1) =
      UnitAddTorus.matrixEndomorphism A₀ := by
  funext z; obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe (d := Fin 2) z; ext i
  rw [unitAddTorusHomeomorphOfLift_coe, euclideanLinearHomeomorph_apply, euclideanMatrixCLM_apply,
    UnitAddTorus.matrixEndomorphism_coe]
  rfl

/-- Left translation on `UnitAddTorus (Fin 2)` preserves normalized Haar `volume`. -/
lemma measurePreserving_add_left_unitAddTorus (q : UnitAddTorus (Fin 2)) :
    MeasurePreserving (q + ·) (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact MeasureTheory.measurePreserving_pi (μ := fun _ : Fin 2 ↦ AddCircle.haarAddCircle)
    (ν := fun _ : Fin 2 ↦ AddCircle.haarAddCircle) (f := fun i : Fin 2 ↦ (q i + ·))
    fun i ↦ measurePreserving_add_left AddCircle.haarAddCircle (q i)

/-- Additivity of `(euclideanTorusHomeomorphUnitAddTorus 2).symm`. -/
lemma eU_symm_add (a b : UnitAddTorus (Fin 2)) :
    (euclideanTorusHomeomorphUnitAddTorus 2).symm (a + b) =
      (euclideanTorusHomeomorphUnitAddTorus 2).symm a +
        (euclideanTorusHomeomorphUnitAddTorus 2).symm b := by
  obtain ⟨xa, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe (d := Fin 2) a
  obtain ⟨xb, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe (d := Fin 2) b
  change (euclideanTorusHomeomorphUnitAddTorus 2).symm
      (fun i ↦ ((xa i + xb i : ℝ) : UnitAddCircle)) =
    (euclideanTorusHomeomorphUnitAddTorus 2).symm (fun i ↦ (xa i : UnitAddCircle)) +
      (euclideanTorusHomeomorphUnitAddTorus 2).symm (fun i ↦ (xb i : UnitAddCircle))
  rw [euclideanTorusHomeomorphUnitAddTorus_symm_coe,
    euclideanTorusHomeomorphUnitAddTorus_symm_coe, euclideanTorusHomeomorphUnitAddTorus_symm_coe]
  exact map_add _ (WithLp.toLp 2 xa) (WithLp.toLp 2 xb)

/-- `(euclideanTorusHomeomorphUnitAddTorus 2).symm 0 = 0`. -/
lemma eU_symm_zero : (euclideanTorusHomeomorphUnitAddTorus 2).symm 0 = 0 := by
  have h := eU_symm_add 0 0; rw [add_zero] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

private lemma eU_symm_sub (a b : UnitAddTorus (Fin 2)) :
    (euclideanTorusHomeomorphUnitAddTorus 2).symm (a - b) =
      (euclideanTorusHomeomorphUnitAddTorus 2).symm a -
        (euclideanTorusHomeomorphUnitAddTorus 2).symm b := by
  apply add_right_cancel (b := (euclideanTorusHomeomorphUnitAddTorus 2).symm b)
  rw [sub_add_cancel, ← eU_symm_add, sub_add_cancel]

/-- Packing upper bound on `(m, ε)`-separated sets from a Bowen-ball volume lower bound. -/
lemma sep_card_le_of_bowen_lower {A₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : A₀.det = 1) {ε c : ℝ} (hc_pos : 0 < c) (m : ℕ)
    (hlow : c * (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))⁻¹ ^ m ≤
      (volume (unitAddTorusBowenBall (UnitAddTorus.matrixEndomorphism A₀) m 0 (ε / 2))).toReal)
    (hΛ₀_pos : 0 < perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))
    {s : Finset (EuclideanTorus 2)}
    (hs : IsMetricSeparated ⇑(toralAuto (abs_det_eq_one_of_det_eq_one hdet)) Set.univ m ε
      (s : Set (EuclideanTorus 2))) :
    (s.card : ℝ) ≤ c⁻¹ * perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)) ^ m := by
  let hAdet := abs_det_eq_one_of_det_eq_one hdet
  let F := toralAuto hAdet
  let S := UnitAddTorus.matrixEndomorphism A₀
  let eU := euclideanTorusHomeomorphUnitAddTorus 2
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.isProbabilityMeasure_volume
  have hsem : ∀ k : ℕ, ∀ x : EuclideanTorus 2, (S^[k]) (eU x) = eU ((⇑F)^[k] x) := fun k ↦ by
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (semiconj_euclideanTorusHomeomorphUnitAddTorus_toralAuto hAdet _).symm
  have htransl : ∀ q : UnitAddTorus (Fin 2),
      c * (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))⁻¹ ^ m ≤
        (volume (unitAddTorusBowenBall S m q (ε / 2))).toReal := fun q ↦ by
    have hhom : ∀ k : ℕ, ∀ a b : UnitAddTorus (Fin 2), (S^[k]) (a + b) = (S^[k]) a + (S^[k]) b :=
      fun k ↦ by
        induction k with
        | zero => intro a b; rfl
        | succ k ih =>
          intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, map_add]
    have hz0 : ∀ k : ℕ, (S^[k]) 0 = 0 := fun k ↦ by
      have h := hhom k 0 0; rw [add_zero] at h
      exact add_right_cancel (h.symm.trans (zero_add _).symm)
    have hpre : ((q + ·) ⁻¹' unitAddTorusBowenBall S m q (ε / 2)) =
        unitAddTorusBowenBall S m 0 (ε / 2) := by
      ext z; simp only [mem_preimage, mem_unitAddTorusBowenBall_iff]
      refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
      rw [hhom k q z, hz0 k, unitAddTorusDist_def, unitAddTorusDist_def, eU_symm_add, eU_symm_zero]
      have hd : dist (eU.symm ((S^[k]) q) + eU.symm ((S^[k]) z)) (eU.symm ((S^[k]) q)) =
          dist (eU.symm ((S^[k]) z)) 0 := by
        rw [dist_eq_norm, dist_eq_norm, _root_.add_sub_cancel_left, sub_zero]
      change dist (eU.symm ((S^[k]) q) + eU.symm ((S^[k]) z)) (eU.symm ((S^[k]) q)) < ε / 2 ↔ _
      rw [hd]
    have hveq : volume (unitAddTorusBowenBall S m 0 (ε / 2)) =
        volume (unitAddTorusBowenBall S m q (ε / 2)) := by
      rw [← hpre]; exact (measurePreserving_add_left_unitAddTorus q).measure_preimage
        (measurableSet_unitAddTorusBowenBall (UnitAddTorus.continuous_matrixEndomorphism A₀)
          m q (ε / 2)).nullMeasurableSet
    rw [← hveq]; exact hlow
  let B : EuclideanTorus 2 → Set (UnitAddTorus (Fin 2)) := fun x ↦
    unitAddTorusBowenBall S m (eU x) (ε / 2)
  have hdisj : (s : Set (EuclideanTorus 2)).PairwiseDisjoint B := by
    intro x hx y hy hxy; change Disjoint (B x) (B y); rw [Set.disjoint_left]
    intro z hzx hzy; obtain ⟨k, hk, hge⟩ := hs.2 hx hy hxy
    have h1 := hzx k hk; have h2 := hzy k hk
    rw [hsem k x, unitAddTorusDist_def, eU.symm_apply_apply] at h1
    rw [hsem k y, unitAddTorusDist_def, eU.symm_apply_apply] at h2
    linarith [dist_triangle_left ((⇑F)^[k] x) ((⇑F)^[k] y) (eU.symm ((S^[k]) z))]
  have hB_meas : ∀ x ∈ s, MeasurableSet (B x) := fun x _ ↦
    measurableSet_unitAddTorusBowenBall (UnitAddTorus.continuous_matrixEndomorphism A₀) m
      (eU x) (ε / 2)
  have hsum_le : ∑ x ∈ s, volume.real (B x) ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj hB_meas]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
  set Λ₀ := perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ))
  have hmul : (s.card : ℝ) * (c * Λ₀⁻¹ ^ m) ≤ 1 :=
    (by simp : (s.card : ℝ) * (c * Λ₀⁻¹ ^ m) = ∑ _x ∈ s, c * Λ₀⁻¹ ^ m).trans_le
      ((Finset.sum_le_sum fun x _ ↦ htransl (eU x)).trans hsum_le)
  have h2 := mul_le_mul_of_nonneg_right hmul
    (mul_nonneg (inv_nonneg.mpr hc_pos.le) (pow_nonneg hΛ₀_pos.le m))
  have hcan : c * Λ₀⁻¹ ^ m * (c⁻¹ * Λ₀ ^ m) = 1 := by
    rw [inv_pow]; field_simp [hc_pos.ne', (pow_pos hΛ₀_pos m).ne']
  nlinarith

private lemma toralAuto_cover_upper {A₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j) :
    coverEntropy ⇑(toralAuto (abs_det_eq_one_of_det_eq_one hdet)) Set.univ ≤
      ENNReal.log (ENNReal.ofReal (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) := by
  have hΛ₀_gt : 1 < perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)) :=
    (sl2_positive_eigenbasis_full hdet hpos).1
  have hΛ₀_pos : 0 < perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)) := by linarith
  rw [coverEntropy_eq_sSup_metricSep, sSup_image]
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨c, hc_pos, hlow⟩ := exists_volume_bowenBall_ge_matrixEndomorphism hdet hpos 0
    (half_pos hε)
  have hev : ∀ᶠ n : ℕ in atTop,
      (metricSepMaxcard ⇑(toralAuto (abs_det_eq_one_of_det_eq_one hdet)) Set.univ n ε : ℝ≥0∞) ≤
        ENNReal.ofReal c⁻¹ *
          (ENNReal.ofReal (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) ^ n := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hn_enat : metricSepMaxcard ⇑(toralAuto (abs_det_eq_one_of_det_eq_one hdet)) Set.univ n ε ≤
        ((Nat.floor (c⁻¹ * (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ))) ^ n) : ℕ) : ℕ∞) := by
      rw [metricSepMaxcard_def]
      exact iSup₂_le fun s hs ↦ WithTop.coe_le_coe.mpr
        (Nat.le_floor (sep_card_le_of_bowen_lower hdet hc_pos n (hlow n) hΛ₀_pos hs))
    refine (ENat.toENNReal_mono hn_enat).trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hΛ₀_pos.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
  exact (expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top hev).trans_eq expGrowthSup_pow

private lemma coe_ofReal_log_eq_ennreal_log {x : ℝ} (hx : 1 < x) :
    ((ENNReal.ofReal (Real.log x) : ℝ≥0∞) : EReal) = ENNReal.log (ENNReal.ofReal x) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg hx.le)]
  exact (ENNReal.log_ofReal_of_pos (by linarith)).symm

/-- **Exact topological entropy of a positive $\mathrm{SL}_2(\mathbb{Z})$ toral automorphism on
`EuclideanTorus 2`**: `coverEntropy ⇑(toralAuto hAdet) Set.univ = log (perronEigenvalue2x2 A₀)`. -/
theorem coverEntropy_toralAuto {A₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j) :
    coverEntropy ⇑(toralAuto (abs_det_eq_one_of_det_eq_one hdet)) Set.univ =
      ENNReal.log (ENNReal.ofReal (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) := by
  have hPos := hasPositiveDetOneJacobian_linear hdet hpos
  have hΛ₀_gt : 1 < perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)) :=
    (sl2_positive_eigenbasis_full hdet hpos).1
  have hmpS : MeasurePreserving (UnitAddTorus.matrixEndomorphism A₀)
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.measurePreserving_matrixEndomorphism (by rw [hdet]; decide)
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.isProbabilityMeasure_volume
  have hks_ge : ENNReal.ofReal (Real.log (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) ≤
      MeasureTheory.kolmogorovSinaiEntropy (UnitAddTorus.matrixEndomorphism A₀)
        (volume : Measure (UnitAddTorus (Fin 2))) := by
    have h1 := kolmogorovSinaiEntropy_ge_log_perronEigenvalue2x2 hPos
      (by rwa [unitAddTorusHomeomorphOfLift_linear_eq hdet hpos])
    rwa [unitAddTorusHomeomorphOfLift_linear_eq hdet hpos] at h1
  refine le_antisymm (toralAuto_cover_upper hdet hpos) ?_
  rw [← coe_ofReal_log_eq_ennreal_log hΛ₀_gt,
    coverEntropy_eq_of_homeomorph_semiconj (euclideanTorusHomeomorphUnitAddTorus 2)
      (semiconj_euclideanTorusHomeomorphUnitAddTorus_toralAuto (abs_det_eq_one_of_det_eq_one hdet))]
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hks_ge).trans
    (kolmogorovSinaiEntropy_le_coverEntropy_metric
      (UnitAddTorus.continuous_matrixEndomorphism A₀) hmpS)

/-- **Exact topological entropy of `UnitAddTorus.matrixEndomorphism A₀`** for any positive matrix
`A₀ ∈ SL₂(ℤ)`. -/
theorem coverEntropy_matrixEndomorphism {A₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j) :
    coverEntropy (UnitAddTorus.matrixEndomorphism A₀) Set.univ =
      ENNReal.log (ENNReal.ofReal (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) := by
  rw [← coverEntropy_eq_of_homeomorph_semiconj (euclideanTorusHomeomorphUnitAddTorus 2)
    (semiconj_euclideanTorusHomeomorphUnitAddTorus_toralAuto (abs_det_eq_one_of_det_eq_one hdet))]
  exact coverEntropy_toralAuto hdet hpos

/-- **Exact Kolmogorov–Sinai metric entropy of `UnitAddTorus.matrixEndomorphism A₀` with respect to
Haar measure `volume`** for any positive matrix `A₀ ∈ SL₂(ℤ)`. -/
theorem kolmogorovSinaiEntropy_matrixEndomorphism_volume {A₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j) :
    MeasureTheory.kolmogorovSinaiEntropy (UnitAddTorus.matrixEndomorphism A₀)
        (volume : Measure (UnitAddTorus (Fin 2))) =
      ENNReal.ofReal (Real.log (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) := by
  have hPos := hasPositiveDetOneJacobian_linear hdet hpos
  have hΛ₀_gt : 1 < perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)) :=
    (sl2_positive_eigenbasis_full hdet hpos).1
  have hmpS : MeasurePreserving (UnitAddTorus.matrixEndomorphism A₀)
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.measurePreserving_matrixEndomorphism (by rw [hdet]; decide)
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.isProbabilityMeasure_volume
  have hks_ge : ENNReal.ofReal (Real.log (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) ≤
      MeasureTheory.kolmogorovSinaiEntropy (UnitAddTorus.matrixEndomorphism A₀)
        (volume : Measure (UnitAddTorus (Fin 2))) := by
    have h1 := kolmogorovSinaiEntropy_ge_log_perronEigenvalue2x2 hPos
      (by rwa [unitAddTorusHomeomorphOfLift_linear_eq hdet hpos])
    rwa [unitAddTorusHomeomorphOfLift_linear_eq hdet hpos] at h1
  have hks_le : (MeasureTheory.kolmogorovSinaiEntropy (UnitAddTorus.matrixEndomorphism A₀)
      (volume : Measure (UnitAddTorus (Fin 2))) : EReal) ≤
      (ENNReal.ofReal (Real.log (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) : EReal) := by
    rw [coe_ofReal_log_eq_ennreal_log hΛ₀_gt, ← coverEntropy_matrixEndomorphism hdet hpos]
    exact kolmogorovSinaiEntropy_le_coverEntropy_metric
      (UnitAddTorus.continuous_matrixEndomorphism A₀) hmpS
  exact le_antisymm (EReal.coe_ennreal_le_coe_ennreal_iff.mp hks_le) hks_ge

/-- **Exact topological entropy of a positive-cone Anosov diffeomorphism** on
`UnitAddTorus (Fin 2)`: via topological conjugacy to `UnitAddTorus.matrixEndomorphism A₀`, its
topological entropy equals `log (perronEigenvalue2x2 A₀)`. -/
theorem coverEntropy_unitAddTorusHomeomorphOfLift
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A₀ M) (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j) :
    coverEntropy ⇑(unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1) Set.univ =
      ENNReal.log (ENNReal.ofReal (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) := by
  obtain ⟨h, hconj⟩ :=
    exists_topologicalConjugacy_matrixEndomorphism_of_hasPositiveDetOneJacobian hPos
  rw [coverEntropy_eq_of_homeomorph_semiconj h hconj]
  exact coverEntropy_matrixEndomorphism hdet hpos

/-- **Variational upper bound on metric entropy** for any volume-preserving positive-cone Anosov
diffeomorphism on `UnitAddTorus (Fin 2)`. -/
theorem kolmogorovSinaiEntropy_unitAddTorusHomeomorphOfLift_le
    {F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hPos : HasPositiveDetOneJacobian F A₀ M) (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j)
    (hmp : MeasurePreserving (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1)
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2)))) :
    MeasureTheory.kolmogorovSinaiEntropy (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1)
        (volume : Measure (UnitAddTorus (Fin 2))) ≤
      ENNReal.ofReal (Real.log (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.isProbabilityMeasure_volume
  have hΛ₀_gt : 1 < perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)) :=
    (sl2_positive_eigenbasis_full hdet hpos).1
  have hle := kolmogorovSinaiEntropy_le_coverEntropy_metric
    (unitAddTorusHomeomorphOfLift F hPos.1 hPos.2.1).continuous hmp
  rw [coverEntropy_unitAddTorusHomeomorphOfLift hPos hdet hpos,
    ← coe_ofReal_log_eq_ennreal_log hΛ₀_gt] at hle
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hle

end EigenbasisAndEntropy


/-! ### 2. Hyperplane Arrangement Cell Counting in $\mathbb{R}^2$ -/

section HyperplaneCounting

private lemma card_drop_split {L : ℕ} (F : Finset (Fin (L + 1) → Bool)) :
    let drop : (Fin (L + 1) → Bool) → (Fin L → Bool) := fun σ r ↦ σ r.castSucc
    let ffalse := F.filter fun σ ↦ σ (Fin.last L) = false
    let ftrue := F.filter fun σ ↦ σ (Fin.last L) = true
    F.card = (ffalse.image drop ∪ ftrue.image drop).card +
      (ffalse.image drop ∩ ftrue.image drop).card := by
  classical
  intro drop ffalse ftrue
  have hF_eq : F.card = ffalse.card + ftrue.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := F)
      (p := fun σ ↦ σ (Fin.last L) = false)
    have hneg : F.filter (fun σ ↦ ¬ σ (Fin.last L) = false) = ftrue := by
      ext σ; rw [Finset.mem_filter, Finset.mem_filter]; cases σ (Fin.last L) <;> simp
    rw [hneg] at h1; exact h1.symm
  have hinj : ∀ b : Bool, Set.InjOn drop
      ((F.filter fun σ ↦ σ (Fin.last L) = b) : Set (Fin (L + 1) → Bool)) :=
    fun b _ h₁ _ h₂ hEq ↦ funext fun r ↦ Fin.lastCases
      (by rw [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]) (congrFun hEq) r
  rw [hF_eq, ← Finset.card_image_of_injOn (hinj false), ← Finset.card_image_of_injOn (hinj true),
    Finset.card_union_add_card_inter]

private lemma card_signPattern_1d_le :
    ∀ (L : ℕ) (a b : Fin L → ℝ) (F : Finset (Fin L → Bool)),
      (∀ σ ∈ F, ∃ t : ℝ, (fun r ↦ decide (b r ≤ a r * t)) = σ) → F.card ≤ L + 1
  | 0, _, _, F, _ => (Finset.card_le_univ F).trans_eq (by simp)
  | L + 1, a, b, F, hF => by
      classical
      let drop : (Fin (L + 1) → Bool) → (Fin L → Bool) := fun σ r ↦ σ r.castSucc
      let a' : Fin L → ℝ := fun r ↦ a r.castSucc
      let b' : Fin L → ℝ := fun r ↦ b r.castSucc
      let ffalse := F.filter fun σ ↦ σ (Fin.last L) = false
      let ftrue := F.filter fun σ ↦ σ (Fin.last L) = true
      let FL := ffalse.image drop ∪ ftrue.image drop
      let split := ffalse.image drop ∩ ftrue.image drop
      have hcard_eq : F.card = FL.card + split.card := card_drop_split F
      have hFL_wit : ∀ τ ∈ FL, ∃ t : ℝ, (fun r ↦ decide (b' r ≤ a' r * t)) = τ := fun τ hτ ↦ by
        rcases Finset.mem_union.mp hτ with h | h <;>
        · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
          obtain ⟨t, ht⟩ := hF σ (Finset.mem_filter.mp hσ).1
          exact ⟨t, by funext r; simpa [drop, a', b'] using congrFun ht r.castSucc⟩
      have hsplit_le : split.card ≤ 1 := by
        by_cases ha : a (Fin.last L) = 0
        · suffices split = ∅ by simp [this]
          refine Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ ?_
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hτ
          obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨σ₂, hσ₂, _⟩ := Finset.mem_image.mp h2
          obtain ⟨t₁, ht₁⟩ := hF σ₁ (Finset.mem_filter.mp hσ₁).1
          obtain ⟨t₂, ht₂⟩ := hF σ₂ (Finset.mem_filter.mp hσ₂).1
          have hlt1 := lt_of_not_ge (of_decide_eq_false (by
            rw [congrFun ht₁ (Fin.last L), (Finset.mem_filter.mp hσ₁).2]))
          have hge2 := of_decide_eq_true (by
            rw [congrFun ht₂ (Fin.last L), (Finset.mem_filter.mp hσ₂).2])
          rw [ha, zero_mul] at hlt1 hge2; linarith
        · let t₀ : ℝ := b (Fin.last L) / a (Fin.last L)
          refine (Finset.card_le_card
            (t := {fun r ↦ decide (b' r ≤ a' r * t₀)}) fun τ hτ ↦ ?_).trans
            (by simp)
          rw [Finset.mem_singleton]
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hτ
          obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨σ₂, hσ₂, hEq⟩ := Finset.mem_image.mp h2
          obtain ⟨t₁, ht₁⟩ := hF σ₁ (Finset.mem_filter.mp hσ₁).1
          obtain ⟨t₂, ht₂⟩ := hF σ₂ (Finset.mem_filter.mp hσ₂).1
          have hlt_last := lt_of_not_ge (of_decide_eq_false (by
            rw [congrFun ht₁ (Fin.last L), (Finset.mem_filter.mp hσ₁).2]))
          have hge_last := of_decide_eq_true (by
            rw [congrFun ht₂ (Fin.last L), (Finset.mem_filter.mp hσ₂).2])
          let den : ℝ := a (Fin.last L) * t₂ - a (Fin.last L) * t₁
          have hden : 0 < den := by dsimp only [den]; linarith
          let lam : ℝ := (b (Fin.last L) - a (Fin.last L) * t₁) / den
          have hlam_pos : 0 < lam := div_pos (by linarith) hden
          have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by dsimp only [den]; linarith)
          have ht₀_eq : t₀ = (1 - lam) * t₁ + lam * t₂ := by
            have hmul : a (Fin.last L) * ((1 - lam) * t₁ + lam * t₂) = b (Fin.last L) := by
              dsimp only [lam]
              have h1 : a (Fin.last L) * ((1 - (b (Fin.last L) - a (Fin.last L) * t₁) / den) * t₁ +
                  ((b (Fin.last L) - a (Fin.last L) * t₁) / den) * t₂) =
                  a (Fin.last L) * t₁ + (b (Fin.last L) - a (Fin.last L) * t₁) * (den / den) := by
                dsimp only [den]; ring
              rw [h1, div_self hden.ne', mul_one]; ring
            dsimp only [t₀]; rw [div_eq_iff ha]; linarith
          funext r
          have hr1 : decide (b' r ≤ a' r * t₁) = drop σ₁ r := congrFun ht₁ r.castSucc
          have hr2 : decide (b' r ≤ a' r * t₂) = drop σ₁ r := hEq ▸ congrFun ht₂ r.castSucc
          cases htr : drop σ₁ r
          · rw [htr] at hr1 hr2
            have hlt1 := lt_of_not_ge (of_decide_eq_false hr1)
            have hlt2 := lt_of_not_ge (of_decide_eq_false hr2)
            refine (decide_eq_false (not_le.mpr ?_)).symm
            rw [ht₀_eq]
            nlinarith [mul_le_mul_of_nonneg_left hlt1.le (sub_nonneg.mpr hlam1),
              mul_lt_mul_of_pos_left hlt2 hlam_pos]
          · rw [htr] at hr1 hr2
            have hge1 := of_decide_eq_true hr1; have hge2 := of_decide_eq_true hr2
            refine (decide_eq_true ?_).symm
            rw [ht₀_eq]
            nlinarith [mul_le_mul_of_nonneg_left hge1 (sub_nonneg.mpr hlam1),
              mul_le_mul_of_nonneg_left hge2 hlam_pos.le]
      have ih := card_signPattern_1d_le L a' b' FL hFL_wit
      omega

/-- Hyperplane arrangement cell bound: $L$ affine lines in $\mathbb{R}^2$ realize at most
$(L+1)^2$ sign patterns. -/
theorem card_signPattern_2d_le :
    ∀ (L : ℕ) (v : Fin L → (Fin 2 → ℝ)) (c : Fin L → ℝ) (F : Finset (Fin L → Bool)),
      (∀ σ ∈ F, ∃ y : Fin 2 → ℝ, (fun r ↦ decide (c r ≤ v r ⬝ᵥ y)) = σ) → F.card ≤ (L + 1) ^ 2
  | 0, _, _, F, _ => (Finset.card_le_univ F).trans_eq (by simp)
  | L + 1, v, c, F, hF => by
      classical
      let drop : (Fin (L + 1) → Bool) → (Fin L → Bool) := fun σ r ↦ σ r.castSucc
      let v' : Fin L → (Fin 2 → ℝ) := fun r ↦ v r.castSucc
      let c' : Fin L → ℝ := fun r ↦ c r.castSucc
      let ffalse := F.filter fun σ ↦ σ (Fin.last L) = false
      let ftrue := F.filter fun σ ↦ σ (Fin.last L) = true
      let FL := ffalse.image drop ∪ ftrue.image drop
      let split := ffalse.image drop ∩ ftrue.image drop
      have hcard_eq : F.card = FL.card + split.card := card_drop_split F
      have hFL_wit : ∀ τ ∈ FL, ∃ y : Fin 2 → ℝ, (fun r ↦ decide (c' r ≤ v' r ⬝ᵥ y)) = τ :=
        fun τ hτ ↦ by
          rcases Finset.mem_union.mp hτ with h | h <;>
          · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp h
            obtain ⟨y, hy⟩ := hF σ (Finset.mem_filter.mp hσ).1
            exact ⟨y, by funext r; simpa [drop, v', c'] using congrFun hy r.castSucc⟩
      have hsplit_le : split.card ≤ L + 1 := by
        let w : Fin 2 → ℝ := v (Fin.last L); let d : ℝ := c (Fin.last L)
        by_cases hw : w 0 = 0 ∧ w 1 = 0
        · suffices split = ∅ by simp [this]
          refine Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ ?_
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hτ
          obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨σ₂, hσ₂, _⟩ := Finset.mem_image.mp h2
          obtain ⟨y₁, hy₁⟩ := hF σ₁ (Finset.mem_filter.mp hσ₁).1
          obtain ⟨y₂, hy₂⟩ := hF σ₂ (Finset.mem_filter.mp hσ₂).1
          have hlt1 := lt_of_not_ge (of_decide_eq_false (by
            rw [congrFun hy₁ (Fin.last L), (Finset.mem_filter.mp hσ₁).2]))
          have hge2 := of_decide_eq_true (by
            rw [congrFun hy₂ (Fin.last L), (Finset.mem_filter.mp hσ₂).2])
          dsimp only [w, d] at hw
          simp only [dotProduct, Fin.sum_univ_two, hw.1, hw.2, zero_mul, add_zero] at hlt1 hge2
          linarith
        · let y₀ : Fin 2 → ℝ := fun i ↦
            if w 0 ≠ 0 then (if i = 0 then d / w 0 else 0) else (if i = 0 then 0 else d / w 1)
          let dir : Fin 2 → ℝ := fun i ↦ if i = 0 then -w 1 else w 0
          have hline : ∀ y : Fin 2 → ℝ, w ⬝ᵥ y = d → ∃ t : ℝ, y = y₀ + t • dir := fun y hy ↦ by
            simp only [dotProduct, Fin.sum_univ_two] at hy
            by_cases h0 : w 0 ≠ 0
            · refine ⟨y 1 / w 0, funext fun i ↦ ?_⟩; fin_cases i
              · simp only [Fin.zero_eta, y₀, dir, h0, ne_eq, not_false_eq_true, ↓reduceIte,
                  Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
              · simp only [Fin.mk_one, Fin.reduceEq, y₀, dir, h0, ne_eq, not_false_eq_true,
                  ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]
                exact (div_mul_cancel₀ _ h0).symm
            · push Not at h0; have h1 : w 1 ≠ 0 := fun h1 ↦ hw ⟨h0, h1⟩
              refine ⟨-(y 0 / w 1), funext fun i ↦ ?_⟩; fin_cases i
              · simp only [Fin.zero_eta, y₀, dir, h0, ne_eq, not_true_eq_false, ↓reduceIte,
                  Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add]; field_simp [h1]
              · simp only [Fin.mk_one, Fin.reduceEq, y₀, dir, h0, ne_eq, not_true_eq_false,
                  ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rw [h0, zero_mul, zero_add] at hy; field_simp [h1]; linarith
          refine card_signPattern_1d_le L (fun r ↦ v' r ⬝ᵥ dir) (fun r ↦ c' r - v' r ⬝ᵥ y₀)
            split fun τ hτ ↦ ?_
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hτ
          obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨σ₂, hσ₂, hEq⟩ := Finset.mem_image.mp h2
          obtain ⟨y₁, hy₁⟩ := hF σ₁ (Finset.mem_filter.mp hσ₁).1
          obtain ⟨y₂, hy₂⟩ := hF σ₂ (Finset.mem_filter.mp hσ₂).1
          have hlt_last := lt_of_not_ge (of_decide_eq_false (by
            rw [congrFun hy₁ (Fin.last L), (Finset.mem_filter.mp hσ₁).2]))
          have hge_last := of_decide_eq_true (by
            rw [congrFun hy₂ (Fin.last L), (Finset.mem_filter.mp hσ₂).2])
          let lam : ℝ := (d - w ⬝ᵥ y₁) / (w ⬝ᵥ y₂ - w ⬝ᵥ y₁)
          have hden : 0 < w ⬝ᵥ y₂ - w ⬝ᵥ y₁ := by linarith
          have hlam_pos : 0 < lam := div_pos (by linarith) hden
          have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
          let ym : Fin 2 → ℝ := (1 - lam) • y₁ + lam • y₂
          obtain ⟨t, ht⟩ := hline ym (by
            rw [show ym = (1 - lam) • y₁ + lam • y₂ from rfl, dotProduct_add, dotProduct_smul,
              dotProduct_smul, smul_eq_mul, smul_eq_mul]
            dsimp only [lam]; field_simp [hden.ne']; ring)
          refine ⟨t, funext fun r ↦ ?_⟩
          have hdot_eq : v' r ⬝ᵥ ym = v' r ⬝ᵥ y₀ + (v' r ⬝ᵥ dir) * t := by
            rw [ht, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
          have hr1 : decide (c' r ≤ v' r ⬝ᵥ y₁) = drop σ₁ r := congrFun hy₁ r.castSucc
          have hr2 : decide (c' r ≤ v' r ⬝ᵥ y₂) = drop σ₁ r := hEq ▸ congrFun hy₂ r.castSucc
          have hconv : v' r ⬝ᵥ ym = (1 - lam) * (v' r ⬝ᵥ y₁) + lam * (v' r ⬝ᵥ y₂) := by
            rw [show ym = (1 - lam) • y₁ + lam • y₂ from rfl, dotProduct_add, dotProduct_smul,
              dotProduct_smul, smul_eq_mul, smul_eq_mul]
          cases htr : drop σ₁ r
          · rw [htr] at hr1 hr2
            have hltm : v' r ⬝ᵥ ym < c' r := by
              rw [hconv]
              nlinarith [mul_le_mul_of_nonneg_left (lt_of_not_ge (of_decide_eq_false hr1)).le
                  (sub_nonneg.mpr hlam1),
                mul_lt_mul_of_pos_left (lt_of_not_ge (of_decide_eq_false hr2)) hlam_pos]
            exact decide_eq_false (by linarith)
          · rw [htr] at hr1 hr2
            have hgem : c' r ≤ v' r ⬝ᵥ ym := by
              rw [hconv]
              nlinarith [mul_le_mul_of_nonneg_left (of_decide_eq_true hr1) (sub_nonneg.mpr hlam1),
                mul_le_mul_of_nonneg_left (of_decide_eq_true hr2) hlam_pos.le]
            exact decide_eq_true (by linarith)
      have ih := card_signPattern_2d_le L v' c' FL hFL_wit
      have hsq : (L + 1) ^ 2 + (L + 1) ≤ (L + 1 + 1) ^ 2 := by nlinarith
      omega

end HyperplaneCounting


/-! ### 3. Shifted Grid Partitions, Two-Sided Bowen Geometry, and Entropy Splitting -/

section ShiftedGridAndBowen

/-- Lift of a determinant-one $2 \times 2$ integer matrix to `GL (Fin 2) ℤ`. -/
def gl2OfDetOne {A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A₀.det = 1) :
    GL (Fin 2) ℤ where
  val := A₀
  inv := unimodularInvMatrix A₀
  val_inv := mul_unimodularInvMatrix_of_abs_det_eq_one (abs_det_eq_one_of_det_eq_one hdet)
  inv_val := unimodularInvMatrix_mul_of_abs_det_eq_one (abs_det_eq_one_of_det_eq_one hdet)

/-- Underlying matrix of `gl2OfDetOne hdet` is `A₀`. -/
@[simp, grind =] lemma gl2OfDetOne_val {A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A₀.det = 1) :
    (gl2OfDetOne hdet : Matrix (Fin 2) (Fin 2) ℤ) = A₀ := rfl

/-- Underlying inverse matrix of `gl2OfDetOne hdet` is `unimodularInvMatrix A₀`. -/
@[simp, grind =] lemma gl2OfDetOne_inv_val {A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A₀.det = 1) :
    ((gl2OfDetOne hdet)⁻¹ : GL (Fin 2) ℤ).val = unimodularInvMatrix A₀ := rfl


/-- Shifted $N \times N$ half-open grid partition of `UnitAddTorus (Fin 2)` anchored at `w`. -/
noncomputable def shiftedGridPartition (N : ℕ) (hN : 0 < N) (w : UnitAddTorus (Fin 2)) :
    Finpartition (Set.univ : Set (UnitAddTorus (Fin 2))) := by
  classical
  have : NeZero (1 : ℝ) := ⟨one_ne_zero⟩
  let cell : Fin N × Fin N → Set (UnitAddTorus (Fin 2)) := fun ij ↦
    {z | (AddCircle.equivIco (1 : ℝ) 0 ((z - w) 0)).1 ∈
        Ico ((ij.1 : ℝ) / N) (((ij.1 : ℕ) + 1 : ℝ) / N) ∧
      (AddCircle.equivIco (1 : ℝ) 0 ((z - w) 1)).1 ∈
        Ico ((ij.2 : ℝ) / N) (((ij.2 : ℕ) + 1 : ℝ) / N)}
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcell_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N × Fin N)) cell := by
    intro ij _ kl _ hne; change Disjoint (cell ij) (cell kl); rw [Set.disjoint_left]
    intro z h1 h2
    have hcoord : ∀ {a b : Fin N} {t : ℝ},
        t ∈ Ico ((a : ℝ) / N) (((a : ℕ) + 1 : ℝ) / N) →
        t ∈ Ico ((b : ℝ) / N) (((b : ℕ) + 1 : ℝ) / N) → a = b := fun {a b t} ha hb ↦ by
      have hn1 : (a : ℕ) < (b : ℕ) + 1 := by
        exact_mod_cast (by linarith [(div_lt_div_iff_of_pos_right hN_pos).mp (ha.1.trans_lt hb.2)] :
          (a : ℝ) < (b : ℕ) + 1)
      have hn2 : (b : ℕ) < (a : ℕ) + 1 := by
        exact_mod_cast (by linarith [(div_lt_div_iff_of_pos_right hN_pos).mp (hb.1.trans_lt ha.2)] :
          (b : ℝ) < (a : ℕ) + 1)
      exact Fin.ext (by omega)
    exact hne (Prod.ext (hcoord h1.1 h2.1) (hcoord h1.2 h2.2))
  have hcell_cover : ∀ z : UnitAddTorus (Fin 2), ∃ ij : Fin N × Fin N, z ∈ cell ij := fun z ↦ by
    have hidx : ∀ t : ℝ, t ∈ Ico (0 : ℝ) 1 →
        ∃ i : Fin N, t ∈ Ico ((i : ℝ) / N) (((i : ℕ) + 1 : ℝ) / N) := fun t ht ↦
      ⟨⟨⌊t * N⌋₊, (Nat.floor_lt (mul_nonneg ht.1 hN_pos.le)).mpr
          (mul_lt_of_lt_one_left hN_pos ht.2)⟩,
        (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg ht.1 hN_pos.le)),
        (lt_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one (t * N))⟩
    obtain ⟨i, hi⟩ := hidx (AddCircle.equivIco (1 : ℝ) 0 ((z - w) 0)).1
      (by simpa using (AddCircle.equivIco (1 : ℝ) 0 ((z - w) 0)).2)
    obtain ⟨j, hj⟩ := hidx (AddCircle.equivIco (1 : ℝ) 0 ((z - w) 1)).1
      (by simpa using (AddCircle.equivIco (1 : ℝ) 0 ((z - w) 1)).2)
    exact ⟨(i, j), hi, hj⟩
  let parts : Finset (Set (UnitAddTorus (Fin 2))) := Finset.univ.image cell
  have hsupIndep : parts.SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    obtain ⟨ij, -, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨kl, -, rfl⟩ := Finset.mem_image.mp hB
    exact hcell_disj (Finset.mem_univ ij) (Finset.mem_univ kl) fun h ↦ hAB (by rw [h])
  have hsup : parts.sup id = Set.univ := by
    ext z; simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_univ, iff_true, parts]
    obtain ⟨ij, hij⟩ := hcell_cover z; exact ⟨cell ij, ⟨ij, rfl⟩, hij⟩
  exact Finpartition.ofErase parts hsupIndep hsup

/-- Measurability, cell description, and diameter bound `≤ 2 / N` for `shiftedGridPartition`. -/
theorem shiftedGridPartition_props (N : ℕ) (hN : 0 < N) (w : UnitAddTorus (Fin 2)) :
    (∀ A ∈ (shiftedGridPartition N hN w).parts, MeasurableSet A) ∧
    (∀ A ∈ (shiftedGridPartition N hN w).parts, ∃ i j : Fin N,
      A = {z : UnitAddTorus (Fin 2) |
        (AddCircle.equivIco (1 : ℝ) 0 ((z - w) 0)).1 ∈
          Ico ((i : ℝ) / N) (((i : ℕ) + 1 : ℝ) / N) ∧
        (AddCircle.equivIco (1 : ℝ) 0 ((z - w) 1)).1 ∈
          Ico ((j : ℝ) / N) (((j : ℕ) + 1 : ℝ) / N)}) ∧
    (∀ A ∈ (shiftedGridPartition N hN w).parts, ∀ z₁ ∈ A, ∀ z₂ ∈ A,
      unitAddTorusDist z₁ z₂ ≤ 2 / N) := by
  classical
  have hmem : ∀ A ∈ (shiftedGridPartition N hN w).parts, ∃ ij : Fin N × Fin N,
      A = {z : UnitAddTorus (Fin 2) |
        (AddCircle.equivIco (1 : ℝ) 0 ((z - w) 0)).1 ∈
          Ico ((ij.1 : ℝ) / N) (((ij.1 : ℕ) + 1 : ℝ) / N) ∧
        (AddCircle.equivIco (1 : ℝ) 0 ((z - w) 1)).1 ∈
          Ico ((ij.2 : ℝ) / N) (((ij.2 : ℕ) + 1 : ℝ) / N)} := fun A hA ↦ by
    obtain ⟨_, ij, -, rfl⟩ := (Finset.mem_erase.mp hA).imp_right Finset.mem_image.mp
    exact ⟨ij, rfl⟩
  refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_, fun A hA z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · obtain ⟨ij, rfl⟩ := hmem A hA
    have hm : ∀ k : Fin 2, Measurable (fun z : UnitAddTorus (Fin 2) ↦
        (AddCircle.equivIco (1 : ℝ) 0 ((z - w) k)).1) := fun k ↦
      measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp
          ((measurable_pi_apply k).comp (measurable_id.sub measurable_const)))
    exact (hm 0 measurableSet_Ico).inter (hm 1 measurableSet_Ico)
  · obtain ⟨ij, rfl⟩ := hmem A hA; exact ⟨ij.1, ij.2, rfl⟩
  · obtain ⟨ij, rfl⟩ := hmem A hA
    let r₁ : Fin 2 → ℝ := fun k ↦ (AddCircle.equivIco (1 : ℝ) 0 ((z₁ - w) k)).1
    let r₂ : Fin 2 → ℝ := fun k ↦ (AddCircle.equivIco (1 : ℝ) 0 ((z₂ - w) k)).1
    have hπ₁ : πU r₁ = z₁ - w := funext fun k ↦ AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
    have hπ₂ : πU r₂ = z₂ - w := funext fun k ↦ AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
    have hdiff_π : πU r₁ - πU r₂ = z₁ - z₂ := by rw [hπ₁, hπ₂]; abel
    have hdist_eq : unitAddTorusDist z₁ z₂ = unitAddTorusDist (πU r₁) (πU r₂) := by
      rw [unitAddTorusDist_def, unitAddTorusDist_def, dist_eq_norm, dist_eq_norm,
        ← eU_symm_sub, ← eU_symm_sub, hdiff_π]
    rw [hdist_eq]
    refine (unitAddTorusDist_coe_le_norm (WithLp.toLp 2 r₁) (WithLp.toLp 2 r₂)).trans ?_
    have hc0 : |r₁ 0 - r₂ 0| ≤ 1 / N := abs_le.mpr
      ⟨by linarith [hz₁.1.1, hz₁.1.2, hz₂.1.1, hz₂.1.2,
          show ((ij.1 : ℕ) + 1 : ℝ) / N - (ij.1 : ℝ) / N = 1 / N by ring],
       by linarith [hz₁.1.1, hz₁.1.2, hz₂.1.1, hz₂.1.2,
          show ((ij.1 : ℕ) + 1 : ℝ) / N - (ij.1 : ℝ) / N = 1 / N by ring]⟩
    have hc1 : |r₁ 1 - r₂ 1| ≤ 1 / N := abs_le.mpr
      ⟨by linarith [hz₁.2.1, hz₁.2.2, hz₂.2.1, hz₂.2.2,
          show ((ij.2 : ℕ) + 1 : ℝ) / N - (ij.2 : ℝ) / N = 1 / N by ring],
       by linarith [hz₁.2.1, hz₁.2.2, hz₂.2.1, hz₂.2.2,
          show ((ij.2 : ℕ) + 1 : ℝ) / N - (ij.2 : ℝ) / N = 1 / N by ring]⟩
    have hl1 : ‖WithLp.toLp 2 r₁ - WithLp.toLp 2 r₂‖ ≤ |r₁ 0 - r₂ 0| + |r₁ 1 - r₂ 1| := by
      have hsq : ‖WithLp.toLp 2 r₁ - WithLp.toLp 2 r₂‖ ^ 2 ≤
          (|r₁ 0 - r₂ 0| + |r₁ 1 - r₂ 1|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [abs_nonneg (r₁ 0 - r₂ 0), abs_nonneg (r₁ 1 - r₂ 1),
          sq_abs (r₁ 0 - r₂ 0), sq_abs (r₁ 1 - r₂ 1)]
      nlinarith [norm_nonneg (WithLp.toLp 2 r₁ - WithLp.toLp 2 r₂),
        abs_nonneg (r₁ 0 - r₂ 0), abs_nonneg (r₁ 1 - r₂ 1)]
    linarith [show (1 : ℝ) / N + 1 / N = 2 / N by ring]


/-- Forward iterates of `UnitAddTorus.matrixAutomorphism g` on quotient coordinates. -/
lemma matrixAutomorphism_iter_coe {g : GL (Fin 2) ℤ} (k : ℕ) (x : Fin 2 → ℝ) :
    ((UnitAddTorus.matrixAutomorphism g)^[k]) (fun i ↦ (x i : UnitAddCircle)) =
      (fun i ↦ (((g.val.map (Int.cast : ℤ → ℝ) ^ k) *ᵥ x) i : UnitAddCircle)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, UnitAddTorus.matrixAutomorphism_apply]
    change UnitAddTorus.matrixEndomorphism g.val
      (fun j ↦ (((g.val.map (Int.cast : ℤ → ℝ) ^ k) *ᵥ x) j : UnitAddCircle)) = _
    rw [UnitAddTorus.matrixEndomorphism_coe]; ext i
    have hmap : g.val.map (Int.castRingHom ℝ) = g.val.map (Int.cast : ℤ → ℝ) := rfl
    rw [hmap, pow_succ', ← Matrix.mulVec_mulVec]

/-- Backward iterates of `UnitAddTorus.matrixAutomorphism g` on quotient coordinates. -/
lemma matrixAutomorphism_symm_iter_coe {g : GL (Fin 2) ℤ} (k : ℕ) (x : Fin 2 → ℝ) :
    ((UnitAddTorus.matrixAutomorphism g).symm^[k]) (fun i ↦ (x i : UnitAddCircle)) =
      (fun i ↦
        ((((g⁻¹ : GL (Fin 2) ℤ).val.map (Int.cast : ℤ → ℝ) ^ k) *ᵥ x) i : UnitAddCircle)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, UnitAddTorus.matrixAutomorphism_symm_apply]
    change UnitAddTorus.matrixEndomorphism (g⁻¹ : GL (Fin 2) ℤ).val
      (fun j ↦ ((((g⁻¹ : GL (Fin 2) ℤ).val.map (Int.cast : ℤ → ℝ) ^ k) *ᵥ x) j : UnitAddCircle)) = _
    rw [UnitAddTorus.matrixEndomorphism_coe]; ext i
    have hmap : (g⁻¹ : GL (Fin 2) ℤ).val.map (Int.castRingHom ℝ) =
        (g⁻¹ : GL (Fin 2) ℤ).val.map (Int.cast : ℤ → ℝ) := rfl
    rw [hmap, pow_succ', ← Matrix.mulVec_mulVec]

/-- Cancellation `(e^[r]) ((e.symm^[r]) a) = a` for continuous additive equivalences. -/
lemma continuousAddEquiv_iterate_symm_cancel {α : Type*} [TopologicalSpace α] [Add α]
    (e : α ≃ₜ+ α) (r : ℕ) (a : α) :
    (e^[r]) ((e.symm^[r]) a) = a := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, e.apply_symm_apply]

/-- Cancellation `(e.symm^[r]) ((e^[r]) a) = a` for continuous additive equivalences. -/
lemma continuousAddEquiv_symm_iterate_cancel {α : Type*} [TopologicalSpace α] [Add α]
    (e : α ≃ₜ+ α) (r : ℕ) (a : α) :
    (e.symm^[r]) ((e^[r]) a) = a := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, e.symm_apply_apply]

/-- Hyperbolic contraction of two-sided Bowen balls in lifted coordinates for positive
`SL₂(ℤ)` maps. -/
theorem twoSided_bowen_diam_le
    {A₀ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A₀.det = 1) (hpos : ∀ i j, 0 < A₀ i j) :
    ∃ (δ₀ C₀ : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧ 0 < C₀ ∧
      ∀ (n : ℕ) (z y : UnitAddTorus (Fin 2)) (ε : ℝ), 0 < ε → ε ≤ δ₀ →
        (∀ j < 2 * n + 1,
          unitAddTorusDist (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet))^[j])
            (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet)).symm^[n]) y))
            (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet))^[j])
              (((UnitAddTorus.matrixAutomorphism (gl2OfDetOne hdet)).symm^[n]) z)) < ε) →
        ∃ (x_z x_y : Fin 2 → ℝ),
          (fun i ↦ (x_z i : UnitAddCircle)) = z ∧ (fun i ↦ (x_y i : UnitAddCircle)) = y ∧
          ∀ k : Fin (2 * n + 1),
            ‖WithLp.toLp 2 ((A₀.map (Int.cast : ℤ → ℝ) ^ (k : ℕ)) *ᵥ
              (((unimodularInvMatrix A₀).map (Int.cast : ℤ → ℝ) ^ n) *ᵥ (x_y - x_z)))‖ ≤
              C₀ * ε *
                ((perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))⁻¹ ^ (2 * n - (k : ℕ)) +
                  (perronEigenvalue2x2 (A₀.map (Int.cast : ℤ → ℝ)))⁻¹ ^ (k : ℕ)) := by
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := A₀.map (Int.cast : ℤ → ℝ)
  let M₀i : Matrix (Fin 2) (Fin 2) ℝ := (unimodularInvMatrix A₀).map (Int.cast : ℤ → ℝ)
  set Λ₀ : ℝ := perronEigenvalue2x2 M₀
  obtain ⟨hΛ₀_gt, vu, vs, αu, αs, Cinv, hCinv_pos, hdecomp, hα_le, hα_M_pow, hα_Mi_pow⟩ :=
    sl2_positive_eigenbasis_full hdet hpos
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  let Lmax : ℝ := ‖euclideanMatrixCLM A₀‖ + ‖euclideanMatrixCLM (unimodularInvMatrix A₀)‖ + 2
  have hLmax_pos : 0 < Lmax := by positivity
  let δ₀ : ℝ := min (1 / 8) (1 / (4 * Lmax))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le8 : δ₀ ≤ 1 / 8 := min_le_left _ _
  let Vn : ℝ := ‖WithLp.toLp 2 vu‖ + ‖WithLp.toLp 2 vs‖ + 1
  let C₀ : ℝ := Cinv * Vn
  let g := gl2OfDetOne hdet
  let S := UnitAddTorus.matrixAutomorphism g
  have hB_norm : ∀ B ∈ ({A₀, unimodularInvMatrix A₀} : Set (Matrix (Fin 2) (Fin 2) ℤ)),
      ∀ d : Fin 2 → ℝ, ‖WithLp.toLp 2 ((B.map (Int.cast : ℤ → ℝ)) *ᵥ d)‖ ≤
        Lmax * ‖WithLp.toLp 2 d‖ := by
    intro B hB d
    have h1 : WithLp.toLp 2 ((B.map (Int.cast : ℤ → ℝ)) *ᵥ d) =
        euclideanMatrixCLM B (WithLp.toLp 2 d) := rfl
    rw [h1]; refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))
    rcases hB with rfl | rfl
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (norm_nonneg _)) (by norm_num)
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (norm_nonneg _) le_rfl) (by norm_num)
  refine ⟨δ₀, C₀, hδ₀_pos, hδ₀_le8, by positivity, fun n z y ε hε hε_le hclose ↦ ?_⟩
  obtain ⟨x_z, hx_z⟩ := TauCeti.UnitAddTorus.surjective_coe (d := Fin 2) z
  have h0_lt : unitAddTorusDist y z < ε := by
    have hn := hclose n (by omega)
    rwa [continuousAddEquiv_iterate_symm_cancel S n, continuousAddEquiv_iterate_symm_cancel S n]
      at hn
  have hmem_ball : (euclideanTorusHomeomorphUnitAddTorus 2).symm y ∈
      Metric.ball (euclideanTorusMk 2 (WithLp.toLp 2 x_z)) ε := by
    rw [Metric.mem_ball, ← (show (euclideanTorusHomeomorphUnitAddTorus 2).symm z =
        euclideanTorusMk 2 (WithLp.toLp 2 x_z) by
      rw [← hx_z]; exact euclideanTorusHomeomorphUnitAddTorus_symm_coe 2 x_z)]
    exact h0_lt
  obtain ⟨v_y, hv_ball, hv_mk⟩ := (bijOn_euclideanTorusMk_ball (WithLp.toLp 2 x_z)
    (hε_le.trans (hδ₀_le8.trans (by norm_num)))).2.2 hmem_ball
  let x_y : Fin 2 → ℝ := v_y.ofLp
  have hx_y : πU x_y = y := (euclideanTorusHomeomorphUnitAddTorus 2).symm.injective (by
    change (euclideanTorusHomeomorphUnitAddTorus 2).symm (fun i ↦ (x_y i : UnitAddCircle)) = _
    rw [euclideanTorusHomeomorphUnitAddTorus_symm_coe, WithLp.toLp_ofLp]; exact hv_mk)
  let d : Fin 2 → ℝ := x_y - x_z
  have hd0 : ‖WithLp.toLp 2 d‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm, d, x_y] using hv_ball
  have htrack : ∀ (B : Matrix (Fin 2) (Fin 2) ℝ)
      (Tmap : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)),
      (∀ d', ‖WithLp.toLp 2 (B *ᵥ d')‖ ≤ Lmax * ‖WithLp.toLp 2 d'‖) →
      (∀ m x, (Tmap^[m]) (πU x) = πU ((B ^ m) *ᵥ x)) →
      (∀ m ≤ n, unitAddTorusDist ((Tmap^[m]) y) ((Tmap^[m]) z) < ε) →
      ∀ m ≤ n, ‖WithLp.toLp 2 ((B ^ m) *ᵥ d)‖ < ε :=
    fun B Tmap hBn hTπ hTdist m ↦ by
      induction m with
      | zero => intro _; simpa using hd0
      | succ m ih =>
        intro hm
        have hstep_norm : ‖WithLp.toLp 2 ((B ^ (m + 1)) *ᵥ d)‖ < 1 / 2 := by
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          calc ‖WithLp.toLp 2 (B *ᵥ ((B ^ m) *ᵥ d))‖
              ≤ Lmax * ‖WithLp.toLp 2 ((B ^ m) *ᵥ d)‖ := hBn _
            _ < Lmax * ε := mul_lt_mul_of_pos_left (ih (Nat.le_of_succ_le hm)) hLmax_pos
            _ ≤ Lmax * (1 / (4 * Lmax)) :=
                mul_le_mul_of_nonneg_left (hε_le.trans (min_le_right _ _)) hLmax_pos.le
            _ = 1 / 4 := by field_simp [hLmax_pos.ne']
            _ < 1 / 2 := by norm_num
        have hdt := hTdist (m + 1) hm
        change unitAddTorusDist ((Tmap^[m + 1]) y) ((Tmap^[m + 1]) z) < ε at hdt
        have hx_z' : πU x_z = z := hx_z
        rw [← hx_y, ← hx_z', hTπ, hTπ] at hdt
        have hsub_lp : WithLp.toLp 2 ((B ^ (m + 1)) *ᵥ x_y) -
            WithLp.toLp 2 ((B ^ (m + 1)) *ᵥ x_z) = WithLp.toLp 2 ((B ^ (m + 1)) *ᵥ d) := by
          ext i; simp [d, Matrix.mulVec_sub]
        have heq := unitAddTorusDist_coe_eq_of_dist_le
          (u := WithLp.toLp 2 ((B ^ (m + 1)) *ᵥ x_y))
          (v := WithLp.toLp 2 ((B ^ (m + 1)) *ᵥ x_z))
          (by rw [dist_eq_norm, hsub_lp]; exact hstep_norm.le)
        change unitAddTorusDist (fun i ↦ (((B ^ (m + 1)) *ᵥ x_y) i : UnitAddCircle))
          (fun i ↦ (((B ^ (m + 1)) *ᵥ x_z) i : UnitAddCircle)) < ε at hdt
        rwa [heq, dist_eq_norm, hsub_lp] at hdt
  have hfwd : ∀ m ≤ n, ‖WithLp.toLp 2 ((M₀ ^ m) *ᵥ d)‖ < ε :=
    htrack M₀ S (hB_norm A₀ (Or.inl rfl)) (matrixAutomorphism_iter_coe (g := g)) fun m hm ↦ by
      have h := hclose (n + m) (by omega)
      have hsh : ∀ a, (S^[n + m]) ((S.symm^[n]) a) = (S^[m]) a := fun a ↦ by
        rw [add_comm, Function.iterate_add_apply, continuousAddEquiv_iterate_symm_cancel S n]
      rwa [hsh y, hsh z] at h
  have hbwd : ∀ m ≤ n, ‖WithLp.toLp 2 ((M₀i ^ m) *ᵥ d)‖ < ε :=
    htrack M₀i S.symm (hB_norm (unimodularInvMatrix A₀) (Or.inr rfl))
      (matrixAutomorphism_symm_iter_coe (g := g)) fun m hm ↦ by
      have h := hclose (n - m) (by omega)
      have hsh : ∀ a, (S^[n - m]) ((S.symm^[n]) a) = (S.symm^[m]) a := fun a ↦ by
        have h1 : (S.symm^[n]) a = (S.symm^[n - m]) ((S.symm^[m]) a) := by
          rw [← Function.iterate_add_apply, show n - m + m = n by omega]
        rw [h1, continuousAddEquiv_iterate_symm_cancel S (n - m)]
      rwa [hsh y, hsh z] at h
  have hαu_bd : |αu d| ≤ Cinv * ε * Λ₀⁻¹ ^ n := by
    have h1 := (hα_le ((M₀ ^ n) *ᵥ d)).1.trans
      (mul_le_mul_of_nonneg_left (hfwd n le_rfl).le hCinv_pos.le)
    rw [(hα_M_pow n d).1, _root_.abs_mul, abs_of_pos (pow_pos hΛ₀_pos n)] at h1
    calc |αu d| = (Λ₀ ^ n * |αu d|) * Λ₀⁻¹ ^ n := by
          rw [inv_pow]; field_simp [(pow_pos hΛ₀_pos n).ne']
      _ ≤ (Cinv * ε) * Λ₀⁻¹ ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hαs_bd : |αs d| ≤ Cinv * ε * Λ₀⁻¹ ^ n := by
    have h1 := (hα_le ((M₀i ^ n) *ᵥ d)).2.trans
      (mul_le_mul_of_nonneg_left (hbwd n le_rfl).le hCinv_pos.le)
    rw [(hα_Mi_pow n d).2, _root_.abs_mul, abs_of_pos (pow_pos hΛ₀_pos n)] at h1
    calc |αs d| = (Λ₀ ^ n * |αs d|) * Λ₀⁻¹ ^ n := by
          rw [inv_pow]; field_simp [(pow_pos hΛ₀_pos n).ne']
      _ ≤ (Cinv * ε) * Λ₀⁻¹ ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
  refine ⟨x_z, x_y, hx_z, hx_y, fun k ↦ ?_⟩
  let wk : Fin 2 → ℝ := (M₀ ^ (k : ℕ)) *ᵥ ((M₀i ^ n) *ᵥ d)
  have hwk_u_bd : |αu wk| ≤ Cinv * ε * Λ₀⁻¹ ^ (2 * n - (k : ℕ)) := by
    dsimp only [wk]; rw [(hα_M_pow k _).1, (hα_Mi_pow n d).1, _root_.abs_mul, _root_.abs_mul,
      abs_of_pos (pow_pos hΛ₀_pos _), abs_of_pos (pow_pos (inv_pos.mpr hΛ₀_pos) _)]
    have hpow_eq : Λ₀ ^ (k : ℕ) * (Λ₀⁻¹ ^ n * Λ₀⁻¹ ^ n) = Λ₀⁻¹ ^ (2 * n - (k : ℕ)) := by
      rw [← pow_add, show n + n = (k : ℕ) + (2 * n - (k : ℕ)) by omega, pow_add, ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hΛ₀_pos.ne', one_pow, one_mul]
    calc Λ₀ ^ (k : ℕ) * (Λ₀⁻¹ ^ n * |αu d|)
        ≤ Λ₀ ^ (k : ℕ) * (Λ₀⁻¹ ^ n * (Cinv * ε * Λ₀⁻¹ ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hαu_bd (by positivity))
            (by positivity)
      _ = Cinv * ε * (Λ₀ ^ (k : ℕ) * (Λ₀⁻¹ ^ n * Λ₀⁻¹ ^ n)) := by ring
      _ = Cinv * ε * Λ₀⁻¹ ^ (2 * n - (k : ℕ)) := by rw [hpow_eq]
  have hwk_s_bd : |αs wk| ≤ Cinv * ε * Λ₀⁻¹ ^ (k : ℕ) := by
    dsimp only [wk]; rw [(hα_M_pow k _).2, (hα_Mi_pow n d).2, _root_.abs_mul, _root_.abs_mul,
      abs_of_pos (pow_pos (inv_pos.mpr hΛ₀_pos) _), abs_of_pos (pow_pos hΛ₀_pos _)]
    calc Λ₀⁻¹ ^ (k : ℕ) * (Λ₀ ^ n * |αs d|)
        ≤ Λ₀⁻¹ ^ (k : ℕ) * (Λ₀ ^ n * (Cinv * ε * Λ₀⁻¹ ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hαs_bd (by positivity))
            (by positivity)
      _ = Cinv * ε * Λ₀⁻¹ ^ (k : ℕ) * (Λ₀ ^ n * Λ₀⁻¹ ^ n) := by ring
      _ = Cinv * ε * Λ₀⁻¹ ^ (k : ℕ) := by
          rw [← mul_pow, mul_inv_cancel₀ hΛ₀_pos.ne', one_pow, mul_one]
  rw [show WithLp.toLp 2 wk = αu wk • WithLp.toLp 2 vu + αs wk • WithLp.toLp 2 vs by
    ext i; exact congrFun (hdecomp wk) i]
  calc ‖αu wk • WithLp.toLp 2 vu + αs wk • WithLp.toLp 2 vs‖
      ≤ ‖αu wk • WithLp.toLp 2 vu‖ + ‖αs wk • WithLp.toLp 2 vs‖ := norm_add_le _ _
    _ = |αu wk| * ‖WithLp.toLp 2 vu‖ + |αs wk| * ‖WithLp.toLp 2 vs‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (Cinv * ε * Λ₀⁻¹ ^ (2 * n - (k : ℕ))) * Vn + (Cinv * ε * Λ₀⁻¹ ^ (k : ℕ)) * Vn :=
        add_le_add (mul_le_mul hwk_u_bd
            (by dsimp only [Vn]; linarith [norm_nonneg (WithLp.toLp 2 vs)])
            (norm_nonneg _) (by positivity))
          (mul_le_mul hwk_s_bd (by dsimp only [Vn]; linarith [norm_nonneg (WithLp.toLp 2 vu)])
            (norm_nonneg _) (by positivity))
    _ = C₀ * ε * (Λ₀⁻¹ ^ (2 * n - (k : ℕ)) + Λ₀⁻¹ ^ (k : ℕ)) := by dsimp only [C₀]; ring


/-- Jensen splitting inequality for partition entropy across a subcollection `G ⊆ P.parts`. -/
theorem jensen_split_partitionEntropy {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (G : Finset (Set X)) (hG : G ⊆ P.parts) (hG_ne : 1 ≤ G.card)
    (hGc_ne : 1 ≤ (P.parts \ G).card) :
    let p := ∑ E ∈ G, ν.real E
    MeasureTheory.partitionEntropy ν P ≤
      p * Real.log G.card + (1 - p) * Real.log (P.parts \ G).card + Real.log 2 := by
  classical
  intro p
  have hsum1 : ∑ E ∈ P.parts, ν.real E = 1 := by
    have hunion : (⋃ E ∈ P.parts, E) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
    have h1 := measureReal_biUnion_finset (μ := ν) (s := P.parts) (f := id)
      (fun _ h₁ _ h₂ hne ↦ P.disjoint h₁ h₂ hne) hP
    simp only [id_eq] at h1; rw [← h1, hunion, probReal_univ]
  have hsum_split : ∑ E ∈ P.parts \ G, ν.real E + p = 1 := by
    dsimp only [p]; rw [Finset.sum_sdiff hG, hsum1]
  have hp_nn : 0 ≤ p := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hq_eq : ∑ E ∈ P.parts \ G, ν.real E = 1 - p := by linarith
  have hq_nn : 0 ≤ 1 - p := by rw [← hq_eq]; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hsub_jensen : ∀ (S : Finset (Set X)) (hS : 1 ≤ S.card),
      ∑ E ∈ S, Real.negMulLog (ν.real E) ≤
        (∑ E ∈ S, ν.real E) * Real.log S.card + Real.negMulLog (∑ E ∈ S, ν.real E) := by
    intro S hS
    set s := ∑ E ∈ S, ν.real E
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ ↦ (S.card : ℝ)⁻¹)
      (p := fun E ↦ ν.real E) (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
      (fun E _ ↦ Set.mem_Ici.mpr measureReal_nonneg)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hcard_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul
    have hstep : (S.card : ℝ) * Real.negMulLog ((S.card : ℝ)⁻¹ * s) =
        s * Real.log S.card + Real.negMulLog s := by
      rcases hs_nn.eq_or_lt with hs0 | hs_pos
      · rw [← hs0]; simp
      · rw [Real.negMulLog, Real.negMulLog, Real.log_mul (inv_pos.mpr hcard_pos).ne' hs_pos.ne',
          Real.log_inv]
        field_simp [hcard_pos.ne']; ring
    linarith
  have hbin : Real.negMulLog p + Real.negMulLog (1 - p) ≤ Real.log 2 := by
    have hj := Real.concaveOn_negMulLog.le_map_sum (t := ({0, 1} : Finset (Fin 2)))
      (w := fun _ ↦ (1 / 2 : ℝ)) (p := fun i ↦ if i = 0 then p else 1 - p)
      (fun _ _ ↦ by norm_num)
      (by rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; norm_num)
      (fun i _ ↦ by fin_cases i <;> [exact Set.mem_Ici.mpr hp_nn; exact Set.mem_Ici.mpr hq_nn])
    simp only [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul] at hj
    rw [show (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = (2 : ℝ)⁻¹ by ring,
      Real.negMulLog, Real.negMulLog, Real.negMulLog, Real.log_inv] at hj
    simp only [Real.negMulLog]
    linarith
  rw [MeasureTheory.partitionEntropy_def, ← Finset.sum_sdiff hG]
  have h1 := hsub_jensen G hG_ne
  have h2 := hsub_jensen (P.parts \ G) hGc_ne
  rw [hq_eq] at h2
  linarith


private lemma badSet_eq_preimage (N : ℕ) (hN : 0 < N) (i : Fin 2) (c r : ℝ) :
    {w : UnitAddTorus (Fin 2) |
      ∃ y : ℝ, |y - c| ≤ r ∧
        ∃ k : ℤ, ((y : UnitAddCircle) - w i) = (((k : ℝ) / N : ℝ) : UnitAddCircle)} =
      (fun w : UnitAddTorus (Fin 2) ↦ w i) ⁻¹'
        (((↑) : ℝ → UnitAddCircle) ''
          (⋃ m : Fin N, Icc (c - (m : ℝ) / N - r) (c - (m : ℝ) / N + r))) := by
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ext w; simp only [Set.mem_ofPred_eq, mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨y, hy, k, hk⟩
    have hwi : w i = ((y - (k : ℝ) / N : ℝ) : UnitAddCircle) := by
      have h1 : w i = (y : UnitAddCircle) - (((k : ℝ) / N : ℝ) : UnitAddCircle) := by
        rw [← hk]; abel
      exact h1
    have hN_z : (0 : ℤ) < N := Int.natCast_pos.mpr hN
    let mNat : ℕ := (k % (N : ℤ)).toNat
    have hm_lt : mNat < N := by
      have := Int.emod_nonneg k hN_z.ne'; have := Int.emod_lt_of_pos k hN_z; omega
    let m : Fin N := ⟨mNat, hm_lt⟩
    let q : ℤ := k / (N : ℤ)
    have hdiv : (k : ℤ) = (mNat : ℤ) + (N : ℤ) * q := by
      have h1 := Int.emod_add_mul_ediv k (N : ℤ)
      have h2 : (mNat : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hN_z.ne')
      linarith
    have hkq : (k : ℝ) / N = (m : ℝ) / N + (q : ℝ) := by
      have hdivR : (k : ℝ) = (m : ℝ) + (N : ℝ) * (q : ℝ) := by exact_mod_cast hdiv
      rw [hdivR]; field_simp [hN_rpos.ne']
    have hwi2 : w i = ((y - (m : ℝ) / N : ℝ) : UnitAddCircle) := by
      rw [hwi, hkq, show y - ((m : ℝ) / N + (q : ℝ)) = (y - (m : ℝ) / N) - (q : ℝ) by ring,
        QuotientAddGroup.mk_sub]
      have hq0 : ((q : ℝ) : UnitAddCircle) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]; exact ⟨q, by simp⟩
      rw [hq0, sub_zero]
    have ⟨h1, h2⟩ := abs_le.mp hy
    exact ⟨y - (m : ℝ) / N, ⟨m, by linarith, by linarith⟩, hwi2.symm⟩
  · rintro ⟨t, ⟨m, ht1, ht2⟩, htw⟩
    refine ⟨t + (m : ℝ) / N, abs_le.mpr ⟨by linarith, by linarith⟩, (m : ℤ), ?_⟩
    rw [← htw, QuotientAddGroup.mk_add, add_sub_cancel_left, Int.cast_natCast]

/-- Haar volume upper bound `≤ 2 * N * r` for shifts `w` hitting a grid line within radius `r`. -/
theorem volume_shift_hits_grid_le (N : ℕ) (hN : 0 < N) (i : Fin 2) (c r : ℝ) (hr : 0 ≤ r) :
    MeasurableSet {w : UnitAddTorus (Fin 2) |
      ∃ y : ℝ, |y - c| ≤ r ∧
        ∃ k : ℤ, ((y : UnitAddCircle) - w i) = (((k : ℝ) / N : ℝ) : UnitAddCircle)} ∧
    (volume {w : UnitAddTorus (Fin 2) |
      ∃ y : ℝ, |y - c| ≤ r ∧
        ∃ k : ℤ, ((y : UnitAddCircle) - w i) = (((k : ℝ) / N : ℝ) : UnitAddCircle)}).toReal ≤
      2 * (N : ℝ) * r := by
  let I : Set UnitAddCircle :=
    ((↑) : ℝ → UnitAddCircle) '' (⋃ m : Fin N, Icc (c - (m : ℝ) / N - r) (c - (m : ℝ) / N + r))
  have hI_meas : MeasurableSet I := by
    rw [show I = ⋃ m : Fin N, ((↑) : ℝ → UnitAddCircle) ''
      Icc (c - (m : ℝ) / N - r) (c - (m : ℝ) / N + r) from Set.image_iUnion]
    exact MeasurableSet.iUnion fun _ ↦
      (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
  rw [badSet_eq_preimage N hN i c r]
  refine ⟨hI_meas.preimage (measurable_pi_apply i), ?_⟩
  have hpre_vol : (volume : Measure (UnitAddTorus (Fin 2)))
      ((fun w : UnitAddTorus (Fin 2) ↦ w i) ⁻¹' I) = AddCircle.haarAddCircle I := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ AddCircle.haarAddCircle) i)
      |>.measure_preimage hI_meas.nullMeasurableSet
  have hterm : ∀ m : Fin N,
      AddCircle.haarAddCircle (((↑) : ℝ → UnitAddCircle) ''
        Icc (c - (m : ℝ) / N - r) (c - (m : ℝ) / N + r)) ≤ ENNReal.ofReal (2 * r) := fun m ↦ by
    let a := c - (m : ℝ) / N - r
    rw [show c - (m : ℝ) / N + r = a + 2 * r by dsimp only [a]; ring]
    by_cases hlt1 : 2 * r < 1
    · have hmeas_img : MeasurableSet (((↑) : ℝ → UnitAddCircle) '' Icc a (a + 2 * r)) :=
        (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet
      have hproj := AddCircle.add_projection_respects_measure (T := (1 : ℝ))
        (a - (1 - 2 * r) / 2) hmeas_img
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hproj
      rw [hproj]
      have hsub : ((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Icc a (a + 2 * r)) ∩
          Ioc (a - (1 - 2 * r) / 2) (a - (1 - 2 * r) / 2 + 1) ⊆ Icc a (a + 2 * r) := by
        rintro x ⟨⟨y, hy, hyx⟩, hxI⟩
        have hdiff : ((x - y : ℝ) : UnitAddCircle) = 0 := by
          rw [QuotientAddGroup.mk_sub, hyx, sub_self]
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hdiff
        obtain ⟨z, hz⟩ := hdiff; simp only [zsmul_eq_mul, mul_one] at hz
        have hlt : |(z : ℝ)| < 1 := by
          rw [hz, abs_lt]; constructor <;> linarith [hy.1, hy.2, hxI.1, hxI.2]
        have hz0 : z = 0 := by
          have ⟨h2, h3⟩ := abs_lt.mp (by exact_mod_cast hlt : |z| < 1); omega
        rw [hz0, Int.cast_zero, eq_comm, sub_eq_zero] at hz; rwa [hz]
      exact (measure_mono hsub).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
    · calc AddCircle.haarAddCircle _ ≤ AddCircle.haarAddCircle Set.univ :=
            measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ ≤ ENNReal.ofReal (2 * r) := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hI_vol : AddCircle.haarAddCircle I ≤ ENNReal.ofReal (2 * (N : ℝ) * r) := by
    rw [show I = ⋃ m : Fin N, ((↑) : ℝ → UnitAddCircle) ''
      Icc (c - (m : ℝ) / N - r) (c - (m : ℝ) / N + r) from Set.image_iUnion]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc ∑ m : Fin N, AddCircle.haarAddCircle _
        ≤ ∑ _m : Fin N, ENNReal.ofReal (2 * r) := Finset.sum_le_sum fun m _ ↦ hterm m
      _ = ENNReal.ofReal (2 * (N : ℝ) * r) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1; ring
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpre_vol.le.trans hI_vol)
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal


private lemma negMulLog_sub_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    Real.negMulLog x - Real.negMulLog (x + y) ≤ y := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.negMulLog_zero, zero_add, zero_sub, neg_le]
    exact (neg_nonpos.mpr hy).trans (Real.negMulLog_nonneg hy (by linarith))
  · have hpos : 0 < x + y := by linarith
    have hmul : x * Real.log ((x + y) / x) ≤ y :=
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpos hxpos))
        hxpos.le).trans_eq (by field_simp [hxpos.ne']; ring)
    rw [show Real.negMulLog x - Real.negMulLog (x + y) =
      x * Real.log ((x + y) / x) + y * Real.log (x + y) by
        rw [Real.negMulLog, Real.negMulLog, Real.log_div hpos.ne' hxpos.ne']; ring]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hy (Real.log_nonpos hpos.le hxy)]

/-- Conditional entropy bound between two bipartitions via symmetric difference. -/
lemma condPartitionEntropy_bipartition_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {B A : Set X}
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    MeasureTheory.condPartitionEntropy μ (Finpartition.bipartition B) (Finpartition.bipartition A) ≤
      μ.real (B ∆ A) + Real.negMulLog (μ.real (A \ B)) + Real.negMulLog (μ.real (B \ A)) := by
  classical
  let f (E : Set X) := Real.negMulLog (μ.real E)
  have hnn (E : Set X) : 0 ≤ f E := Real.negMulLog_nonneg measureReal_nonneg
    ((measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ)
  have hins (C : Set X) (s : Finset (Set X)) : ∑ E ∈ insert C s, f E ≤ f C + ∑ E ∈ s, f E := by
    by_cases h : C ∈ s
    · rw [Finset.insert_eq_of_mem h]; exact le_add_of_nonneg_left (hnn C)
    · rw [Finset.sum_insert h]
  have hne : A ≠ Aᶜ := fun h ↦ one_ne_zero ((measure_univ (μ := μ)).symm.trans (by
    have h1 : A = ∅ := Set.subset_empty_iff.mp fun x hx ↦ (h ▸ hx) hx
    rw [show (Set.univ : Set X) = ∅ by rw [← Set.union_compl_self A, ← h, Set.union_self, h1],
      measure_empty]))
  have hpartA : MeasureTheory.partitionEntropy μ (Finpartition.bipartition A) = f A + f Aᶜ := by
    rw [MeasureTheory.partitionEntropy_def, Finpartition.parts_bipartition, Set.bot_eq_empty]
    by_cases h : (∅ : Set X) ∈ ({A, Aᶜ} : Finset (Set X))
    · have h0 : f ∅ = 0 := by simp [f]
      rw [← zero_add (∑ E ∈ _, f E), ← h0, Finset.add_sum_erase {A, Aᶜ} f h, Finset.sum_pair hne]
    · rw [Finset.erase_eq_of_notMem h, Finset.sum_pair hne]
  have hsub : (Finpartition.bipartition B ⊓ Finpartition.bipartition A).parts ⊆
      {B ∩ A, B \ A, A \ B, Bᶜ ∩ Aᶜ} := fun E hE ↦ by
    simp only [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image, Finset.mem_product,
      Finpartition.parts_bipartition, Finset.mem_insert, Finset.mem_singleton, Prod.exists] at hE
    rcases hE.2 with ⟨_, _, ⟨⟨_, rfl | rfl⟩, ⟨_, rfl | rfl⟩⟩, rfl⟩ <;>
      simp [Set.sdiff_eq, Set.inter_comm]
  have hinf_le : MeasureTheory.partitionEntropy μ
      (Finpartition.bipartition B ⊓ Finpartition.bipartition A) ≤
      f (B ∩ A) + f (B \ A) + f (A \ B) + f (Bᶜ ∩ Aᶜ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun E _ _ ↦ hnn E).trans (by
      linarith [hins (B ∩ A) {B \ A, A \ B, Bᶜ ∩ Aᶜ}, hins (B \ A) {A \ B, Bᶜ ∩ Aᶜ},
        hins (A \ B) {Bᶜ ∩ Aᶜ}, (Finset.sum_singleton f (Bᶜ ∩ Aᶜ)).le])
  have hstep {E F G : Set X} (h : μ.real E + μ.real F = μ.real G) : f E - f G ≤ μ.real F := by
    dsimp only [f]; rw [← h]
    exact negMulLog_sub_add_le measureReal_nonneg measureReal_nonneg
      (h.le.trans ((measureReal_mono (Set.subset_univ G)).trans_eq probReal_univ))
  have h1 := hstep (E := B ∩ A) (F := A \ B) (G := A)
    (by rw [Set.inter_comm, measureReal_inter_add_sdiff hB (s := A)])
  have h2 := hstep (E := Bᶜ ∩ Aᶜ) (F := B \ A) (G := Aᶜ)
    (by rw [show Bᶜ ∩ Aᶜ = Aᶜ \ B by ext; simp [and_comm],
      show B \ A = Aᶜ ∩ B by ext; simp [and_comm], add_comm,
      measureReal_inter_add_sdiff hB (s := Aᶜ)])
  have hsymm : μ.real (B \ A) + μ.real (A \ B) = μ.real (B ∆ A) := by
    rw [symmDiff_def, measureReal_union (μ := μ) disjoint_sdiff_sdiff (hA.diff hB)]
  rw [MeasureTheory.condPartitionEntropy_def, hpartA]; linarith

/-- Subadditivity of conditional partition entropy over bipartitions of `R.parts`. -/
lemma condPartitionEntropy_le_sum_bipartition {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {R Q : Finpartition (Set.univ : Set X)}
    (hR : ∀ B ∈ R.parts, MeasurableSet B) (hQ : ∀ C ∈ Q.parts, MeasurableSet C) :
    MeasureTheory.condPartitionEntropy μ R Q ≤
      ∑ B ∈ R.parts, MeasureTheory.condPartitionEntropy μ (Finpartition.bipartition B) Q := by
  classical
  have hmb {B E : Set X} (hB : MeasurableSet B) (hE : E ∈ (Finpartition.bipartition B).parts) :
      MeasurableSet E := by
    rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hE
    rcases hE.2 with rfl | rfl <;> [exact hB; exact hB.compl]
  have hinf : ∀ S : Finset (Set X), (∀ B ∈ S, MeasurableSet B) →
      (∀ E ∈ (S.inf Finpartition.bipartition).parts, MeasurableSet E) ∧
        MeasureTheory.condPartitionEntropy μ (S.inf Finpartition.bipartition) Q ≤
          ∑ B ∈ S, MeasureTheory.condPartitionEntropy μ (Finpartition.bipartition B) Q := fun S ↦ by
    induction S using Finset.induction with
    | empty => exact fun _ ↦ ⟨fun _ hE ↦
        Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hE) ▸ .univ,
        by simp [MeasureTheory.condPartitionEntropy_eq_zero_of_le μ le_top]⟩
    | @insert B S hBS ih =>
      intro hS; obtain ⟨hmS, hleS⟩ := ih fun D hD ↦ hS D (Finset.mem_insert_of_mem hD)
      have hmB : ∀ E ∈ (Finpartition.bipartition B).parts, MeasurableSet E := fun _ ↦
        hmb (hS B (Finset.mem_insert_self B S))
      rw [Finset.inf_insert, Finset.sum_insert hBS]
      exact ⟨fun _ ↦ Finpartition.measurableSet_of_mem_inf hmB hmS,
        (MeasureTheory.condPartitionEntropy_inf_le_add hmB hmS hQ).trans (add_le_add_right hleS _)⟩
  have hle_R : R.parts.inf Finpartition.bipartition ≤ R := fun C hC ↦ by
    obtain ⟨x, hxC⟩ := Set.nonempty_iff_ne_empty.mpr
      (Set.bot_eq_empty ▸ (R.parts.inf Finpartition.bipartition).ne_bot hC)
    have hsup : (⋃ B ∈ R.parts, B) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
    obtain ⟨B, hBR, hxB⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    obtain ⟨E, hE, hCE⟩ := (Finset.inf_le (f := Finpartition.bipartition) hBR) hC
    rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hE
    rcases hE.2 with hEB | hEB
    · exact ⟨B, hBR, hEB ▸ hCE⟩
    · exact ((hEB ▸ hCE) hxC hxB).elim
  obtain ⟨hmR, hleR⟩ := hinf R.parts hR
  exact (sub_le_sub_right (MeasureTheory.partitionEntropy_anti
    (fun _ ↦ Finpartition.measurableSet_of_mem_inf hmR hQ) (inf_le_inf_right Q hle_R)) _).trans hleR

/-- Any set measurable in `generateFrom P.parts` induces a bipartition coarsening `P`. -/
lemma le_bipartition_of_measurable_generateFrom {X : Type*}
    {P : Finpartition (Set.univ : Set X)} {A : Set X}
    (hA : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set X))] A) :
    P ≤ Finpartition.bipartition A := by
  classical
  rw [← Finpartition.comap_indexedPartition_index_top] at hA; obtain ⟨S, -, rfl⟩ := hA
  intro C hC
  have hidx (x : X) (hx : x ∈ C) : P.indexedPartition.index x = ⟨C, hC⟩ :=
    P.indexedPartition.mem_iff_index_eq.mp hx
  by_cases hmem : (⟨C, hC⟩ : P.parts) ∈ S
  · have hsub : C ⊆ P.indexedPartition.index ⁻¹' S := fun x hx ↦ by simpa [hidx x hx] using hmem
    exact ⟨_, Finpartition.mem_bipartition_of_ne_bot (ne_bot_of_le_ne_bot (P.ne_bot hC) hsub), hsub⟩
  · have hsub : C ⊆ (P.indexedPartition.index ⁻¹' S)ᶜ := fun x hx ↦ by simpa [hidx x hx] using hmem
    exact ⟨_, Finpartition.parts_bipartition (P.indexedPartition.index ⁻¹' S) ▸ Finset.mem_erase.mpr
      ⟨ne_bot_of_le_ne_bot (P.ne_bot hC) hsub,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hsub⟩


end ShiftedGridAndBowen

end Dynamics
