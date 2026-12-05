module

public import PaperLib.Analysis.Gabor.Multidim.Basic
public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt

import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Phase Space, Symplectic Form, and Time-Frequency Translations

Foundational geometry and translation actions on phase space
$\mathbb{R}^d \times \mathbb{R}^d \cong \mathbb{R}^{d+d}$ for the Weyl transform:

1. Coordinate identification `phaseJoin`, `phaseFst`, `phaseSnd`, inner-product and norm splittings,
   measure preservation, the symplectic rotation `sympRot`, and the standard symplectic form
   `sympForm`.
2. Projective time-frequency shifts `timeFreqShift`, strong continuity at `0`, continuity, the
   short-time Fourier transform `stft`, and unitary operator translations `opTranslate` on
   `HilbertSchmidtOp ℂ (L2d d) (L2d d)`.
3. Phase-space $L^2$ translations `phaseTranslate`.

## Main declarations

- Phase space & symplectic structure (`PaperLib.WeylTransform`): `phaseJoin`, `phaseFst`,
  `phaseSnd`, `phaseFst_phaseJoin`, `phaseSnd_phaseJoin`, `phaseJoin_phaseFst_phaseSnd`,
  `phaseJoin_inner`, `phaseJoin_norm_sq`, `measurePreserving_phaseJoin`,
  `measurePreserving_phaseJoin_symm`, `sympRot`, `sympRot_sympRot`, `sympRot_symm`,
  `inner_sympRot_left`, `sympForm`, `sympForm_eq`.
- Time-frequency shifts & operator translations (`PaperLib.WeylTransform`): `L2d`, `L2Phase`,
  `timeFreqShift`, `timeFreqShift_zero`, `timeFreqShift_add`, `timeFreqShift_symm`,
  `timeFreqShift_adjoint`, `norm_exp_phase`, `norm_sq_L2_eq_integral`, `tendsto_euclidModulateLp`,
  `tendsto_timeFreqShift`, `continuous_timeFreqShift`, `stft`, `opTranslate`,
  `toContinuousLinearMap_opTranslate`, `opTranslate_zero`, `opTranslate_add`,
  `opTranslate_symm`, `opTranslate_rankOne`, `tendsto_opTranslate`.
- Phase-space translations (`PaperLib.WeylTransform`): `phaseTranslate`, `coeFn_phaseTranslate`,
  `phaseTranslate_zero`, `phaseTranslate_add`, `phaseTranslate_symm`, `tendsto_phaseTranslate`.

## References

- G. B. Folland, *Harmonic Analysis in Phase Space*, Princeton Univ. Press, 1989.
  DOI: 10.1515/9781400882427.
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001.
  DOI: 10.1007/978-1-4612-0003-1.
- M. A. de Gosson, *Symplectic Methods in Harmonic Analysis and in Mathematical Physics*,
  Springer, 2011. DOI: 10.1007/978-3-7643-9992-4.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace PaperLib.WeylTransform

/-! ### 1. Phase space and standard symplectic form -/

section PhaseSpace

/-- Canonical identification of `ℝ^d × ℝ^d` with `EuclideanSpace ℝ (Fin (d + d))` via
`finSumFinEquiv`. -/
def phaseJoin (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d + d)) :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d) (m := d)).symm

/-- First `ℝ^d` coordinate (position) of a phase-space vector `z ∈ ℝ^{d + d}`. -/
def phaseFst {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin d) :=
  ((phaseJoin d).symm z).1

/-- Second `ℝ^d` coordinate (frequency) of a phase-space vector `z ∈ ℝ^{d + d}`. -/
def phaseSnd {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin d) :=
  ((phaseJoin d).symm z).2

theorem phaseFst_def {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseFst z = ((phaseJoin d).symm z).1 := by rfl

theorem phaseSnd_def {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseSnd z = ((phaseJoin d).symm z).2 := by rfl

@[simp, grind =] theorem phaseFst_phaseJoin {d : ℕ} (x ω : EuclideanSpace ℝ (Fin d)) :
    phaseFst (phaseJoin d (x, ω)) = x := by simp [phaseFst_def]

@[simp, grind =] theorem phaseSnd_phaseJoin {d : ℕ} (x ω : EuclideanSpace ℝ (Fin d)) :
    phaseSnd (phaseJoin d (x, ω)) = ω := by simp [phaseSnd_def]

@[simp, grind =] theorem phaseJoin_phaseFst_phaseSnd {d : ℕ}
    (z : EuclideanSpace ℝ (Fin (d + d))) : phaseJoin d (phaseFst z, phaseSnd z) = z := by
  simp [phaseFst_def, phaseSnd_def]

theorem phaseJoin_apply_inl {d : ℕ} (x ω : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    phaseJoin d (x, ω) (finSumFinEquiv (.inl i)) = x i := by
  have h := congrArg (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 i)
    ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d) (m := d)).apply_symm_apply (x, ω))
  simp [phaseJoin, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd] at h ⊢

theorem phaseJoin_apply_inr {d : ℕ} (x ω : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    phaseJoin d (x, ω) (finSumFinEquiv (.inr i)) = ω i := by
  have h := congrArg (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 i)
    ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d) (m := d)).apply_symm_apply (x, ω))
  have hcoord : ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d) (m := d))
      (phaseJoin d (x, ω))).2 i = phaseJoin d (x, ω) (finSumFinEquiv (.inr i)) := by
    simp [EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]
  exact hcoord.symm.trans h

@[simp] theorem phaseFst_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    phaseFst z i = z (finSumFinEquiv (.inl i)) := by
  conv_rhs => rw [← phaseJoin_phaseFst_phaseSnd z, phaseJoin_apply_inl]

@[simp] theorem phaseSnd_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    phaseSnd z i = z (finSumFinEquiv (.inr i)) := by
  conv_rhs => rw [← phaseJoin_phaseFst_phaseSnd z, phaseJoin_apply_inr]

@[simp] theorem phaseFst_zero (d : ℕ) :
    phaseFst (0 : EuclideanSpace ℝ (Fin (d + d))) = 0 := by simp [phaseFst_def]

@[simp] theorem phaseSnd_zero (d : ℕ) :
    phaseSnd (0 : EuclideanSpace ℝ (Fin (d + d))) = 0 := by simp [phaseSnd_def]

@[simp] theorem phaseFst_add {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    phaseFst (z + w) = phaseFst z + phaseFst w := by simp [phaseFst_def]

@[simp] theorem phaseSnd_add {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    phaseSnd (z + w) = phaseSnd z + phaseSnd w := by simp [phaseSnd_def]

@[simp] theorem phaseFst_sub {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    phaseFst (z - w) = phaseFst z - phaseFst w := by simp [phaseFst_def]

@[simp] theorem phaseSnd_sub {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    phaseSnd (z - w) = phaseSnd z - phaseSnd w := by simp [phaseSnd_def]

@[simp] theorem phaseFst_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseFst (-z) = -phaseFst z := by simp [phaseFst_def]

@[simp] theorem phaseSnd_neg {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseSnd (-z) = -phaseSnd z := by simp [phaseSnd_def]

@[simp] theorem phaseFst_smul {d : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseFst (c • z) = c • phaseFst z := by simp [phaseFst_def]

@[simp] theorem phaseSnd_smul {d : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseSnd (c • z) = c • phaseSnd z := by simp [phaseSnd_def]

@[simp] theorem phaseJoin_zero (d : ℕ) : phaseJoin d (0, 0) = 0 := (phaseJoin d).map_zero

@[simp] theorem phaseJoin_add {d : ℕ} (x₁ ω₁ x₂ ω₂ : EuclideanSpace ℝ (Fin d)) :
    phaseJoin d (x₁ + x₂, ω₁ + ω₂) = phaseJoin d (x₁, ω₁) + phaseJoin d (x₂, ω₂) := by
  simpa using (phaseJoin d).map_add (x₁, ω₁) (x₂, ω₂)

@[simp] theorem phaseJoin_sub {d : ℕ} (x₁ ω₁ x₂ ω₂ : EuclideanSpace ℝ (Fin d)) :
    phaseJoin d (x₁ - x₂, ω₁ - ω₂) = phaseJoin d (x₁, ω₁) - phaseJoin d (x₂, ω₂) := by
  simpa using (phaseJoin d).map_sub (x₁, ω₁) (x₂, ω₂)

@[simp] theorem phaseJoin_neg {d : ℕ} (x ω : EuclideanSpace ℝ (Fin d)) :
    phaseJoin d (-x, -ω) = -phaseJoin d (x, ω) := by
  simpa using (phaseJoin d).map_neg (x, ω)

@[simp] theorem phaseJoin_smul {d : ℕ} (c : ℝ) (x ω : EuclideanSpace ℝ (Fin d)) :
    phaseJoin d (c • x, c • ω) = c • phaseJoin d (x, ω) := by
  simpa using (phaseJoin d).map_smul c (x, ω)

@[fun_prop] theorem continuous_phaseFst (d : ℕ) : Continuous (phaseFst (d := d)) :=
  continuous_fst.comp (phaseJoin d).symm.continuous

@[fun_prop] theorem continuous_phaseSnd (d : ℕ) : Continuous (phaseSnd (d := d)) :=
  continuous_snd.comp (phaseJoin d).symm.continuous

@[fun_prop] theorem measurable_phaseFst (d : ℕ) : Measurable (phaseFst (d := d)) :=
  (continuous_phaseFst d).measurable

@[fun_prop] theorem measurable_phaseSnd (d : ℕ) : Measurable (phaseSnd (d := d)) :=
  (continuous_phaseSnd d).measurable

/-- Inner product on `EuclideanSpace ℝ (Fin (d + d))` splits across `phaseJoin`. -/
theorem phaseJoin_inner {d : ℕ} (x₁ ω₁ x₂ ω₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪phaseJoin d (x₁, ω₁), phaseJoin d (x₂, ω₂)⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪ω₁, ω₂⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  rw [← Fintype.sum_equiv (finSumFinEquiv (m := d) (n := d))
    (fun s ↦ (phaseJoin d (x₂, ω₂)) (finSumFinEquiv s) *
      (phaseJoin d (x₁, ω₁)) (finSumFinEquiv s))
    (fun k ↦ (phaseJoin d (x₂, ω₂)) k * (phaseJoin d (x₁, ω₁)) k) (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [phaseJoin_apply_inl, phaseJoin_apply_inl]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [phaseJoin_apply_inr, phaseJoin_apply_inr]

/-- Inner product of two phase-space vectors in terms of `phaseFst` and `phaseSnd`. -/
theorem inner_eq_inner_phaseFst_add_phaseSnd {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    ⟪z, w⟫_ℝ = ⟪phaseFst z, phaseFst w⟫_ℝ + ⟪phaseSnd z, phaseSnd w⟫_ℝ := by
  conv_lhs => rw [← phaseJoin_phaseFst_phaseSnd z, ← phaseJoin_phaseFst_phaseSnd w]
  exact phaseJoin_inner _ _ _ _

/-- Squared Euclidean norm on phase space splits as `‖x‖^2 + ‖ω‖^2`. -/
theorem phaseJoin_norm_sq {d : ℕ} (x ω : EuclideanSpace ℝ (Fin d)) :
    ‖phaseJoin d (x, ω)‖ ^ 2 = ‖x‖ ^ 2 + ‖ω‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, phaseJoin_inner]

/-- Squared Euclidean norm of a phase-space vector in terms of `phaseFst` and `phaseSnd`. -/
theorem norm_sq_eq_norm_sq_phaseFst_add_phaseSnd {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    ‖z‖ ^ 2 = ‖phaseFst z‖ ^ 2 + ‖phaseSnd z‖ ^ 2 := by
  conv_lhs => rw [← phaseJoin_phaseFst_phaseSnd z]
  exact phaseJoin_norm_sq _ _

/-- `phaseJoin d` preserves Lebesgue measure from `volume.prod volume` to `volume`. -/
theorem measurePreserving_phaseJoin (d : ℕ) :
    MeasurePreserving (phaseJoin d) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (volume.prod volume) volume :=
    WithLp.volume_preserving_toLp _ _
  have h2 : MeasurePreserving
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin d ⊕ Fin d ↦ ℝ)).symm volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have h3 : MeasurePreserving (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finSumFinEquiv (m := d) (n := d)).symm).symm volume volume :=
    LinearIsometryEquiv.measurePreserving _
  exact (h3.comp (h2.comp h1)).congr (phaseJoin d).continuous.measurable (.of_forall fun _ ↦ rfl)

/-- `(phaseJoin d).symm` preserves Lebesgue measure from `volume` to `volume.prod volume`. -/
theorem measurePreserving_phaseJoin_symm (d : ℕ) :
    MeasurePreserving (phaseJoin d).symm volume (volume.prod volume) :=
  (measurePreserving_phaseJoin d).symm (phaseJoin d).toHomeomorph.toMeasurableEquiv

/-- Symplectic rotation `J(x, ω) = (ω, -x)` as a linear isometry equivalence on phase space. -/
def sympRot (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + d)) where
  toLinearEquiv :=
    { toFun z := phaseJoin d (phaseSnd z, -phaseFst z)
      invFun z := phaseJoin d (-phaseSnd z, phaseFst z)
      map_add' z w := by
        simp only [phaseSnd_add, phaseFst_add, neg_add_rev]
        rw [show -phaseFst w + -phaseFst z = -phaseFst z + -phaseFst w by abel, ← phaseJoin_add]
      map_smul' c z := by
        simp only [RingHom.id_apply, phaseSnd_smul, phaseFst_smul, ← smul_neg, ← phaseJoin_smul]
      left_inv z := by simp
      right_inv z := by simp }
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖phaseJoin d (phaseSnd z, -phaseFst z)‖ ^ 2 = ‖z‖ ^ 2
    rw [phaseJoin_norm_sq, norm_neg, norm_sq_eq_norm_sq_phaseFst_add_phaseSnd, add_comm]

theorem sympRot_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    sympRot d z = phaseJoin d (phaseSnd z, -phaseFst z) := by rfl

@[simp] theorem phaseFst_sympRot {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseFst (sympRot d z) = phaseSnd z := by simp [sympRot_apply]

@[simp] theorem phaseSnd_sympRot {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    phaseSnd (sympRot d z) = -phaseFst z := by simp [sympRot_apply]

@[simp] theorem sympRot_sympRot {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    sympRot d (sympRot d z) = -z := by
  rw [sympRot_apply, phaseFst_sympRot, phaseSnd_sympRot]
  calc phaseJoin d (-phaseFst z, -phaseSnd z)
      = -phaseJoin d (phaseFst z, phaseSnd z) := phaseJoin_neg _ _
    _ = -z := by rw [phaseJoin_phaseFst_phaseSnd]

@[simp] theorem sympRot_symm {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    (sympRot d).symm z = -sympRot d z := by
  apply (sympRot d).injective; simp [map_neg]

/-- Skew-symmetry of the symplectic rotation: `⟪J z, w⟫ = -⟪z, J w⟫`. -/
theorem inner_sympRot_left {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    ⟪sympRot d z, w⟫_ℝ = -⟪z, sympRot d w⟫_ℝ := by
  rw [inner_eq_inner_phaseFst_add_phaseSnd, inner_eq_inner_phaseFst_add_phaseSnd z (sympRot d w)]
  simp only [phaseFst_sympRot, phaseSnd_sympRot, inner_neg_left, inner_neg_right]
  ring

/-- Standard symplectic form `σ(z, w) = ⟪J z, w⟫ = ⟪ω, x'⟫ - ⟪x, ω'⟫` on phase space. -/
def sympForm {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) : ℝ := ⟪sympRot d z, w⟫_ℝ

theorem sympForm_def {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm z w = ⟪sympRot d z, w⟫_ℝ := by rfl

/-- Explicit coordinate formula `σ(z, w) = ⟪phaseSnd z, phaseFst w⟫ - ⟪phaseFst z, phaseSnd w⟫`. -/
theorem sympForm_eq {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm z w = ⟪phaseSnd z, phaseFst w⟫_ℝ - ⟪phaseFst z, phaseSnd w⟫_ℝ := by
  rw [sympForm_def, inner_eq_inner_phaseFst_add_phaseSnd, phaseFst_sympRot, phaseSnd_sympRot,
    inner_neg_left, sub_eq_add_neg]

@[simp] theorem sympForm_phaseJoin {d : ℕ} (x₁ ω₁ x₂ ω₂ : EuclideanSpace ℝ (Fin d)) :
    sympForm (phaseJoin d (x₁, ω₁)) (phaseJoin d (x₂, ω₂)) = ⟪ω₁, x₂⟫_ℝ - ⟪x₁, ω₂⟫_ℝ := by
  simp [sympForm_eq]

@[simp] theorem sympForm_self {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm z z = 0 := by rw [sympForm_eq, real_inner_comm (phaseSnd z), sub_self]

theorem sympForm_skew {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm z w = -sympForm w z := by
  rw [sympForm_def, sympForm_def, inner_sympRot_left, real_inner_comm]

@[simp] theorem sympForm_zero_left {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm 0 w = 0 := by simp [sympForm_def]

@[simp] theorem sympForm_zero_right {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm z 0 = 0 := by simp [sympForm_def]

theorem sympForm_add_left {d : ℕ} (z₁ z₂ w : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm (z₁ + z₂) w = sympForm z₁ w + sympForm z₂ w := by simp [sympForm_def, inner_add_left]

theorem sympForm_add_right {d : ℕ} (z w₁ w₂ : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm z (w₁ + w₂) = sympForm z w₁ + sympForm z w₂ := by simp [sympForm_def, inner_add_right]

theorem sympForm_sub_left {d : ℕ} (z₁ z₂ w : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm (z₁ - z₂) w = sympForm z₁ w - sympForm z₂ w := by simp [sympForm_def, inner_sub_left]

theorem sympForm_sub_right {d : ℕ} (z w₁ w₂ : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm z (w₁ - w₂) = sympForm z w₁ - sympForm z w₂ := by simp [sympForm_def, inner_sub_right]

@[simp] theorem sympForm_neg_left {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm (-z) w = -sympForm z w := by simp [sympForm_def]

@[simp] theorem sympForm_neg_right {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm z (-w) = -sympForm z w := by simp [sympForm_def]

@[simp] theorem sympForm_smul_left {d : ℕ} (c : ℝ) (z w : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm (c • z) w = c * sympForm z w := by simp [sympForm_def, real_inner_smul_left]

@[simp] theorem sympForm_smul_right {d : ℕ} (c : ℝ) (z w : EuclideanSpace ℝ (Fin (d + d))) :
    sympForm z (c • w) = c * sympForm z w := by simp [sympForm_def, real_inner_smul_right]

end PhaseSpace

/-! ### 2. Time-frequency shifts, STFT, and operator translations -/

section TimeFreqAndOpTranslate

/-- The Hilbert space `L²(ℝ^d, ℂ)`. -/
abbrev L2d (d : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- The phase-space Hilbert space `L²(ℝ^{d + d}, ℂ)`. -/
abbrev L2Phase (d : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (d + d))))

/-- Unitary time-frequency shift `π(z) = M_{phaseSnd z} T_{phaseFst z}` on `L²(ℝ^d, ℂ)`. -/
def timeFreqShift {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) : L2d d ≃ₗᵢ[ℂ] L2d d :=
  Gabor.euclidTimeFreqShiftLp (phaseFst z) (phaseSnd z)

theorem timeFreqShift_def {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    timeFreqShift z = Gabor.euclidTimeFreqShiftLp (phaseFst z) (phaseSnd z) := by rfl

/-- Almost-everywhere evaluation formula for `timeFreqShift z`. -/
theorem coeFn_timeFreqShift {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) (φ : L2d d) :
    (⇑(timeFreqShift z φ) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      Gabor.euclidTimeFreqShiftFun (phaseFst z) (phaseSnd z) φ := by
  rw [timeFreqShift_def]
  exact Gabor.coeFn_euclidTimeFreqShiftLp (phaseFst z) (phaseSnd z) φ

@[simp] theorem timeFreqShift_zero {d : ℕ} (φ : L2d d) :
    timeFreqShift (0 : EuclideanSpace ℝ (Fin (d + d))) φ = φ := by
  rw [timeFreqShift_def, phaseFst_zero, phaseSnd_zero, Gabor.euclidTimeFreqShiftLp_zero_zero]

@[simp] theorem timeFreqShift_symm_zero {d : ℕ} (φ : L2d d) :
    (timeFreqShift (0 : EuclideanSpace ℝ (Fin (d + d)))).symm φ = φ :=
  (timeFreqShift 0).symm_apply_eq.mpr (timeFreqShift_zero φ).symm

/-- Projective composition law for time-frequency shifts:
`π(z) (π(w) φ) = exp(-2πi ⟪phaseFst z, phaseSnd w⟫) • π(z + w) φ`. -/
theorem timeFreqShift_add {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d))) (φ : L2d d) :
    timeFreqShift z (timeFreqShift w φ) =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪phaseFst z, phaseSnd w⟫_ℝ : ℂ))) •
        timeFreqShift (z + w) φ := by
  simp only [timeFreqShift_def, Gabor.euclidTimeFreqShiftLp_apply, phaseFst_add, phaseSnd_add]
  rw [Gabor.euclidTranslateLp_add, Gabor.euclidModulateLp_add,
    Gabor.euclidTranslateLp_euclidModulateLp_comm, Gabor.euclidTimeFreqShiftLp_apply, map_smul,
    real_inner_comm (phaseFst z) (phaseSnd w)]

/-- Inverse / adjoint formula for time-frequency shifts:
`π(z)⁻¹ φ = exp(-2πi ⟪phaseFst z, phaseSnd z⟫) • π(-z) φ`. -/
theorem timeFreqShift_symm {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) (φ : L2d d) :
    (timeFreqShift z).symm φ =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪phaseFst z, phaseSnd z⟫_ℝ : ℂ))) •
        timeFreqShift (-z) φ := by
  apply (timeFreqShift z).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, timeFreqShift_add, add_neg_cancel,
    timeFreqShift_zero, smul_smul, ← Complex.exp_add]
  simp [inner_neg_right]

/-- Hilbert-space adjoint of `timeFreqShift z` as a continuous linear map. -/
theorem timeFreqShift_adjoint {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    ContinuousLinearMap.adjoint (timeFreqShift z : L2d d →L[ℂ] L2d d) =
      ((timeFreqShift z).symm : L2d d →L[ℂ] L2d d) :=
  (timeFreqShift z).adjoint_eq_symm

/-- Unit-modulus identity for the plane-wave phase factor `exp(2πi ⟪s, x⟫)`. -/
theorem norm_exp_phase {d : ℕ} (s x : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (⟪s, x⟫_ℝ : ℂ) =
    ((2 * Real.pi * ⟪s, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Squared `L²` norm expressed as the integral of the squared pointwise norm. -/
theorem norm_sq_L2_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(⇑f : α → ℂ) x‖ ^ 2 ∂μ := by
  have hre := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := f) (g := f))
  rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at hre
  simpa only [inner_self_eq_norm_sq, RCLike.ofReal_re] using hre

/-- Strong continuity of `Gabor.euclidModulateLp` at `0`: `M_s φ → φ` as `s → 0`. -/
theorem tendsto_euclidModulateLp {d : ℕ} (φ : L2d d) :
    Tendsto (fun s : EuclideanSpace ℝ (Fin d) ↦ Gabor.euclidModulateLp s φ) (𝓝 0) (𝓝 φ) := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ := ⇑φ
  have hlim : Tendsto (fun s : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : EuclideanSpace ℝ (Fin d),
        ‖(Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) - 1) * g x‖ ^ 2 ∂volume)
      (𝓝 0) (𝓝 0) := by
    have hzero : ∫ x : EuclideanSpace ℝ (Fin d),
        ‖(Complex.exp (2 * Real.pi * Complex.I *
          (⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫_ℝ : ℂ)) - 1) * g x‖ ^ 2 ∂volume = 0 := by simp
    rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 4 * ‖g x‖ ^ 2)
      (Eventually.of_forall fun s ↦ (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) - 1).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable φ)).norm.pow 2))
      (Eventually.of_forall fun s ↦ .of_forall fun x ↦ by
        have h2 : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [norm_exp_phase, norm_one]; norm_num)
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [h2, norm_nonneg (Complex.exp
          (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) - 1)]) (sq_nonneg _))
      ((Lp.memLp φ).norm.integrable_sq.const_mul 4)
      (.of_forall fun x ↦ by
        have hcont : Continuous fun s : EuclideanSpace ℝ (Fin d) ↦
            ‖(Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) - 1) * g x‖ ^ 2 := by
          fun_prop
        simpa using hcont.tendsto 0)
  have hnorm : ∀ s, ‖Gabor.euclidModulateLp s φ - φ‖ =
      Real.sqrt (∫ x : EuclideanSpace ℝ (Fin d),
        ‖(Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) - 1) * g x‖ ^ 2 ∂volume) := by
    intro s
    have hsq : ‖Gabor.euclidModulateLp s φ - φ‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin d),
          ‖(Complex.exp (2 * Real.pi * Complex.I * (⟪s, x⟫_ℝ : ℂ)) - 1) * g x‖ ^ 2 ∂volume := by
      rw [norm_sq_L2_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Gabor.euclidModulateLp s φ) φ,
        Gabor.coeFn_euclidModulateLp s φ] with x hx hm
      rw [hx, Pi.sub_apply, hm, Gabor.euclidModulateFun_apply]; congr 2; dsimp only [g]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [hnorm]
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlim

/-- Strong continuity of time-frequency shifts at `0`: `π(h) φ → φ` as `h → 0`. -/
theorem tendsto_timeFreqShift {d : ℕ} (φ : L2d d) :
    Tendsto (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦ timeFreqShift h φ) (𝓝 0) (𝓝 φ) := by
  have h1 : Tendsto (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦
      Gabor.euclidTranslateLp (phaseFst h) φ) (𝓝 0) (𝓝 φ) :=
    (Gabor.tendsto_euclidTranslateLp φ).comp (by
      simpa only [phaseFst_zero] using (continuous_phaseFst d).tendsto 0)
  have h2 : Tendsto (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦
      Gabor.euclidModulateLp (phaseSnd h) φ) (𝓝 0) (𝓝 φ) :=
    (tendsto_euclidModulateLp φ).comp (by
      simpa only [phaseSnd_zero] using (continuous_phaseSnd d).tendsto 0)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun h ↦
      ‖Gabor.euclidTranslateLp (phaseFst h) φ - φ‖ +
        ‖Gabor.euclidModulateLp (phaseSnd h) φ - φ‖)
      (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) ?_)
  · rw [timeFreqShift_def, Gabor.euclidTimeFreqShiftLp_apply]
    calc ‖Gabor.euclidModulateLp (phaseSnd h) (Gabor.euclidTranslateLp (phaseFst h) φ) - φ‖
        ≤ ‖Gabor.euclidModulateLp (phaseSnd h) (Gabor.euclidTranslateLp (phaseFst h) φ - φ)‖ +
            ‖Gabor.euclidModulateLp (phaseSnd h) φ - φ‖ := by
          simpa [map_sub] using norm_add_le
            (Gabor.euclidModulateLp (phaseSnd h) (Gabor.euclidTranslateLp (phaseFst h) φ) -
              Gabor.euclidModulateLp (phaseSnd h) φ)
            (Gabor.euclidModulateLp (phaseSnd h) φ - φ)
      _ = ‖Gabor.euclidTranslateLp (phaseFst h) φ - φ‖ +
            ‖Gabor.euclidModulateLp (phaseSnd h) φ - φ‖ := by
          rw [(Gabor.euclidModulateLp (phaseSnd h)).norm_map]
  · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h1).add
      (tendsto_iff_norm_sub_tendsto_zero.mp h2)

/-- Continuity of `z ↦ π(z) φ` on phase space. -/
@[fun_prop] theorem continuous_timeFreqShift {d : ℕ} (φ : L2d d) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (d + d)) ↦ timeFreqShift z φ) := by
  rw [continuous_iff_continuousAt]; intro z₀
  rw [ContinuousAt, ← map_add_left_nhds_zero z₀, tendsto_map'_iff]
  have hexp : Tendsto (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪phaseFst z₀, phaseSnd h⟫_ℝ : ℂ))) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪phaseFst z₀, phaseSnd h⟫_ℝ : ℂ))) := by fun_prop
    simpa using hc.tendsto 0
  have hshift := ((timeFreqShift z₀).continuous.tendsto _).comp (tendsto_timeFreqShift φ)
  have hprod : Tendsto (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪phaseFst z₀, phaseSnd h⟫_ℝ : ℂ)) •
        timeFreqShift z₀ (timeFreqShift h φ)) (𝓝 0) (𝓝 (timeFreqShift z₀ φ)) := by
    simpa using hexp.smul hshift
  refine hprod.congr fun h ↦ ?_
  dsimp only [Function.comp_apply]
  rw [timeFreqShift_add, smul_smul, ← Complex.exp_add]
  simp

/-- Short-time Fourier transform (Gabor transform) `V_ψ φ(z) = ⟪π(z) ψ, φ⟫` on phase space. -/
def stft {d : ℕ} (ψ φ : L2d d) (z : EuclideanSpace ℝ (Fin (d + d))) : ℂ :=
  ⟪timeFreqShift z ψ, φ⟫_ℂ

theorem stft_def {d : ℕ} (ψ φ : L2d d) (z : EuclideanSpace ℝ (Fin (d + d))) :
    stft ψ φ z = ⟪timeFreqShift z ψ, φ⟫_ℂ := by rfl

theorem norm_stft_le {d : ℕ} (ψ φ : L2d d) (z : EuclideanSpace ℝ (Fin (d + d))) :
    ‖stft ψ φ z‖ ≤ ‖ψ‖ * ‖φ‖ := by
  simpa [stft_def, (timeFreqShift z).norm_map] using norm_inner_le_norm (timeFreqShift z ψ) φ

@[fun_prop] theorem continuous_stft {d : ℕ} (ψ φ : L2d d) : Continuous (stft ψ φ) := by
  change Continuous (fun z ↦ ⟪timeFreqShift z ψ, φ⟫_ℂ); fun_prop

/-- Translation of a Hilbert–Schmidt operator by `z` in phase space:
`α_z(T) = π(z) ∘L T ∘L π(z)^*`. -/
def opTranslate {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) ≃ₗᵢ[ℂ]
      TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) where
  toLinearEquiv :=
    { toFun T :=
        TauCeti.HilbertSchmidtOp.postComp (timeFreqShift z : L2d d →L[ℂ] L2d d)
          (TauCeti.HilbertSchmidtOp.preComp ((timeFreqShift z).symm : L2d d →L[ℂ] L2d d) T)
      invFun T :=
        TauCeti.HilbertSchmidtOp.postComp ((timeFreqShift z).symm : L2d d →L[ℂ] L2d d)
          (TauCeti.HilbertSchmidtOp.preComp (timeFreqShift z : L2d d →L[ℂ] L2d d) T)
      map_add' _ _ := by simp
      map_smul' _ _ := by simp
      left_inv T := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun _ ↦ by simp)
      right_inv T := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun _ ↦ by simp) }
  norm_map' T := by
    change ‖TauCeti.HilbertSchmidtOp.postComp (timeFreqShift z : L2d d →L[ℂ] L2d d)
      (TauCeti.HilbertSchmidtOp.preComp ((timeFreqShift z).symm : L2d d →L[ℂ] L2d d) T)‖ = ‖T‖
    rw [TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_preComp]
    exact ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp_coisometry
      (timeFreqShift z : L2d d →L[ℂ] L2d d) (fun x ↦ (timeFreqShift z).norm_map x)
      T.toContinuousLinearMap ((timeFreqShift z).symm : L2d d →L[ℂ] L2d d)
      (fun x ↦ by
        rw [LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm]
        exact (timeFreqShift z).norm_map x)

@[simp] theorem toContinuousLinearMap_opTranslate {d : ℕ}
    (z : EuclideanSpace ℝ (Fin (d + d))) (T : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)) :
    (opTranslate z T).toContinuousLinearMap =
      (timeFreqShift z : L2d d →L[ℂ] L2d d) ∘L T.toContinuousLinearMap ∘L
        ((timeFreqShift z).symm : L2d d →L[ℂ] L2d d) := by rfl

@[simp] theorem opTranslate_zero {d : ℕ}
    (T : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)) :
    opTranslate (0 : EuclideanSpace ℝ (Fin (d + d))) T = T := by
  refine TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp [toContinuousLinearMap_opTranslate]

/-- Group action law `α_{z + w}(T) = α_z(α_w(T))` (phase cocycles cancel under conjugation). -/
theorem opTranslate_add {d : ℕ} (z w : EuclideanSpace ℝ (Fin (d + d)))
    (T : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)) :
    opTranslate (z + w) T = opTranslate z (opTranslate w T) := by
  let c : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (⟪phaseFst z, phaseSnd w⟫_ℝ : ℂ)))
  have hc_mul : c * starRingEnd ℂ c = 1 := by
    have hnorm : ‖c‖ = 1 := by
      dsimp only [c]
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * (⟪phaseFst z, phaseSnd w⟫_ℝ : ℂ)) =
        ((-(2 * Real.pi * ⟪phaseFst z, phaseSnd w⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hcomp : (timeFreqShift z : L2d d →L[ℂ] L2d d) ∘L (timeFreqShift w : L2d d →L[ℂ] L2d d) =
      c • (timeFreqShift (z + w) : L2d d →L[ℂ] L2d d) :=
    ContinuousLinearMap.ext fun x ↦ timeFreqShift_add z w x
  have hadj : ((timeFreqShift w).symm : L2d d →L[ℂ] L2d d) ∘L
      ((timeFreqShift z).symm : L2d d →L[ℂ] L2d d) =
      starRingEnd ℂ c • ((timeFreqShift (z + w)).symm : L2d d →L[ℂ] L2d d) := by
    simpa only [ContinuousLinearMap.adjoint_comp, map_smulₛₗ,
      LinearIsometryEquiv.adjoint_eq_symm] using congrArg ContinuousLinearMap.adjoint hcomp
  refine TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun x ↦ ?_)
  simp only [toContinuousLinearMap_opTranslate, ContinuousLinearMap.comp_apply]
  have hr : ((timeFreqShift w).symm : L2d d →L[ℂ] L2d d)
      (((timeFreqShift z).symm : L2d d →L[ℂ] L2d d) x) =
      starRingEnd ℂ c • ((timeFreqShift (z + w)).symm : L2d d →L[ℂ] L2d d) x :=
    DFunLike.congr_fun hadj x
  have hl : ∀ y : L2d d, (timeFreqShift z : L2d d →L[ℂ] L2d d)
      ((timeFreqShift w : L2d d →L[ℂ] L2d d) y) =
      c • (timeFreqShift (z + w) : L2d d →L[ℂ] L2d d) y :=
    fun y ↦ DFunLike.congr_fun hcomp y
  rw [hr, map_smul, map_smul, map_smul, hl, smul_smul, mul_comm, hc_mul, one_smul]

@[simp] theorem opTranslate_symm {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    (opTranslate (d := d) z).symm = opTranslate (-z) :=
  LinearIsometryEquiv.ext fun T ↦ (opTranslate z).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← opTranslate_add, add_neg_cancel, opTranslate_zero])

@[simp] theorem opTranslate_rankOne {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) (y x : L2d d) :
    opTranslate z (TauCeti.HilbertSchmidtOp.rankOne y x) =
      TauCeti.HilbertSchmidtOp.rankOne (timeFreqShift z y) (timeFreqShift z x) := by
  refine TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.ext fun u ↦ ?_)
  simp [toContinuousLinearMap_opTranslate, LinearIsometryEquiv.inner_map_eq_flip]

private lemma tendsto_opTranslate_rankOne {d : ℕ} (y x : L2d d) :
    Tendsto (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦
      opTranslate h (TauCeti.HilbertSchmidtOp.rankOne y x))
      (𝓝 0) (𝓝 (TauCeti.HilbertSchmidtOp.rankOne y x)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun h ↦
      ‖timeFreqShift h y - y‖ * ‖x‖ + ‖y‖ * ‖timeFreqShift h x - x‖)
      (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) ?_)
  · rw [opTranslate_rankOne]
    have hsplit : TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (timeFreqShift h y)
          (timeFreqShift h x) -
        TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) y x =
        TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (timeFreqShift h y - y) (timeFreqShift h x) +
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) y (timeFreqShift h x - x) := by
      rw [TauCeti.HilbertSchmidtOp.rankOne_sub_left (𝕜 := ℂ),
        TauCeti.HilbertSchmidtOp.rankOne_sub_right (𝕜 := ℂ)]
      abel
    rw [hsplit]
    calc ‖TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (timeFreqShift h y - y) (timeFreqShift h x) +
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) y (timeFreqShift h x - x)‖
        ≤ ‖TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (timeFreqShift h y - y)
            (timeFreqShift h x)‖ +
          ‖TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) y (timeFreqShift h x - x)‖ := norm_add_le _ _
      _ = ‖timeFreqShift h y - y‖ * ‖x‖ + ‖y‖ * ‖timeFreqShift h x - x‖ := by
          rw [TauCeti.HilbertSchmidtOp.norm_rankOne (𝕜 := ℂ),
            TauCeti.HilbertSchmidtOp.norm_rankOne (𝕜 := ℂ), (timeFreqShift h).norm_map]
  · simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_timeFreqShift y)).mul_const ‖x‖).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_timeFreqShift x)).const_mul ‖y‖)

private lemma tendsto_opTranslate_mem_span {d : ℕ}
    {S : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)}
    (hS : S ∈ Submodule.span ℂ
      {A : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d) |
        ∃ y x, A = TauCeti.HilbertSchmidtOp.rankOne y x}) :
    Tendsto (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦ opTranslate h S) (𝓝 0) (𝓝 S) := by
  induction hS using Submodule.span_induction with
  | mem _ hA => rcases hA with ⟨y, x, rfl⟩; exact tendsto_opTranslate_rankOne y x
  | zero =>
    exact (tendsto_const_nhds (x := (0 : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)))).congr
      fun h ↦ ((opTranslate h).map_zero).symm
  | add _ _ _ _ h1 h2 => exact (h1.add h2).congr fun h ↦ ((opTranslate h).map_add _ _).symm
  | smul c _ _ h1 =>
    exact (tendsto_const_nhds.smul h1).congr fun h ↦ ((opTranslate h).map_smul c _).symm

/-- Strong continuity of operator translations at `0`: `α_h(T) → T` as `h → 0`. -/
theorem tendsto_opTranslate {d : ℕ} (T : TauCeti.HilbertSchmidtOp ℂ (L2d d) (L2d d)) :
    Tendsto (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦ opTranslate h T) (𝓝 0) (𝓝 T) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨S, hS_dist, hS_mem⟩ := Metric.dense_iff.mp
    (TauCeti.HilbertSchmidtOp.dense_span_rankOne (𝕜 := ℂ) (E := L2d d) (F := L2d d))
    T (ε / 3) (by positivity)
  have hloc := Metric.tendsto_nhds.mp (tendsto_opTranslate_mem_span hS_mem) (ε / 3) (by positivity)
  filter_upwards [hloc] with h hh
  calc dist (opTranslate h T) T
      ≤ dist (opTranslate h T) (opTranslate h S) + dist (opTranslate h S) S + dist S T :=
        dist_triangle4 _ _ _ _
    _ = dist T S + dist (opTranslate h S) S + dist S T := by
        rw [dist_eq_norm, ← map_sub, (opTranslate h).norm_map, ← dist_eq_norm]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm T S]; exact add_lt_add (add_lt_add hS_dist hh) hS_dist
    _ = ε := by ring

end TimeFreqAndOpTranslate

/-! ### 3. Phase-space $L^2$ translation -/

section PhaseTranslate

/-- Unitary translation `T_z : L²(ℝ^{d + d}, ℂ) ≃ₗᵢ[ℂ] L²(ℝ^{d + d}, ℂ)` acting a.e. by
`f ↦ f (· - z)`. -/
def phaseTranslate {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    L2Phase d ≃ₗᵢ[ℂ] L2Phase d :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume z)
    (measurePreserving_sub_right volume (-z)) (.of_eq (funext fun w ↦ by simp))

/-- Almost-everywhere evaluation formula for `phaseTranslate z`. -/
theorem coeFn_phaseTranslate {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) (f : L2Phase d) :
    (⇑(phaseTranslate z f) : EuclideanSpace ℝ (Fin (d + d)) → ℂ) =ᵐ[volume]
      fun w ↦ f (w - z) := by
  simpa only [phaseTranslate, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume z)
      (measurePreserving_sub_right volume (-z)) (.of_eq (funext fun w ↦ by simp)) f

@[simp] theorem phaseTranslate_zero {d : ℕ} (f : L2Phase d) :
    phaseTranslate (0 : EuclideanSpace ℝ (Fin (d + d))) f = f :=
  Lp.ext ((coeFn_phaseTranslate 0 f).mono fun _ hx ↦ by simpa using hx)

/-- Group action law `T_{z₁ + z₂} = T_{z₁} ∘ T_{z₂}` on phase space `L²(ℝ^{d + d}, ℂ)`. -/
theorem phaseTranslate_add {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (d + d))) (f : L2Phase d) :
    phaseTranslate (z₁ + z₂) f = phaseTranslate z₁ (phaseTranslate z₂ f) :=
  Lp.ext (by
    filter_upwards [coeFn_phaseTranslate (z₁ + z₂) f,
      coeFn_phaseTranslate z₁ (phaseTranslate z₂ f),
      (measurePreserving_sub_right volume z₁).quasiMeasurePreserving.ae_eq_comp
        (coeFn_phaseTranslate z₂ f)] with w h12 h1 h2
    simp only [Function.comp_apply] at h12 h1 h2
    rw [h12, h1, h2, sub_add_eq_sub_sub])

@[simp] theorem phaseTranslate_symm {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + d))) :
    (phaseTranslate (d := d) z).symm = phaseTranslate (-z) :=
  LinearIsometryEquiv.ext fun f ↦ (phaseTranslate z).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← phaseTranslate_add, add_neg_cancel,
      phaseTranslate_zero])

/-- Strong continuity of phase-space translations at `0`: `T_h f → f` as `h → 0`. -/
theorem tendsto_phaseTranslate {d : ℕ} (f : L2Phase d) :
    Tendsto (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦ phaseTranslate h f) (𝓝 0) (𝓝 f) := by
  have heq : (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦ phaseTranslate h f) =
      fun h ↦ Measure.translateLp (volume : Measure (EuclideanSpace ℝ (Fin (d + d)))) 2 (-h) f :=
    funext fun h ↦ Lp.ext (by
      filter_upwards [coeFn_phaseTranslate h f,
        Measure.coeFn_translateLp (mu := (volume : Measure (EuclideanSpace ℝ (Fin (d + d)))))
          (p := 2) (-h) f] with w h1 h2
      simpa only [Function.comp_apply, sub_eq_add_neg] using h1.trans h2.symm)
  rw [heq]
  have hcont : Continuous (fun h : EuclideanSpace ℝ (Fin (d + d)) ↦
      Measure.translateLp (volume : Measure (EuclideanSpace ℝ (Fin (d + d)))) 2 (-h) f) :=
    (Measure.continuous_translateLp (by simp : (2 : ℝ≥0∞) ≠ ∞) f).comp continuous_neg
  simpa using (hcont.continuousAt (x := 0)).tendsto

end PhaseTranslate

end PaperLib.WeylTransform
