module

public import PaperLib.Dynamics.Torus.CompactCocycle.Renormalization
public import PaperLib.Dynamics.Torus.CompactCocycle.SmoothLogTame
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Smooth Local `SO(3) → SU(2)` Lifts and Gluing Normalization

Develops two analytical components for smooth quasiperiodic `SO(3)` and `SU(2)` cocycles:
1. Smooth local inversion `Dynamics.so3ToSU2NearOne` of the Pauli double cover
   `TauCeti.SU2.toSO3`, yielding `C^∞` regularity, an explicit Lie-algebra derivative formula,
   and uniform higher-derivative bounds and convergence for continuous `SU(2)` lifts of smooth
   `SO(3)` cocycles (`Dynamics.contDiff_of_toSO3_eq`, `Dynamics.deriv_su2Lift_eq`,
   `Dynamics.bddAbove_su2Lift_iteratedDeriv`, `Dynamics.tendsto_su2Lift_iteratedDeriv_of_so3`,
   `Dynamics.tendsto_su2Lift_iteratedDeriv_bound`, `Dynamics.contDiff_toSO3_of_su2`).
2. Plateau-localized matrix logarithm estimates (`Dynamics.su2PlateauLog`,
   `Dynamics.cNorm_plateauLog_le`) and the smooth gluing normalizer `Dynamics.su2GlueNormalizer`
   conjugating `(1, Ft)` to `(1, 1)` on `ℝ` with linear `C^r` control on `[0, 2]`
   (`Dynamics.su2GlueNormalizer_cocycle`, `Dynamics.contDiff_su2GlueNormalizer`,
   `Dynamics.su2GlueNormalizer_eq_on_Icc`).
-/

public section

namespace Dynamics

open scoped Matrix
open Topology Filter

/-! ### Section 1: Smooth Local Lift `SO(3) → SU(2)` Near Identity and Derivative Bounds -/

section LocalLift

/-- Explicit local right-inverse `SO(3) → SU(2)` near the identity on `ℝ^{3×3}` defined on the
open half-space `R.trace > -1`. -/
noncomputable def so3ToSU2NearOne (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let w : ℝ := Real.sqrt (1 + R.trace) / 2
  let x₃ : ℝ := (R 0 1 - R 1 0) / (4 * w)
  let x₂ : ℝ := (R 2 0 - R 0 2) / (4 * w)
  let x₁ : ℝ := (R 1 2 - R 2 1) / (4 * w)
  (w : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    su2Bracket x₃ ((x₂ : ℂ) + Complex.I * (x₁ : ℂ))

/-- Definitional formula for `Dynamics.so3ToSU2NearOne`. -/
theorem so3ToSU2NearOne_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    so3ToSU2NearOne R =
      let w : ℝ := Real.sqrt (1 + R.trace) / 2
      let x₃ : ℝ := (R 0 1 - R 1 0) / (4 * w)
      let x₂ : ℝ := (R 2 0 - R 0 2) / (4 * w)
      let x₁ : ℝ := (R 1 2 - R 2 1) / (4 * w)
      (w : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        su2Bracket x₃ ((x₂ : ℂ) + Complex.I * (x₁ : ℂ)) :=
  (rfl)

@[simp, grind =]
theorem so3ToSU2NearOne_one :
    so3ToSU2NearOne (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  have hw : Real.sqrt (1 + (1 : Matrix (Fin 3) (Fin 3) ℝ).trace) / 2 = 1 := by
    rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 by simp,
      show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [so3ToSU2NearOne_def]; dsimp only; rw [hw]; simp

private lemma coe_toSO3_inverse_data (g : TauCeti.SU2) :
    let M := (g : Matrix (Fin 2) (Fin 2) ℂ)
    let a := (M 0 0).re; let b := (M 0 0).im; let c := (M 0 1).re; let d := (M 0 1).im
    let R := (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ)
    1 + R.trace = (2 * a) ^ 2 ∧ R 0 1 - R 1 0 = 4 * a * b ∧
    R 2 0 - R 0 2 = 4 * a * c ∧ R 1 2 - R 2 1 = 4 * a * d ∧
    M 1 1 = starRingEnd ℂ (M 0 0) ∧ M 1 0 = -starRingEnd ℂ (M 0 1) := by
  intro M a b c d R
  have hadj := Matrix.specialUnitaryGroup.star_eq_adjugate g
  have hg11 : M 1 1 = starRingEnd ℂ (M 0 0) := by
    simpa [M, Matrix.adjugate_fin_two, Matrix.star_apply, Complex.star_def] using
      (congrFun (congrFun hadj 0) 0).symm
  have hg10 : M 1 0 = -starRingEnd ℂ (M 0 1) := by
    have h := congrFun (congrFun hadj 0) 1
    simp only [Matrix.star_apply, Complex.star_def, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    simpa [M] using congrArg (starRingEnd ℂ) h
  have hu : M * Mᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  have hnorm : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun hu 0) 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_apply] at h00
    linarith
  have hg00 : M 0 0 = a + Complex.I * b := Complex.ext (by simp [a]) (by simp [b])
  have hg01 : M 0 1 = c + Complex.I * d := Complex.ext (by simp [c]) (by simp [d])
  have hp0 : TauCeti.pauli (Pi.single 0 1) = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
  have hp1 : TauCeti.pauli (Pi.single 1 1) = !![0, -Complex.I; Complex.I, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
  have hp2 : TauCeti.pauli (Pi.single 2 1) = !![1, 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
  have hcol (i j : Fin 3) :
      R i j = (TauCeti.pauliCoord (M * TauCeti.pauli (Pi.single j 1) * Mᴴ)) i := by
    dsimp only [R, M]; rw [TauCeti.SU2.coe_toSO3]
    simpa [Matrix.star_eq_conjTranspose] using congrFun ((Matrix.mulVec_single_one _ j).symm.trans
      (TauCeti.pauliRotation_mulVec
        (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g) (Pi.single j 1))) i
  refine ⟨?_, ?_, ?_, ?_, hg11, hg10⟩
  · rw [Matrix.trace_fin_three, hcol 0 0, hcol 1 1, hcol 2 2, hp0, hp1, hp2]
    simp [TauCeti.pauliCoord_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hg11, hg10, hg00, hg01]; linarith
  · rw [hcol 0 1, hcol 1 0, hp0, hp1]
    simp [TauCeti.pauliCoord_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hg11, hg10, hg00, hg01]; ring
  · rw [hcol 2 0, hcol 0 2, hp0, hp2]
    simp [TauCeti.pauliCoord_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hg11, hg10, hg00, hg01]; ring
  · rw [hcol 1 2, hcol 2 1, hp1, hp2]
    simp [TauCeti.pauliCoord_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hg11, hg10, hg00, hg01]; ring

/-- On the open hemisphere `((g : ℂ^{2×2}) 0 0).re > 0`, `so3ToSU2NearOne` inverts
`TauCeti.SU2.toSO3`. -/
theorem so3ToSU2NearOne_toSO3 (g : TauCeti.SU2)
    (hg : 0 < ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) :
    so3ToSU2NearOne (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨htr, h3, h2, h1, hg11, hg10⟩ := coe_toSO3_inverse_data g
  set a := ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
  set b := ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im
  set c := ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re
  set d := ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1).im
  have hw : Real.sqrt (1 + (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ).trace) / 2 = a := by
    rw [htr, Real.sqrt_sq (by linarith)]; ring
  rw [so3ToSU2NearOne_def]; dsimp only; rw [hw, h3, h2, h1]
  rw [show 4 * a * b / (4 * a) = b by field_simp [hg.ne'],
    show 4 * a * c / (4 * a) = c by field_simp [hg.ne'],
    show 4 * a * d / (4 * a) = d by field_simp [hg.ne']]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [hg11, hg10, a, b, c, d]

section L2LocalLift
open scoped Matrix.Norms.L2Operator

private noncomputable def matEntryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun R ↦ R i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun R ↦ by rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm R i j

private noncomputable def matTraceCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  matEntryCLM 0 0 + matEntryCLM 1 1 + matEntryCLM 2 2

private lemma matTraceCLM_apply (R : Matrix (Fin 3) (Fin 3) ℝ) : matTraceCLM R = R.trace := by
  change R 0 0 + R 1 1 + R 2 2 = R.trace; rw [Matrix.trace_fin_three]

private noncomputable def transposeCLM_local :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ Mᵀ
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
    1 fun M ↦ by rw [one_mul]; exact (Matrix.l2_opNorm_conjTranspose M).le

private noncomputable def su2ReConstCLM : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (w : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      map_add' := fun _ _ ↦ by simp [add_smul]
      map_smul' := fun _ _ ↦ by simp [Complex.ofReal_mul, ← Complex.real_smul, smul_assoc] }

private noncomputable def su2BracketRealCLM : (ℝ × ℝ × ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ su2Bracket v.1 ((v.2.1 : ℂ) + Complex.I * (v.2.2 : ℂ)),
      map_add' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring,
      map_smul' := fun _ _ ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring }

/-- `so3ToSU2NearOne` is `C^∞` on the open half-space `{R | -1 < R.trace}`. -/
theorem contDiffOn_so3ToSU2NearOne :
    ContDiffOn ℝ (⊤ : ℕ∞) so3ToSU2NearOne {R : Matrix (Fin 3) (Fin 3) ℝ | -1 < R.trace} := by
  let S := {R : Matrix (Fin 3) (Fin 3) ℝ | -1 < R.trace}
  let w : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun R ↦ Real.sqrt (1 + matTraceCLM R) / 2
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w S :=
    (ContDiffOn.sqrt (contDiff_const.add matTraceCLM.contDiff).contDiffOn fun R hR ↦ by
      rw [matTraceCLM_apply]; linarith [Set.mem_ofPred_eq.mp hR]).div_const 2
  have hw_ne (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R ∈ S) : 4 * w R ≠ 0 := by
    have hp : 0 < 1 + matTraceCLM R := by
      rw [matTraceCLM_apply]; linarith [Set.mem_ofPred_eq.mp hR]
    dsimp only [w]; positivity
  have hx (i j : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun R ↦ (matEntryCLM i j R - matEntryCLM j i R) / (4 * w R)) S :=
    ((matEntryCLM i j).contDiff.sub (matEntryCLM j i).contDiff).contDiffOn.div
      (contDiff_const.contDiffOn.mul hw_cd) hw_ne
  refine ((su2ReConstCLM.contDiff.comp_contDiffOn hw_cd).add
    (su2BracketRealCLM.contDiff.comp_contDiffOn
      ((hx 0 1).prodMk ((hx 2 0).prodMk (hx 1 2))))).congr fun R _ ↦ ?_
  simp only [so3ToSU2NearOne_def, su2ReConstCLM, su2BracketRealCLM, matEntryCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    matTraceCLM_apply, w]; rfl

/-- Linear Lie-algebra derivative bridge `𝔰𝔬(3) → 𝔰𝔲(2)` matching the differential of
`so3ToSU2NearOne` at the identity. -/
noncomputable def su2LiftDerivMap :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun S := su2Bracket ((S 0 1 - S 1 0) / 4)
    (((S 2 0 - S 0 2) / 4 : ℂ) + Complex.I * ((S 1 2 - S 2 1) / 4 : ℂ))
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring

@[simp, grind =]
theorem su2LiftDerivMap_apply (S : Matrix (Fin 3) (Fin 3) ℝ) :
    su2LiftDerivMap S = su2Bracket ((S 0 1 - S 1 0) / 4)
      (((S 2 0 - S 0 2) / 4 : ℂ) + Complex.I * ((S 1 2 - S 2 1) / 4 : ℂ)) :=
  (rfl)

private noncomputable def su2LiftDerivCLM :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  su2LiftDerivMap.toContinuousLinearMap

private lemma hasDerivAt_so3ToSU2NearOne_of_eq_one
    {g : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {g' : Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ}
    (hg_at : g x = 1) (hg_deriv : HasDerivAt g g' x) (hg'_tr : g'.trace = 0) :
    HasDerivAt (fun y ↦ so3ToSU2NearOne (g y)) (su2LiftDerivMap g') x := by
  have htr0 : HasDerivAt (fun y ↦ (g y).trace) g'.trace x :=
    ((matTraceCLM.hasFDerivAt.comp_hasDerivAt x hg_deriv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (matTraceCLM_apply (g y)).symm)).congr_deriv
      (matTraceCLM_apply g')
  have htr_at : 1 + (g x).trace = 4 := by
    rw [hg_at, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hsqrt : HasDerivAt (fun y ↦ Real.sqrt (1 + (g y).trace) / 2) 0 x := by
    have hs := (Real.hasDerivAt_sqrt (by change 1 + (g x).trace ≠ 0; rw [htr_at]; norm_num)).comp
      x (((hasDerivAt_const x (1 : ℝ)).add htr0).congr_deriv (zero_add g'.trace))
    simpa [hg'_tr] using hs.div_const 2
  have hw_at : Real.sqrt (1 + (g x).trace) / 2 = 1 := by
    rw [htr_at, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hskew (i j : Fin 3) :
      HasDerivAt (fun y ↦ (g y i j - g y j i) / (4 * (Real.sqrt (1 + (g y).trace) / 2)))
        ((g' i j - g' j i) / 4) x := by
    have hnum : HasDerivAt (fun y ↦ g y i j - g y j i) (g' i j - g' j i) x :=
      ((matEntryCLM i j).hasFDerivAt.comp_hasDerivAt x hg_deriv).sub
        ((matEntryCLM j i).hasFDerivAt.comp_hasDerivAt x hg_deriv)
    refine (hnum.div (by simpa using hsqrt.const_mul 4) (by rw [hw_at]; norm_num)).congr_deriv ?_
    rw [hw_at]; ring
  let liftCLM : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    su2ReConstCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) +
      su2BracketRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
  have hcoords := hsqrt.hasFDerivAt.prodMk ((hskew 0 1).hasFDerivAt.prodMk
    ((hskew 2 0).hasFDerivAt.prodMk (hskew 1 2).hasFDerivAt))
  refine ((liftCLM.hasFDerivAt.comp x hcoords).hasDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [so3ToSU2NearOne_def, liftCLM, su2ReConstCLM,
      su2BracketRealCLM, Complex.real_smul, su2LiftDerivMap])

private lemma su2_lift_local_eq {F : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {Ft : ℝ → TauCeti.SU2} (hcont : Continuous Ft)
    (hlift : ∀ x, TauCeti.SU2.toSO3 (Ft x) = F x) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, (Ft y : Matrix (Fin 2) (Fin 2) ℂ) = (Ft x : Matrix (Fin 2) (Fin 2) ℂ) *
      so3ToSU2NearOne ((F x : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (F y : Matrix (Fin 3) (Fin 3) ℝ)) := by
  let φ : ℝ → ℝ := fun y ↦
    (((((Ft x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
      (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) 0 0).re
  have hφ_cont : Continuous φ := Complex.continuous_re.comp <| (continuous_apply 0).comp <|
    (continuous_apply 0).comp <| continuous_const.mul (continuous_subtype_val.comp hcont)
  have hφ_x : φ x = 1 := by
    dsimp only [φ]; rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]; simp
  refine (hφ_cont.continuousAt.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < φ x))).mono
    fun y hy ↦ ?_
  have hinv := so3ToSU2NearOne_toSO3 ((Ft x)⁻¹ * Ft y) (by simpa [φ] using hy)
  have htoSO3 : (TauCeti.SU2.toSO3 ((Ft x)⁻¹ * Ft y) : Matrix (Fin 3) (Fin 3) ℝ) =
      (F x : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (F y : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [map_mul, map_inv, hlift x, hlift y, Submonoid.coe_mul]; rfl
  rw [htoSO3] at hinv; rw [hinv, ← Submonoid.coe_mul, mul_inv_cancel_left]

/-- Any continuous `SU(2)` lift of a `C^∞` `SO(3)` curve is `C^∞`. -/
theorem contDiff_of_toSO3_eq {F : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {Ft : ℝ → TauCeti.SU2} (hcont : Continuous Ft)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (F x : Matrix (Fin 3) (Fin 3) ℝ)))
    (hlift : ∀ x, TauCeti.SU2.toSO3 (Ft x) = F x) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (Ft x : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [contDiff_iff_contDiffAt]; intro x
  have hopen : IsOpen {R : Matrix (Fin 3) (Fin 3) ℝ | -1 < R.trace} := by
    rw [show {R : Matrix (Fin 3) (Fin 3) ℝ | -1 < R.trace} = {R | -1 < matTraceCLM R} by
      ext R; simp [matTraceCLM_apply]]
    exact isOpen_lt continuous_const matTraceCLM.continuous
  have hmem : (F x : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (F x : Matrix (Fin 3) (Fin 3) ℝ) ∈
      {R : Matrix (Fin 3) (Fin 3) ℝ | -1 < R.trace} := by
    rw [show (F x : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (F x : Matrix (Fin 3) (Fin 3) ℝ) = 1 from
      (F x).2.1.1]; simp; norm_num
  exact (contDiffAt_const.mul (ContDiffAt.comp (g := so3ToSU2NearOne) x
    (contDiffOn_so3ToSU2NearOne.contDiffAt (hopen.mem_nhds hmem))
    (contDiffAt_const.mul hF.contDiffAt))).congr_of_eventuallyEq (su2_lift_local_eq hcont hlift x)

private lemma deriv_so3_skew {F : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hF : Differentiable ℝ (fun x ↦ (F x : Matrix (Fin 3) (Fin 3) ℝ))) (x : ℝ) :
    ((F x : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
      deriv (fun y ↦ (F y : Matrix (Fin 3) (Fin 3) ℝ)) x).trace = 0 := by
  let f : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ (F y : Matrix (Fin 3) (Fin 3) ℝ)
  have hmul := (transposeCLM_local.hasFDerivAt.comp_hasDerivAt x (hF x).hasDerivAt).mul
    (hF x).hasDerivAt
  rw [show ((⇑transposeCLM_local ∘ f) * f) = fun _ ↦ 1 from funext fun y ↦ (F y).2.1.1] at hmul
  have hskew : ((f x)ᵀ * deriv f x)ᵀ = -((f x)ᵀ * deriv f x) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_left (hmul.unique (hasDerivAt_const x _))
  have hdiag (i : Fin 3) : ((f x)ᵀ * deriv f x) i i = 0 := by
    have hi := congrFun (congrFun hskew i) i; simp at hi; linarith
  rw [Matrix.trace_fin_three, hdiag 0, hdiag 1, hdiag 2]; ring

/-- Explicit derivative formula `deriv Ft x = Ft x * su2LiftDerivMap ((F x)ᵀ * deriv F x)` for
a continuous `SU(2)` lift of a differentiable `SO(3)` curve. -/
theorem deriv_su2Lift_eq {F : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {Ft : ℝ → TauCeti.SU2} (hcont : Continuous Ft)
    (hF : Differentiable ℝ (fun x ↦ (F x : Matrix (Fin 3) (Fin 3) ℝ)))
    (hlift : ∀ x, TauCeti.SU2.toSO3 (Ft x) = F x) (x : ℝ) :
    deriv (fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) x =
      (Ft x : Matrix (Fin 2) (Fin 2) ℂ) * su2LiftDerivMap
        ((F x : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          deriv (fun y ↦ (F y : Matrix (Fin 3) (Fin 3) ℝ)) x) := by
  let mulL := ContinuousLinearMap.mul ℝ (Matrix (Fin 3) (Fin 3) ℝ)
    (F x : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
  let mulSU : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (Ft x : Matrix (Fin 2) (Fin 2) ℂ) * M,
        map_add' := fun _ _ ↦ mul_add _ _ _,
        map_smul' := fun _ _ ↦ by ext i j; simp [Complex.real_smul] }
  have hcomp := hasDerivAt_so3ToSU2NearOne_of_eq_one (F x).2.1.1
    (mulL.hasFDerivAt.comp_hasDerivAt x (hF x).hasDerivAt) (deriv_so3_skew hF x)
  refine ((mulSU.hasFDerivAt.comp_hasDerivAt x hcomp).congr_of_eventuallyEq
    ((su2_lift_local_eq hcont hlift x).mono fun y hy ↦ ?_)).deriv
  simpa [mulSU, mulL] using hy

private lemma norm_coe_so3_local (U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 := by
  have hsq : ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ * ‖(U : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose, U.2.1.1,
      ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]
  nlinarith [norm_nonneg (U : Matrix (Fin 3) (Fin 3) ℝ)]

private lemma norm_coe_su2_local (U : TauCeti.SU2) : ‖(U : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
  have hsq : ‖(U : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(U : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose, U.2.1.1,
      ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one]
  nlinarith [norm_nonneg (U : Matrix (Fin 2) (Fin 2) ℂ)]

private noncomputable def su2LiftHBound (M : ℕ → ℝ) (k : ℕ) : ℝ :=
  ‖su2LiftDerivCLM‖ * ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * (if j = 0 then 1 else M (j - 1)) * M (k - j)

private noncomputable def su2LiftDerivBound (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => su2LiftHBound M 0
  | r + 1 => su2LiftHBound M (r + 1) + ∑ j : Fin (r + 1),
      ((r + 1).choose (j.1 + 1) : ℝ) * su2LiftDerivBound M j.1 * su2LiftHBound M (r - j.1)
termination_by r => r
decreasing_by exact j.2

private lemma su2LiftHBound_nonneg {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (k : ℕ) :
    0 ≤ su2LiftHBound M k :=
  mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> [exact zero_le_one; exact hM _])) (hM _))

private lemma su2LiftDerivBound_nonneg {M : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (r : ℕ) :
    0 ≤ su2LiftDerivBound M r := by
  induction r using Nat.strong_induction_on with | ind r ih =>
    cases r with
    | zero => rw [su2LiftDerivBound]; exact su2LiftHBound_nonneg hM 0
    | succ s =>
      rw [su2LiftDerivBound]
      exact add_nonneg (su2LiftHBound_nonneg hM (s + 1)) (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih j.1 j.2)) (su2LiftHBound_nonneg hM _))

private lemma norm_iteratedDeriv_su2Lift_le
    {F : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {Ft : ℝ → TauCeti.SU2}
    (hcont : Continuous Ft)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (F x : Matrix (Fin 3) (Fin 3) ℝ)))
    (hlift : ∀ x, TauCeti.SU2.toSO3 (Ft x) = F x)
    {M : ℕ → ℝ} (hM_nn : ∀ r, 0 ≤ M r)
    (hF_bd : ∀ r x, ‖iteratedDeriv (r + 1) (fun y ↦ (F y : Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤ M r)
    (r : ℕ) (x : ℝ) :
    ‖iteratedDeriv (r + 1) (fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ ≤
      su2LiftDerivBound M r := by
  let L := su2LiftDerivCLM
  let f : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ (F y : Matrix (Fin 3) (Fin 3) ℝ)
  let ft : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)
  let ftT : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ (f y)ᵀ
  let H : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ L (ftT y * deriv f y)
  have hft_cd : ContDiff ℝ (⊤ : ℕ∞) ft := contDiff_of_toSO3_eq hcont hF hlift
  have hftT_cd : ContDiff ℝ (⊤ : ℕ∞) ftT := transposeCLM_local.contDiff.comp hF
  have hderivf_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
    simpa [iteratedDeriv_one] using hF.iterate_deriv 1
  have hprod_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ftT y * deriv f y) := hftT_cd.mul hderivf_cd
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H := L.contDiff.comp hprod_cd
  have hftT_bd (j : ℕ) (y : ℝ) : ‖iteratedDeriv j ftT y‖ ≤ if j = 0 then 1 else M (j - 1) := by
    cases j with
    | zero =>
      simp only [ite_true, iteratedDeriv_zero, ftT, f]
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact (norm_coe_so3_local (F y)).le
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      change ‖iteratedDeriv (k + 1) (⇑transposeCLM_local ∘ f) y‖ ≤ M k
      rw [transposeCLM_local.iteratedDeriv_comp_left hF.contDiffAt (by simp)]
      change ‖(iteratedDeriv (k + 1) f y)ᵀ‖ ≤ M k
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact hF_bd k y
  have hH_bd (k : ℕ) (y : ℝ) : ‖iteratedDeriv k H y‖ ≤ su2LiftHBound M k := by
    change ‖iteratedDeriv k (⇑L ∘ fun z ↦ ftT z * deriv f z) y‖ ≤ su2LiftHBound M k
    rw [L.iteratedDeriv_comp_left hprod_cd.contDiffAt (by simp)]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    rw [show (fun z ↦ ftT z * deriv f z) = ftT * deriv f from rfl,
      iteratedDeriv_mul (hftT_cd.contDiffAt.of_le (by simp))
        (hderivf_cd.contDiffAt.of_le (by simp))]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [mul_assoc, ← nsmul_eq_mul]
    have hF' : ‖iteratedDeriv (k - j) (deriv f) y‖ ≤ M (k - j) := by
      rw [← iteratedDeriv_succ' (n := k - j) (f := f)]; exact hF_bd (k - j) y
    exact norm_nsmul_le.trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (hftT_bd j y) hF' (norm_nonneg _)
        (by split_ifs <;> [exact zero_le_one; exact hM_nn _])))
      (Nat.cast_nonneg (k.choose j))).trans_eq (by ring))
  have hderiv_ft : deriv ft = fun y ↦ ft y * H y :=
    funext fun y ↦ deriv_su2Lift_eq hcont (hF.differentiable (by simp)) hlift y
  induction r using Nat.strong_induction_on generalizing x with | ind r ih =>
    rw [iteratedDeriv_succ', hderiv_ft]
    cases r with
    | zero =>
      simp only [iteratedDeriv_zero, su2LiftDerivBound]
      exact (norm_mul_le _ _).trans (by rw [norm_coe_su2_local, one_mul]; exact hH_bd 0 x)
    | succ s =>
      rw [show (fun y ↦ ft y * H y) = ft * H from rfl,
        iteratedDeriv_mul (hft_cd.contDiffAt.of_le (by simp)) (hH_cd.contDiffAt.of_le (by simp)),
        Finset.sum_range_succ', add_comm, su2LiftDerivBound, Fin.sum_univ_eq_sum_range (fun j ↦
          ((s + 1).choose (j + 1) : ℝ) * su2LiftDerivBound M j * su2LiftHBound M (s - j)) (s + 1)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
        exact (norm_mul_le _ _).trans (by rw [norm_coe_su2_local, one_mul]; exact hH_bd (s + 1) x)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        rw [Finset.mem_range] at hj; rw [mul_assoc, ← nsmul_eq_mul, Nat.succ_sub_succ_eq_sub]
        exact norm_nsmul_le.trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul (ih j hj x) (hH_bd (s - j) x) (norm_nonneg _)
            (su2LiftDerivBound_nonneg hM_nn j)))
          (Nat.cast_nonneg ((s + 1).choose (j + 1)))).trans_eq (by ring))

/-- Boundedness of all positive-order derivatives of a continuous `SU(2)` lift when the
underlying smooth `SO(3)` curve has bounded derivatives. -/
theorem bddAbove_su2Lift_iteratedDeriv {F : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {Ft : ℝ → TauCeti.SU2} (hcont : Continuous Ft)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (F x : Matrix (Fin 3) (Fin 3) ℝ)))
    (hlift : ∀ x, TauCeti.SU2.toSO3 (Ft x) = F x)
    (hF_bdd : ∀ r, BddAbove (Set.range fun x : ℝ ↦
      ‖iteratedDeriv (r + 1) (fun y ↦ (F y : Matrix (Fin 3) (Fin 3) ℝ)) x‖)) (r : ℕ) :
    BddAbove (Set.range fun x : ℝ ↦
      ‖iteratedDeriv (r + 1) (fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) x‖) :=
  ⟨su2LiftDerivBound (fun k ↦ ⨆ x : ℝ,
      ‖iteratedDeriv (k + 1) (fun y ↦ (F y : Matrix (Fin 3) (Fin 3) ℝ)) x‖) r,
    Set.forall_mem_range.2 fun x ↦ norm_iteratedDeriv_su2Lift_le hcont hF hlift
      (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) (fun k y ↦ le_ciSup (hF_bdd k) y) r x⟩

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ)
    (hu : ∀ i ∈ s, Filter.Tendsto (u i) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, u i n) Filter.atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hu a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma tendsto_su2LiftDerivBound_zero {M : ℕ → ℕ → ℝ}
    (hM : ∀ k, Filter.Tendsto (fun n ↦ M n k) Filter.atTop (𝓝 0)) (s : ℕ) :
    Filter.Tendsto (fun n ↦ su2LiftDerivBound (M n) s) Filter.atTop (𝓝 0) := by
  have hH_lim (k : ℕ) : Filter.Tendsto (fun n ↦ su2LiftHBound (M n) k) Filter.atTop (𝓝 0) := by
    have hsum : Filter.Tendsto (fun n ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (if j = 0 then 1 else M n (j - 1)) * M n (k - j))
        Filter.atTop (𝓝 0) :=
      tendsto_finset_sum_zero (Finset.range (k + 1)) _ fun j _ ↦ by
        have h1 : Filter.Tendsto (fun n ↦ (if j = 0 then (1 : ℝ) else M n (j - 1)))
            Filter.atTop (𝓝 (if j = 0 then (1 : ℝ) else 0)) := by
          by_cases hj0 : j = 0 <;> [simp [hj0]; simpa [hj0] using hM (j - 1)]
        simpa only [mul_zero] using
          ((tendsto_const_nhds (x := (k.choose j : ℝ))).mul h1).mul (hM (k - j))
    simpa [su2LiftHBound, mul_zero] using tendsto_const_nhds.mul hsum
  induction s using Nat.strong_induction_on with | ind s ih =>
    cases s with
    | zero => simpa [su2LiftDerivBound] using hH_lim 0
    | succ k =>
      simp only [su2LiftDerivBound]
      have hsum : Filter.Tendsto (fun n ↦ ∑ j : Fin (k + 1),
          ((k + 1).choose (j.1 + 1) : ℝ) * su2LiftDerivBound (M n) j.1 *
            su2LiftHBound (M n) (k - j.1)) Filter.atTop (𝓝 0) :=
        tendsto_finset_sum_zero Finset.univ _ fun j _ ↦ by
          simpa only [mul_zero] using ((tendsto_const_nhds (x := ((k + 1).choose
            (j.1 + 1) : ℝ))).mul (ih j.1 j.2)).mul (hH_lim (k - j.1))
      simpa [add_zero] using (hH_lim (k + 1)).add hsum

/-- Convergence of all positive-order derivatives of a sequence of `SU(2)` lifts to `0` from
uniform derivative convergence of their `SO(3)` projections. -/
theorem tendsto_su2Lift_iteratedDeriv_of_so3
    {F : ℕ → ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {Ft : ℕ → ℝ → TauCeti.SU2}
    (hcont : ∀ n, Continuous (Ft n))
    (hF : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (F n x : Matrix (Fin 3) (Fin 3) ℝ)))
    (hlift : ∀ n x, TauCeti.SU2.toSO3 (Ft n x) = F n x)
    (hF_bdd : ∀ n r, BddAbove (Set.range fun x : ℝ ↦
      ‖iteratedDeriv (r + 1) (fun y ↦ (F n y : Matrix (Fin 3) (Fin 3) ℝ)) x‖))
    (hF_lim : ∀ r, Filter.Tendsto (fun n ↦ ⨆ x : ℝ,
      ‖iteratedDeriv (r + 1) (fun y ↦ (F n y : Matrix (Fin 3) (Fin 3) ℝ)) x‖)
      Filter.atTop (𝓝 0)) (r : ℕ) :
    Filter.Tendsto (fun n ↦ ⨆ x : ℝ,
      ‖iteratedDeriv (r + 1) (fun y ↦ (Ft n y : Matrix (Fin 2) (Fin 2) ℂ)) x‖)
      Filter.atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ciSup_le fun x ↦
    norm_iteratedDeriv_su2Lift_le (hcont n) (hF n) (hlift n)
      (fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _) (fun k y ↦ le_ciSup (hF_bdd n k) y) r x)
    (tendsto_su2LiftDerivBound_zero hF_lim r)

/-- Uniform convergence to `0` of all positive-order derivatives up to order `r + 1` for arbitrary
continuous `SU(2)` lifts of `SO(3)` curves whose `SO(3)` derivatives are uniformly controlled by
vanishing bounds `M n k`. -/
theorem tendsto_su2Lift_iteratedDeriv_bound {M : ℕ → ℕ → ℝ} (hM_nn : ∀ n k, 0 ≤ M n k)
    (hM_lim : ∀ k, Filter.Tendsto (fun n ↦ M n k) Filter.atTop (𝓝 0)) (r : ℕ) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ Filter.Tendsto B Filter.atTop (𝓝 0) ∧
      ∀ (n : ℕ) {F : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} {Ft : ℝ → TauCeti.SU2},
        Continuous Ft → ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (F x : Matrix (Fin 3) (Fin 3) ℝ)) →
        (∀ x, TauCeti.SU2.toSO3 (Ft x) = F x) →
        (∀ k x, ‖iteratedDeriv (k + 1) (fun y ↦ (F y : Matrix (Fin 3) (Fin 3) ℝ)) x‖ ≤ M n k) →
        ∀ j ≤ r, ∀ x : ℝ, ‖iteratedDeriv (j + 1) (fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ ≤
          B n := by
  let B : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range (r + 1), su2LiftDerivBound (M n) j
  refine ⟨B, fun n ↦ Finset.sum_nonneg fun j _ ↦ su2LiftDerivBound_nonneg (hM_nn n) j,
    tendsto_finset_sum_zero (Finset.range (r + 1)) _ fun j _ ↦
      tendsto_su2LiftDerivBound_zero (fun k ↦ hM_lim k) j,
    fun n {F Ft} hc hF hl hF_bd j hj x ↦ ?_⟩
  exact (norm_iteratedDeriv_su2Lift_le hc hF hl (hM_nn n) (hF_bd) j x).trans
    (Finset.single_le_sum (fun i _ ↦ su2LiftDerivBound_nonneg (hM_nn n) i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))

end L2LocalLift

end LocalLift

/-! ### Section 2: Smooth Gluing Normalization -/

section GluingAndNormalization

open scoped Matrix.Norms.L2Operator

private noncomputable def su2CoordCLM_local : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ × ℂ :=
  LinearMap.mkContinuous
    { toFun := su2Coord
      map_add' := su2Coord_add
      map_smul' := fun _ _ ↦ by simp }
    1 fun M ↦ by
      rw [one_mul]; change ‖su2Coord M‖ ≤ ‖M‖
      rw [su2Coord_def, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
      exact ⟨(Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_l2_opNorm M 0 0),
        Matrix.norm_apply_le_l2_opNorm M 0 1⟩

private noncomputable def su2ConjJ3CLM : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (p.1, -p.2)
      map_add' := fun _ _ ↦ by ext <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp [Complex.real_smul] }
    1 fun p ↦ by simp [Prod.norm_def]

/-- Any `g : TauCeti.SU2` within operator-norm distance `< 1 / 2` of the identity satisfies
`su2DistOneSq g < 1`. -/
theorem su2DistOneSq_lt_one_of_norm_lt {g : TauCeti.SU2}
    (h : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 1 / 2) : su2DistOneSq g < 1 := by
  rw [su2DistOneSq_eq_chordSq]
  have h00 := Matrix.norm_apply_le_l2_opNorm ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1) 0 0
  have h01 := Matrix.norm_apply_le_l2_opNorm ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1) 0 1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h00
  simp only [Matrix.sub_apply, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    sub_zero] at h01
  nlinarith [norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1),
    norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1),
    norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1)]

private lemma l2_opNorm_su2Exp_sub_one_local (t : ℝ) (z : ℂ) :
    ‖(su2Exp t z : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 4 * ‖(t, z)‖ := by
  set r := su2BracketRadius t z; have hr_nn : 0 ≤ r := su2BracketRadius_nonneg t z
  rw [su2Exp_rodrigues, add_sub_right_comm]
  have h1 : ‖(Real.cos r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ r := by
    rw [show (Real.cos r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
        ((Real.cos r - 1 : ℝ) : ℂ) • 1 by ext i j; fin_cases i <;> fin_cases j <;> simp,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, ← Matrix.diagonal_one,
      Matrix.l2_opNorm_diagonal, pi_norm_const, norm_one, mul_one]
    simpa [Real.cos_zero, sub_zero, abs_of_nonneg hr_nn] using Real.abs_cos_sub_cos_le r 0
  have h2 : ‖(Real.sinc r : ℂ) • su2Bracket t z‖ ≤ r := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_su2Bracket]
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [show su2BracketRadius t z = 0 from hr0]; simp [hr_nn]
    · rw [Real.sinc_of_ne_zero hr0, abs_div, abs_of_pos (lt_of_le_of_ne hr_nn (Ne.symm hr0)),
        div_mul_cancel₀ _ hr0]
      simpa [abs_of_nonneg hr_nn] using Real.abs_sin_le_abs (x := r)
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans
    (by linarith [su2BracketRadius_le_two_mul_norm t z])

/-- Operator-norm distance from `su2Exp a.1 a.2 * su2Exp b.1 b.2 * su2Exp c.1 c.2` to `1` is
bounded by `4 * (‖a‖ + ‖b‖ + ‖c‖)`. -/
theorem norm_su2Exp_mul₃_sub_one_le (a b c : ℝ × ℂ) :
    ‖(su2Exp a.1 a.2 * su2Exp b.1 b.2 * su2Exp c.1 c.2 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      4 * (‖a‖ + ‖b‖ + ‖c‖) := by
  set A := (su2Exp a.1 a.2 : Matrix (Fin 2) (Fin 2) ℂ)
  set B := (su2Exp b.1 b.2 : Matrix (Fin 2) (Fin 2) ℂ)
  set C := (su2Exp c.1 c.2 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [show A * B * C - 1 = (A - 1) * (B * C) + (B - 1) * C + (C - 1) by noncomm_ring]
  have hBC : ‖B * C‖ = 1 := by
    rw [← Submonoid.coe_mul]; exact norm_coe_su2_local (su2Exp b.1 b.2 * su2Exp c.1 c.2)
  have h1 : ‖(A - 1) * (B * C)‖ ≤ 4 * ‖a‖ :=
    ((Matrix.l2_opNorm_mul _ _).trans_eq (by rw [hBC, mul_one])).trans
      (l2_opNorm_su2Exp_sub_one_local a.1 a.2)
  have h2 : ‖(B - 1) * C‖ ≤ 4 * ‖b‖ :=
    ((Matrix.l2_opNorm_mul _ _).trans_eq
      (by rw [norm_coe_su2_local (su2Exp c.1 c.2), mul_one])).trans
      (l2_opNorm_su2Exp_sub_one_local b.1 b.2)
  exact ((norm_add₃_le).trans (add_le_add (add_le_add h1 h2)
    (l2_opNorm_su2Exp_sub_one_local c.1 c.2))).trans_eq (by ring)

private lemma su2DistOneSq_mul_lt_one {a b : ℝ × ℂ} (ha : ‖a‖ ≤ 1 / 16) (hb : ‖b‖ ≤ 1 / 16) :
    su2DistOneSq (su2Exp a.1 a.2 * su2Exp b.1 b.2) < 1 := by
  have h := norm_su2Exp_mul₃_sub_one_le a b 0
  rw [Prod.fst_zero, Prod.snd_zero, su2Exp_zero, OneMemClass.coe_one, mul_one,
    ← Submonoid.coe_mul, norm_zero, add_zero] at h
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    ((su2Exp a.1 a.2 * su2Exp b.1 b.2 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hle : ‖M - 1‖ ≤ 1 / 2 := by linarith
  rw [su2DistOneSq_eq_chordSq]
  have h00 := (Matrix.norm_apply_le_l2_opNorm (M - 1) 0 0).trans hle
  have h01 := (Matrix.norm_apply_le_l2_opNorm (M - 1) 0 1).trans hle
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), sub_zero] at h00 h01
  nlinarith [norm_nonneg (M 0 0 - 1), norm_nonneg (M 0 1)]

/-- Smoothness (`C^∞`) of `su2LogSeries` on the open unit operator-norm ball around `0`. -/
theorem contDiffOn_su2LogSeries :
    ContDiffOn ℝ (⊤ : ℕ∞) su2LogSeries (Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1) := by
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (-1 : ℂ) ^ (n - 1) / (n : ℂ)
  let p := FormalMultilinearSeries.ofScalars (Matrix (Fin 2) (Fin 2) ℂ) c
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine (FormalMultilinearSeries.inv_le_ofScalars_radius_of_tendsto (Matrix (Fin 2) (Fin 2) ℂ)
      c (r := 1) ?_).trans_eq' (by simp)
    have heq : (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) =ᶠ[Filter.atTop] fun n ↦ 1 + (n : ℝ)⁻¹ := by
      filter_upwards [Filter.eventually_ne_atTop 0] with n hn; field_simp [Nat.cast_ne_zero.mpr hn]
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 := Filter.Tendsto.congr' heq.symm (by simpa using tendsto_const_nhds.add h0)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 1) := by
      simpa [inv_div] using h1.inv₀ one_ne_zero
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hcn : ‖c n‖ = (n : ℝ)⁻¹ := by simp [c, Nat.ne_of_gt hn, norm_pow]
    have hc1 : ‖c (n + 1)‖ = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [show c (n + 1) = (-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ) by simp [c],
        norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
    rw [Nat.succ_eq_add_one, hc1, hcn]; push_cast; field_simp
  have hsub : Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 ⊆
      Metric.eball (0 : Matrix (Fin 2) (Fin 2) ℂ) p.radius := fun Δ hΔ ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hΔ; rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_one.2 hΔ).trans_le hrad
  have han : AnalyticOnNhd ℂ su2LogSeries (Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1) := by
    refine (FormalMultilinearSeries.analyticOnNhd.mono hsub).congr Metric.isOpen_ball fun Δ hΔ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hΔ
    change FormalMultilinearSeries.ofScalarsSum c Δ = su2LogSeries Δ
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    have hsum : HasSum (fun n : ℕ ↦ c n • Δ ^ n) (su2LogSeries Δ) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, c, ite_true, zero_smul, sub_zero, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, su2LogSeries_def]
      refine (Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg Δ) hΔ).mul_left
        ‖Δ‖) fun n ↦ ?_).hasSum
      rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, one_div]
      exact (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n))
        (norm_pow_le' Δ (Nat.succ_pos n)) (norm_nonneg _) zero_le_one).trans_eq
        (by rw [one_mul, pow_succ'])
    exact hsum.tsum_eq
  exact (han.restrictScalars (𝕜 := ℝ)).contDiffOn Metric.isOpen_ball.uniqueDiffOn

private lemma cNorm_comp_ball_zero_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball 0 1)) (hg0 : g 0 = 0) (k : ℕ) :
    ∃ C > 0, ∀ {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (f : D → E),
      IsSmoothBounded f → cNorm 0 f ≤ 1 / 2 →
      IsSmoothBounded (g ∘ f) ∧ cNorm k (g ∘ f) ≤ C * cNorm k f := by
  have hbd (j : ℕ) : ∃ Cj ≥ 0, ∀ y ∈ Metric.closedBall (0 : E) (1 / 2),
      ‖iteratedFDeriv ℝ j g y‖ ≤ Cj := by
    have hcont : ContinuousOn (iteratedFDeriv ℝ j g) (Metric.ball (0 : E) 1) :=
      (hg.continuousOn_iteratedFDerivWithin (m := j) (by simp)
        Metric.isOpen_ball.uniqueDiffOn).congr fun y hy ↦
        (iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hy).symm
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (1 / 2)).exists_bound_of_continuousOn
      (hcont.mono (Metric.closedBall_subset_ball (by norm_num)))
    exact ⟨max 0 C, le_max_left _ _, fun y hy ↦ (hC y hy).trans (le_max_right _ _)⟩
  choose Cj hCj0 hCj using hbd
  set Cg : ℝ := max 1 (Cj 1 + ∑ j ∈ Finset.range (k + 1), Cj j)
  set C : ℝ := ((k.factorial : ℝ) * (3 : ℝ) ^ (k ^ 3) + 1) * Cg
  have hCg_pos : 0 < Cg := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, by positivity, fun {D} _ _ f hf hf0 ↦ ?_⟩
  have hfK (x : D) : f x ∈ Metric.closedBall (0 : E) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_apply_le_cNorm_zero hf x).trans hf0
  have hrange : Set.range f ⊆ Metric.ball (0 : E) 1 := by
    rintro _ ⟨x, rfl⟩; exact Metric.closedBall_subset_ball (by norm_num) (hfK x)
  have hsb : IsSmoothBounded (g ∘ f) := isSmoothBounded_comp_of_bounds Metric.isOpen_ball
    hrange hg hf.1 (fun j _ ↦ hf.2 j) fun j ↦ ⟨Cj j, fun x ↦ hCj j (f x) (hfK x)⟩
  have hCg_bd (i : ℕ) (hi : i ≤ k) (y : E) (hy : y ∈ Metric.closedBall (0 : E) (1 / 2)) :
      ‖iteratedFDeriv ℝ i g y‖ ≤ Cg := (hCj i y hy).trans <|
    ((Finset.single_le_sum (fun m _ ↦ hCj0 m) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_left (hCj0 1))).trans (le_max_right _ _)
  have hfderiv_bd (y : E) (hy : y ∈ Metric.closedBall (0 : E) (1 / 2)) : ‖fderiv ℝ g y‖ ≤ Cg := by
    rw [← norm_iteratedFDeriv_one]; exact (hCj 1 y hy).trans
      (le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hCj0 i)) (le_max_right _ _))
  have hj_le (j : ℕ) (hj : j ≤ k) : derivSup j (g ∘ f) ≤ C * derivSup j f := by
    rcases eq_or_ne j 0 with rfl | hj0
    · refine (derivSup_le fun x ↦ ?_).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hCg_pos.le (le_add_of_nonneg_left (by positivity)))
        (derivSup_nonneg 0 f))
      rw [norm_iteratedFDeriv_zero, Function.comp_apply, ← sub_zero (g (f x)), ← hg0]
      have hmvt := (convex_closedBall (0 : E) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (hg.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.closedBall_subset_ball (by norm_num) hy))).differentiableAt (by simp))
        hfderiv_bd (Metric.mem_closedBall_self (by norm_num)) (hfK x)
      rw [sub_zero] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left
        ((norm_apply_le_cNorm_zero hf x).trans_eq (cNorm_zero_eq f)) hCg_pos.le)
    · have hcoeff : (j.factorial : ℝ) * (3 : ℝ) ^ (j ^ 3) * Cg ≤ C := mul_le_mul_of_nonneg_right
        ((mul_le_mul (by exact_mod_cast Nat.factorial_le hj) (pow_le_pow_right₀ (by norm_num)
          (Nat.pow_le_pow_left hj 3)) (by positivity) (by positivity)).trans
          (le_add_of_nonneg_right zero_le_one)) hCg_pos.le
      refine (derivSup_le fun x ↦ ?_).trans
        (mul_le_mul_of_nonneg_right hcoeff (derivSup_nonneg j f))
      set M := derivSup j f; have hM0 : 0 ≤ M := derivSup_nonneg j f
      set K : ℝ := (3 : ℝ) ^ (j ^ 2) * M ^ ((1 : ℝ) / (j : ℝ))
      have hKn : K ^ j = (3 : ℝ) ^ (j ^ 3) * M := by
        rw [mul_pow, ← pow_mul, show j ^ 2 * j = j ^ 3 by ring,
          ← Real.rpow_natCast (M ^ ((1 : ℝ) / (j : ℝ))) j, ← Real.rpow_mul hM0,
          one_div_mul_cancel (Nat.cast_ne_zero.2 hj0), Real.rpow_one]
      have hD (i : ℕ) (_ : 1 ≤ i) (hij : i ≤ j) : ‖iteratedFDeriv ℝ i f x‖ ≤ K ^ i := by
        have hlk := landau_kolmogorov_multistep hf.1 (fun m _ _ ↦ hf.2 m) (Nat.zero_le i) hij
        simp only [Nat.sub_zero] at hlk
        have h0_pow : derivSup 0 f ^ (j - i) ≤ 1 := pow_le_one₀ (derivSup_nonneg 0 f)
          (by simpa only [cNorm_zero_eq] using hf0.trans (by norm_num))
        have h3_pow : (3 : ℝ) ^ (i * (j - i) * j) ≤ (3 : ℝ) ^ (i * j ^ 2 * j) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right j
            (Nat.mul_le_mul_left i ((Nat.sub_le j i).trans (by nlinarith))))
        have hpow_le : derivSup i f ^ j ≤ (K ^ i) ^ j := by
          calc derivSup i f ^ j
              ≤ (3 : ℝ) ^ (i * (j - i) * j) * derivSup 0 f ^ (j - i) * M ^ i := hlk
            _ ≤ (3 : ℝ) ^ (i * (j - i) * j) * 1 * M ^ i := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h0_pow (by positivity)) (by positivity)
            _ ≤ (3 : ℝ) ^ (i * j ^ 2 * j) * M ^ i := by
                rw [mul_one]; exact mul_le_mul_of_nonneg_right h3_pow (by positivity)
            _ = (K ^ j) ^ i := by
                rw [hKn, mul_pow, ← pow_mul, show j ^ 3 * i = i * j ^ 2 * j by ring]
            _ = (K ^ i) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm j i]
        exact (norm_iteratedFDeriv_le_derivSup (hf.2 i) x).trans
          (le_of_pow_le_pow_left₀ hj0 (by positivity) hpow_le)
      exact (norm_iteratedFDeriv_comp_le' hrange Metric.isOpen_ball.uniqueDiffOn hg hf.1 (by simp)
        x (C := Cg) (D := K) (fun i hi ↦ by
          rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball (hrange ⟨x, rfl⟩)]
          exact hCg_bd i (hi.trans hj) (f x) (hfK x)) hD).trans_eq (by rw [hKn]; ring)
  exact ⟨hsb, (Finset.sum_le_sum fun j hj ↦
    hj_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans_eq (Finset.mul_sum ..).symm⟩

private noncomputable def su2Plateau (u : ℝ) : ℝ :=
  Real.smoothTransition (4 * (u + 1)) * Real.smoothTransition (4 * (2 - u))

private lemma contDiff_su2Plateau : ContDiff ℝ (⊤ : ℕ∞) su2Plateau :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma su2Plateau_eq_one {u : ℝ} (hu : u ∈ Set.Icc (-3 / 4 : ℝ) (7 / 4)) :
    su2Plateau u = 1 := by
  rw [su2Plateau, Real.smoothTransition.one_of_one_le (by linarith [hu.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hu.2]), mul_one]

private lemma su2Plateau_eq_zero {u : ℝ} (hu : u ≤ -1 ∨ 2 ≤ u) : su2Plateau u = 0 := by
  rcases hu with h | h
  · rw [su2Plateau, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [su2Plateau, Real.smoothTransition.zero_of_nonpos (show 4 * (2 - u) ≤ 0 by linarith),
      mul_zero]

private lemma su2Plateau_bounds (u : ℝ) : 0 ≤ su2Plateau u ∧ su2Plateau u ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

private lemma iteratedFDeriv_eq_zero_outside_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} {f : ℝ → F} (hf : ∀ x, x ≤ a ∨ b ≤ x → f x = 0)
    (j : ℕ) {x : ℝ} (hx : x ∉ Set.Icc a b) : iteratedFDeriv ℝ j f x = 0 := by
  have hx' : x < a ∨ b < x := by by_contra h; push Not at h; exact hx ⟨h.1, h.2⟩
  have hev : f =ᶠ[𝓝 x] 0 := hx'.elim
    (fun h ↦ Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy ↦ hf y (Or.inl hy.le))
    (fun h ↦ Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy ↦ hf y (Or.inr hy.le))
  rw [← iteratedFDerivWithin_univ,
    (by simpa [nhdsWithin_univ] using hev : f =ᶠ[nhdsWithin x Set.univ] 0).iteratedFDerivWithin_eq
      (hf x (hx'.elim (fun h ↦ Or.inl h.le) fun h ↦ Or.inr h.le)) j, iteratedFDerivWithin_univ]
  simp

private lemma isSmoothBounded_plateau_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) :
    ∃ C > 0, ∀ (G : ℝ → F) (δ : ℝ), 0 ≤ δ → ContDiff ℝ (⊤ : ℕ∞) G →
      (∀ x ∈ Set.Icc (-1 : ℝ) 2, ‖G x‖ ≤ δ) →
      (∀ j < k, ∀ x ∈ Set.Icc (-1 : ℝ) 2, ‖iteratedDeriv (j + 1) G x‖ ≤ δ) →
      IsSmoothBounded (fun x ↦ su2Plateau x • G x) ∧
        cNorm k (fun x ↦ su2Plateau x • G x) ≤ C * δ := by
  have hψ_bd (i : ℕ) :
      ∃ M ≥ 0, ∀ x ∈ Set.Icc (-1 : ℝ) 2, ‖iteratedFDeriv ℝ i su2Plateau x‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (contDiff_su2Plateau.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
    exact ⟨max 0 M, le_max_left _ _, fun x hx ↦ (hM x hx).trans (le_max_right _ _)⟩
  choose Mψ hMψ0 hMψ using hψ_bd
  set Cj : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mψ i
  set C : ℝ := max 1 (∑ j ∈ Finset.range (k + 1), Cj j)
  refine ⟨C, by positivity, fun G δ hδ hG hG0 hGd ↦ ?_⟩
  let f : ℝ → F := fun x ↦ su2Plateau x • G x
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_su2Plateau.smul hG
  have hf_zero (x : ℝ) (hx : x ≤ -1 ∨ 2 ≤ x) : f x = 0 := by simp [f, su2Plateau_eq_zero hx]
  have hsb : IsSmoothBounded f := ⟨hf_cd, fun j ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf_cd.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
    refine ⟨max 0 M, Set.forall_mem_range.2 fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 2
    · exact (hM x hx).trans (le_max_right _ _)
    · rw [iteratedFDeriv_eq_zero_outside_Icc hf_zero j hx, norm_zero]; exact le_max_left _ _⟩
  have hderiv_le (j : ℕ) (hj : j ≤ k) : derivSup j f ≤ Cj j * δ := derivSup_le fun x ↦ by
    by_cases hx : x ∉ Set.Icc (-1 : ℝ) 2
    · rw [iteratedFDeriv_eq_zero_outside_Icc hf_zero j hx, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hMψ0 i)) hδ
    · rw [not_not] at hx
      refine (norm_iteratedFDeriv_smul_le contDiff_su2Plateau hG x (by simp)).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hG_bd : ‖iteratedFDeriv ℝ (j - i) G x‖ ≤ δ := by
        cases hsub : j - i with
        | zero => rw [norm_iteratedFDeriv_zero]; exact hG0 x hx
        | succ m => rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hGd m (by omega) x hx
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMψ i x hx) (Nat.cast_nonneg _))
        hG_bd (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hMψ0 i))
  refine ⟨hsb, (Finset.sum_le_sum fun j hj ↦
    hderiv_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans ?_⟩
  rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ

/-- Smoothly plateau-localized matrix logarithm coordinates of `g₀ * Ft u` supported on
`[-1, 2]` and agreeing with `su2LogCoord (g₀ * Ft u)` on `[-3 / 4, 7 / 4]`. -/
noncomputable def su2PlateauLog (g₀ : TauCeti.SU2) (Ft : ℝ → TauCeti.SU2) (u : ℝ) : ℝ × ℂ :=
  su2Coord (su2LogSeries (su2Plateau u •
    (((g₀ * Ft u : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1)))

/-- Definitional formula for `Dynamics.su2PlateauLog`. -/
theorem su2PlateauLog_def (g₀ : TauCeti.SU2) (Ft : ℝ → TauCeti.SU2) (u : ℝ) :
    su2PlateauLog g₀ Ft u = su2Coord (su2LogSeries
      ((Real.smoothTransition (4 * (u + 1)) * Real.smoothTransition (4 * (2 - u))) •
        (((g₀ * Ft u : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1))) :=
  (rfl)

/-- On `[-3 / 4, 7 / 4]`, `su2PlateauLog g₀ Ft` agrees with `su2LogCoord (g₀ * Ft u)`. -/
theorem su2PlateauLog_eq_su2LogCoord (g₀ : TauCeti.SU2) (Ft : ℝ → TauCeti.SU2) {u : ℝ}
    (hu : u ∈ Set.Icc (-3 / 4 : ℝ) (7 / 4)) :
    su2PlateauLog g₀ Ft u = su2LogCoord (g₀ * Ft u) := by
  simp only [su2PlateauLog, su2Plateau_eq_one hu, one_smul, su2LogCoord_def, su2Log_def]

/-- Linear `C⁰` and `C^r` bounds for `su2PlateauLog g₀ Ft` in terms of closeness and
positive-order derivatives of `Ft` on `[-1, 2]`. -/
theorem cNorm_plateauLog_le (g₀ : TauCeti.SU2) (r : ℕ) :
    ∃ C₀ C_r : ℝ, 0 < C₀ ∧ 0 < C_r ∧
      ∀ (Ft : ℝ → TauCeti.SU2) (δ : ℝ), 0 ≤ δ → δ ≤ 1 / 2 →
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (Ft x : Matrix (Fin 2) (Fin 2) ℂ)) →
        (∀ x ∈ Set.Icc (-1 : ℝ) 2,
          ‖((g₀ * Ft x : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ δ) →
        (∀ j < r, ∀ x ∈ Set.Icc (-1 : ℝ) 2,
          ‖iteratedDeriv (j + 1) (fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ ≤ δ) →
        IsSmoothBounded (su2PlateauLog g₀ Ft) ∧
          cNorm 0 (su2PlateauLog g₀ Ft) ≤ C₀ * δ ∧
          cNorm r (su2PlateauLog g₀ Ft) ≤ C_r * δ := by
  let _instAlg : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℂ)
  obtain ⟨C_plat, hC_plat, hplat⟩ := isSmoothBounded_plateau_smul (F := Matrix (Fin 2) (Fin 2) ℂ) r
  obtain ⟨C_log, hC_log, hlog_bd⟩ :=
    cNorm_comp_ball_zero_le contDiffOn_su2LogSeries su2LogSeries_zero r
  obtain ⟨C_log0, hC_log0, hlog_bd0⟩ :=
    cNorm_comp_ball_zero_le contDiffOn_su2LogSeries su2LogSeries_zero 0
  refine ⟨C_log0, C_log * C_plat, hC_log0, by positivity,
    fun Ft δ hδ0 hδ_half hFt hclose hderiv ↦ ?_⟩
  let gL : Matrix (Fin 2) (Fin 2) ℂ := (g₀ : Matrix (Fin 2) (Fin 2) ℂ)
  let mulL := ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) gL
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ gL * (Ft u : Matrix (Fin 2) (Fin 2) ℂ) - 1
  have hG_deriv (j : ℕ) (hj : j < r) (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 2) :
      ‖iteratedDeriv (j + 1) G u‖ ≤ δ := by
    have hmulFt : ContDiff ℝ (⊤ : ℕ∞) (⇑mulL ∘ fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) :=
      mulL.contDiff.comp hFt
    have hle : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast (le_top : ((j + 1 : ℕ) : ℕ∞) ≤ ⊤)
    rw [show G = (⇑mulL ∘ fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) - fun _ ↦ 1 from rfl,
      iteratedDeriv_sub (hmulFt.contDiffAt.of_le hle)
        (contDiff_const (n := ((j + 1 : ℕ) : WithTop ℕ∞))).contDiffAt,
      iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j), sub_zero,
      mulL.iteratedDeriv_comp_left hFt.contDiffAt hle]
    change ‖gL * iteratedDeriv (j + 1) (fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) u‖ ≤ δ
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [show ‖gL‖ = 1 from norm_coe_su2_local _, one_mul]; exact hderiv j hj u hu
  let Δp : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun u ↦ su2Plateau u • G u
  obtain ⟨hΔp_sb, hΔp_r⟩ :=
    hplat G δ hδ0 ((contDiff_const.mul hFt).sub contDiff_const) hclose hG_deriv
  have hΔp_0 : cNorm 0 Δp ≤ δ := cNorm_zero_le fun u ↦ by
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 2
    · rw [norm_smul, Real.norm_of_nonneg (su2Plateau_bounds u).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (su2Plateau_bounds u).2).trans (hclose u hu)
    · have hu' : u ≤ -1 ∨ 2 ≤ u := by by_contra h; push Not at h; exact hu ⟨h.1.le, h.2.le⟩
      simp [Δp, su2Plateau_eq_zero hu', hδ0]
  obtain ⟨hlog_sb, hlog_r⟩ := hlog_bd Δp hΔp_sb (hΔp_0.trans hδ_half)
  obtain ⟨_, hlog_0⟩ := hlog_bd0 Δp hΔp_sb (hΔp_0.trans hδ_half)
  have hfun : su2PlateauLog g₀ Ft = su2CoordCLM_local ∘ (su2LogSeries ∘ Δp) :=
    funext fun u ↦ by simp [su2PlateauLog, su2CoordCLM_local, Δp, G, gL]
  have hsb : IsSmoothBounded (su2PlateauLog g₀ Ft) :=
    hfun ▸ hlog_sb.comp_clm_left su2CoordCLM_local
  have hCLM : ‖su2CoordCLM_local‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine ⟨hsb,
    ((cNorm_comp_clm_left_le 0 su2CoordCLM_local hlog_sb).trans
      (mul_le_of_le_one_left (cNorm_nonneg 0 _) hCLM)).trans
      (hlog_0.trans (mul_le_mul_of_nonneg_left hΔp_0 hC_log0.le)),
    ((cNorm_comp_clm_left_le r su2CoordCLM_local hlog_sb).trans
      (mul_le_of_le_one_left (cNorm_nonneg r _) hCLM)).trans
      (hlog_r.trans ((mul_le_mul_of_nonneg_left hΔp_r hC_log.le).trans_eq (by ring)))⟩

/-- Smooth gluing normalizer `H : ℝ → SU(2)` conjugating `(1, Ft)` to `(1, 1)` on `ℝ` when `Ft`
is smooth and close to `su2Geodesic (1 / 4) 1` on `[-1, 2]`. -/
noncomputable def su2GlueNormalizer (Ft : ℝ → TauCeti.SU2) (x : ℝ) : TauCeti.SU2 :=
  let v : ℝ → ℝ × ℂ := fun u ↦ su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft u)
  let w₀ : ℝ → ℝ × ℂ := fun y ↦
    Real.smoothTransition (4 * y - 1) • (-(v (y - 1)).1, (v (y - 1)).2)
  let h₀ : ℝ → TauCeti.SU2 := fun y ↦
    su2Geodesic (1 / 4) (-y) * su2Exp (w₀ y).1 (w₀ y).2
  h₀ (Int.fract x) * (cocycleIterate 1 Ft ⌊x⌋ (Int.fract x))⁻¹

/-- Definitional formula for `Dynamics.su2GlueNormalizer`. -/
theorem su2GlueNormalizer_def (Ft : ℝ → TauCeti.SU2) (x : ℝ) :
    su2GlueNormalizer Ft x =
      let v : ℝ → ℝ × ℂ := fun u ↦ su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft u)
      let w₀ : ℝ → ℝ × ℂ := fun y ↦
        Real.smoothTransition (4 * y - 1) • (-(v (y - 1)).1, (v (y - 1)).2)
      let h₀ : ℝ → TauCeti.SU2 := fun y ↦
        su2Geodesic (1 / 4) (-y) * su2Exp (w₀ y).1 (w₀ y).2
      h₀ (Int.fract x) * (cocycleIterate 1 Ft ⌊x⌋ (Int.fract x))⁻¹ :=
  (rfl)

/-- Algebraic cocycle identity `H (x + 1) * Ft x * (H x)⁻¹ = 1` for `su2GlueNormalizer Ft`. -/
theorem su2GlueNormalizer_cocycle (Ft : ℝ → TauCeti.SU2) (x : ℝ) :
    su2GlueNormalizer Ft (x + 1) * Ft x * (su2GlueNormalizer Ft x)⁻¹ = 1 := by
  have hfl : ⌊x + 1⌋ = ⌊x⌋ + 1 := by exact_mod_cast Int.floor_add_one x
  have hit : cocycleIterate 1 Ft (⌊x⌋ + 1) (Int.fract x) =
      Ft x * cocycleIterate 1 Ft ⌊x⌋ (Int.fract x) := by
    rw [add_comm ⌊x⌋ 1, cocycleIterate_add 1 Ft 1 ⌊x⌋ (Int.fract x), cocycleIterate_one]
    congr 2; linarith [Int.floor_add_fract x]
  simp only [su2GlueNormalizer_def, hfl, Int.fract_add_one, hit, mul_inv_rev]; group

private lemma su2Geodesic_quarter_conj_exp (s : ℝ) (hs : s = 1 ∨ s = -1) (t : ℝ) (z : ℂ) :
    su2Geodesic (1 / 4) s * su2Exp t z * su2Geodesic (1 / 4) (-s) = su2Exp t (-z) := by
  rw [show su2Geodesic (1 / 4) s = su2Geodesic (1 / 2) (s / 2) by
      rw [su2Geodesic_def, su2Geodesic_def]; congr 1; ring,
    show su2Geodesic (1 / 4) (-s) = (su2Geodesic (1 / 2) (s / 2))⁻¹ by
      rw [← su2Geodesic_neg, su2Geodesic_def, su2Geodesic_def]; congr 1; ring,
    su2Geodesic_conj_su2Exp]
  rcases hs with rfl | rfl
  · rw [show 4 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I, neg_one_mul]
  · rw [show 4 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ) * Complex.I =
      -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I,
      inv_neg, inv_one, neg_one_mul]

private lemma su2Glue_match_neg_half (Ft : ℝ → TauCeti.SU2)
    (hclose : ∀ x ∈ Set.Icc (-1 : ℝ) 2,
      ‖((su2Geodesic (1 / 4) (-1) * Ft x : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 1 / 2)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) 0) :
    let v := fun s ↦ su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft s)
    let w₀ := fun y ↦ Real.smoothTransition (4 * y - 1) • (-(v (y - 1)).1, (v (y - 1)).2)
    let h₀ := fun y ↦ su2Geodesic (1 / 4) (-y) * su2Exp (w₀ y).1 (w₀ y).2
    h₀ (u + 1) * Ft u = su2Geodesic (1 / 4) (-u) := by
  intro v w₀ h₀
  have hsq : su2DistOneSq (su2Geodesic (1 / 4) (-1) * Ft u) < 1 :=
    su2DistOneSq_lt_one_of_norm_lt (hclose u ⟨by linarith [hu.1], hu.2.trans (by norm_num)⟩)
  dsimp only [h₀, w₀]
  rw [Real.smoothTransition.one_of_one_le (by linarith [hu.1]), one_smul, add_sub_cancel_right,
    show -(u + 1) = -u + (-1) by ring, su2Geodesic_add, mul_assoc]
  have hmid : su2Geodesic (1 / 4) (-1) * su2Exp (-(v u).1) (v u).2 * Ft u = 1 := by
    have hinv : su2Geodesic (1 / 4) 1 * (su2Geodesic (1 / 4) (-1) * Ft u) = Ft u := by
      rw [← mul_assoc, ← su2Geodesic_add, add_neg_cancel, su2Geodesic_zero, one_mul]
    calc su2Geodesic (1 / 4) (-1) * su2Exp (-(v u).1) (v u).2 * Ft u
        = (su2Geodesic (1 / 4) (-1) * su2Exp (-(v u).1) (v u).2 * su2Geodesic (1 / 4) 1) *
            (su2Geodesic (1 / 4) (-1) * Ft u) := by
          conv_lhs => rw [← hinv]
          simp only [mul_assoc]
      _ = su2Exp (-(v u).1) (-(v u).2) * su2Exp (v u).1 (v u).2 := by
          have hq := su2Geodesic_quarter_conj_exp (-1) (Or.inr rfl) (-(v u).1) (v u).2
          rw [neg_neg] at hq; rw [hq, su2Exp_su2LogCoord hsq]
      _ = 1 := by rw [su2Exp_neg, inv_mul_cancel]
  rw [mul_assoc (su2Geodesic (1 / 4) (-u)), ← mul_assoc (su2Geodesic (1 / 4) (-1)), hmid, mul_one]

private noncomputable def su2ConjTransposeCLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Mᴴ, map_add' := Matrix.conjTranspose_add,
      map_smul' := fun _ _ ↦ by
        ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }

/-- Smoothness (`C^∞`) of `su2GlueNormalizer Ft` on `ℝ` when `Ft` is `C^∞` and close to
`su2Geodesic (1 / 4) 1` on `[-1, 2]`. -/
theorem contDiff_su2GlueNormalizer {Ft : ℝ → TauCeti.SU2}
    (hFt : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (Ft x : Matrix (Fin 2) (Fin 2) ℂ)))
    (hclose : ∀ x ∈ Set.Icc (-1 : ℝ) 2,
      ‖((su2Geodesic (1 / 4) (-1) * Ft x : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < 1 / 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (su2GlueNormalizer Ft x : Matrix (Fin 2) (Fin 2) ℂ)) := by
  let _instAlg : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℂ)
  have hcoc_cd (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (((cocycleIterate 1 Ft k x)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hpos (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞)
        (fun x ↦ ((cocycleIterate 1 Ft (n : ℤ) x : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) := by
      induction n with
      | zero => simpa using contDiff_const
      | succ m ih =>
        simp only [cocycleIterate_succ_natCast, Submonoid.coe_mul]
        exact (hFt.comp (contDiff_id.add contDiff_const)).mul ih
    refine su2ConjTransposeCLM.contDiff.comp (match k with
      | Int.ofNat n => hpos n
      | Int.negSucc n => ?_)
    have hfun : (fun x ↦ ((cocycleIterate 1 Ft (Int.negSucc n) x : TauCeti.SU2) :
        Matrix (Fin 2) (Fin 2) ℂ)) = fun x ↦ ((cocycleIterate 1 Ft ((n + 1 : ℕ) : ℤ)
          (x - ((n + 1 : ℕ) : ℝ) * 1) : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
      funext fun x ↦ by
        rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by rfl, cocycleIterate_neg_natCast]; rfl
    rw [hfun]
    exact su2ConjTransposeCLM.contDiff.comp ((hpos (n + 1)).comp (contDiff_id.sub contDiff_const))
  have hlog_cd : ContDiff ℝ (⊤ : ℕ∞) (su2PlateauLog (su2Geodesic (1 / 4) (-1)) Ft) := by
    have hΔ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ su2Plateau u •
        (((su2Geodesic (1 / 4) (-1) * Ft u : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1)) := by
      simp only [Submonoid.coe_mul]
      exact contDiff_su2Plateau.smul ((contDiff_const.mul hFt).sub contDiff_const)
    have hball (u : ℝ) : su2Plateau u • (((su2Geodesic (1 / 4) (-1) * Ft u : TauCeti.SU2) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1) ∈ Metric.ball (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (su2Plateau_bounds u).1]
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 2
      · exact (mul_le_mul (su2Plateau_bounds u).2 (hclose u hu).le
          (norm_nonneg _) zero_le_one).trans_lt (by norm_num)
      · have hu' : u ≤ -1 ∨ 2 ≤ u := by by_contra h; push Not at h; exact hu ⟨h.1.le, h.2.le⟩
        simp [su2Plateau_eq_zero hu']
    have hfun : su2PlateauLog (su2Geodesic (1 / 4) (-1)) Ft = su2CoordCLM_local ∘ su2LogSeries ∘
        fun u ↦ su2Plateau u •
          (((su2Geodesic (1 / 4) (-1) * Ft u : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1) :=
      funext fun u ↦ by simp [su2PlateauLog, su2CoordCLM_local]
    rw [hfun]
    exact su2CoordCLM_local.contDiff.comp (contDiffOn_su2LogSeries.comp_contDiff hΔ_cd hball)
  let w_loc : ℝ → ℝ × ℂ := fun y ↦ Real.smoothTransition (4 * y - 1) •
    su2ConjJ3CLM (-su2PlateauLog (su2Geodesic (1 / 4) (-1)) Ft (y - 1))
  let h_loc : ℝ → TauCeti.SU2 := fun y ↦ su2Geodesic (1 / 4) (-y) * su2Exp (w_loc y).1 (w_loc y).2
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (h_loc y : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simp only [h_loc, Submonoid.coe_mul]
    have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w_loc :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul
        (su2ConjJ3CLM.contDiff.comp (hlog_cd.comp (contDiff_id.sub contDiff_const)).neg)
    exact ((contDiff_coe_su2Geodesic (1 / 4)).comp contDiff_id.neg).mul
      (contDiff_coe_su2Exp.comp hw_cd)
  rw [contDiff_iff_contDiffAt]; intro x; let k : ℤ := ⌊x⌋
  rcases lt_or_ge (Int.fract x) (1 / 4) with hfr | hfr
  · let f_near : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦
      ((su2Geodesic (1 / 4) (-(y - (k : ℝ))) * (cocycleIterate 1 Ft k (y - (k : ℝ)))⁻¹ :
        TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
    have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f_near := by
      simp only [f_near, Submonoid.coe_mul]
      exact ((contDiff_coe_su2Geodesic (1 / 4)).comp (contDiff_id.sub contDiff_const).neg).mul
        ((hcoc_cd k).comp (contDiff_id.sub contDiff_const))
    have hx_mem : x ∈ Set.Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 1 / 4) :=
      ⟨by dsimp only [k]; linarith [Int.floor_add_fract x, Int.fract_nonneg x],
        by dsimp only [k]; linarith [Int.floor_add_fract x]⟩
    refine hf_cd.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (IsOpen.mem_nhds isOpen_Ioo hx_mem) fun y hy ↦ ?_)
    rcases lt_or_ge y (k : ℝ) with hyk | hyk
    · have hfl_y : ⌊y⌋ = k - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hy.1], by push_cast; linarith⟩
      have hit_y : cocycleIterate 1 Ft (k - 1) (y - (k : ℝ) + 1) =
          cocycleIterate 1 Ft k (y - (k : ℝ)) * (Ft (y - (k : ℝ)))⁻¹ := by
        have hadd := cocycleIterate_add 1 Ft (k - 1) 1 (y - (k : ℝ))
        rw [sub_add_cancel, cocycleIterate_one, Int.cast_one, mul_one] at hadd
        exact eq_mul_inv_of_mul_eq hadd.symm
      dsimp only [f_near]; congr 1
      rw [su2GlueNormalizer_def, hfl_y, show Int.fract y = y - (k : ℝ) + 1 by
        rw [Int.fract, hfl_y]; push_cast; ring, hit_y, mul_inv_rev, inv_inv, ← mul_assoc]
      exact congrArg (· * (cocycleIterate 1 Ft k (y - (k : ℝ)))⁻¹)
        (su2Glue_match_neg_half Ft hclose ⟨by linarith [hy.1], by linarith⟩)
    · have hfl_y : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [hy.2]⟩
      have hw0 : Real.smoothTransition (4 * (y - (k : ℝ)) - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith [hy.2])
      simp only [su2GlueNormalizer_def, hfl_y, Int.fract, hw0, zero_smul, Prod.fst_zero,
        Prod.snd_zero, su2Exp_zero, mul_one, f_near]
  · let f_mid : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦
      (h_loc (y - (k : ℝ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        (((cocycleIterate 1 Ft k (y - (k : ℝ)))⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
    have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f_mid :=
      (hh_cd.comp (contDiff_id.sub contDiff_const)).mul
        ((hcoc_cd k).comp (contDiff_id.sub contDiff_const))
    have hx_mem : x ∈ Set.Ioo ((k : ℝ) + 1 / 8) ((k : ℝ) + 1) :=
      ⟨by dsimp only [k]; linarith [Int.floor_add_fract x],
        by dsimp only [k]; linarith [Int.floor_add_fract x, Int.fract_lt_one x]⟩
    refine hf_cd.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (IsOpen.mem_nhds isOpen_Ioo hx_mem) fun y hy ↦ ?_)
    have hfl_y : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp only [su2GlueNormalizer_def, hfl_y, Int.fract, Submonoid.coe_mul, f_mid, h_loc]
    by_cases hyq : y - (k : ℝ) ≤ 1 / 4
    · simp [w_loc, Real.smoothTransition.zero_of_nonpos
        (by linarith : 4 * (y - (k : ℝ)) - 1 ≤ 0)]
    · have hw : w_loc (y - (k : ℝ)) = Real.smoothTransition (4 * (y - (k : ℝ)) - 1) •
          (-(su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft (y - (k : ℝ) - 1))).1,
            (su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft (y - (k : ℝ) - 1))).2) := by
        ext <;> simp [w_loc, su2PlateauLog_eq_su2LogCoord _ Ft
          (⟨by linarith, by linarith [hy.2]⟩ : y - (k : ℝ) - 1 ∈ Set.Icc (-3 / 4 : ℝ) (7 / 4)),
          su2ConjJ3CLM]
      rw [hw]

/-- Translation invariance of `IsSmoothBounded` and `cNorm k` under `x ↦ f (x - c)` on `ℝ`. -/
theorem isSmoothBounded_comp_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IsSmoothBounded f) (c : ℝ) :
    IsSmoothBounded (fun x ↦ f (x - c)) ∧ ∀ k, cNorm k (fun x ↦ f (x - c)) = cNorm k f := by
  have hderiv (j : ℕ) (x : ℝ) :
      ‖iteratedFDeriv ℝ j (fun y ↦ f (y - c)) x‖ = ‖iteratedFDeriv ℝ j f (x - c)‖ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      show (fun y ↦ f (y - c)) = fun y ↦ f (y + (-c)) by ext y; simp only [sub_eq_add_neg],
      congrFun (iteratedDeriv_comp_add_const j f (-c)) x, ← sub_eq_add_neg]
  have hrange (j : ℕ) : (Set.range fun x : ℝ ↦ ‖iteratedFDeriv ℝ j (fun y ↦ f (y - c)) x‖) =
      Set.range fun x : ℝ ↦ ‖iteratedFDeriv ℝ j f x‖ := by
    ext y; simp only [Set.mem_range, hderiv]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x - c, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x + c, by simpa [add_sub_cancel_right]⟩⟩
  have hsb : IsSmoothBounded (fun x ↦ f (x - c)) :=
    ⟨hf.1.comp (contDiff_id.sub contDiff_const), fun j ↦ by rw [hrange]; exact hf.2 j⟩
  have hds (j : ℕ) : derivSup j (fun y ↦ f (y - c)) = derivSup j f :=
    le_antisymm
      (derivSup_le fun x ↦ (hderiv j x).le.trans (norm_iteratedFDeriv_le_derivSup (hf.2 j) (x - c)))
      (derivSup_le fun x ↦ by
        simpa [hderiv j (x + c), add_sub_cancel_right] using
          norm_iteratedFDeriv_le_derivSup (hsb.2 j) (x + c))
  exact ⟨hsb, fun k ↦ Finset.sum_congr rfl fun j _ ↦ hds j⟩

private lemma cNorm_smoothTransition_smul_le (a : ℝ) (r : ℕ) :
    ∃ C > 0, ∀ {F : ℝ → ℝ × ℂ}, IsSmoothBounded F →
      IsSmoothBounded (fun x ↦ Real.smoothTransition (4 * x - a) • F x) ∧
      cNorm 0 (fun x ↦ Real.smoothTransition (4 * x - a) • F x) ≤ cNorm 0 F ∧
      cNorm r (fun x ↦ Real.smoothTransition (4 * x - a) • F x) ≤ C * cNorm r F := by
  let s : ℝ → ℝ := fun x ↦ Real.smoothTransition (4 * x - a)
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) s :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hs : IsSmoothBounded s := ⟨hs_cd, fun j ↦ by
    cases j with
    | zero => exact ⟨1, Set.forall_mem_range.2 fun x ↦ by
        rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _⟩
    | succ m =>
      have hzero {x c : ℝ} (h : s =ᶠ[𝓝 x] fun _ ↦ c) : iteratedFDeriv ℝ (m + 1) s x = 0 := by
        rw [← iteratedFDerivWithin_univ, (by simpa [nhdsWithin_univ] using h :
            s =ᶠ[nhdsWithin x Set.univ] fun _ ↦ c).iteratedFDerivWithin_eq h.eq_of_nhds (m + 1),
          iteratedFDerivWithin_univ, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply]
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hs_cd.continuous_iteratedFDeriv (m := m + 1) (by simp)).continuousOn
      refine ⟨max 0 M, Set.forall_mem_range.2 fun x ↦ ?_⟩
      by_cases hx : x ∈ Set.Icc (a / 4) ((a + 1) / 4)
      · exact (hM x hx).trans (le_max_right _ _)
      · have hx' : x < a / 4 ∨ (a + 1) / 4 < x := by
          by_contra h; push Not at h; exact hx ⟨h.1, h.2⟩
        rw [hx'.elim
          (fun hlt ↦ hzero (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦
            Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.mp hy])))
          (fun hlt ↦ hzero (Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun y hy ↦
            Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.mp hy]))), norm_zero]
        exact le_max_left _ _⟩
  let B : ℝ →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ × ℂ := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ × ℂ)
  have hB_norm : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg c)) fun p ↦ by
      simpa [B, one_mul, mul_assoc] using (norm_smul c p).le
  set K : ℝ := ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * (9 : ℝ) ^ (r ^ 2)
  set C : ℝ := max 1 (K * (cNorm 0 s + cNorm r s))
  refine ⟨C, by positivity, fun {F} hF ↦ ⟨hs.bilinear B hF, cNorm_zero_le fun x ↦ ?_, ?_⟩⟩
  · rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      (norm_apply_le_cNorm_zero hF x)
  · have hK_nn : 0 ≤ K := by positivity
    have hsum_nn : 0 ≤ cNorm 0 s * cNorm r F + cNorm r s * cNorm 0 F :=
      add_nonneg (mul_nonneg (cNorm_nonneg 0 s) (cNorm_nonneg r F))
        (mul_nonneg (cNorm_nonneg r s) (cNorm_nonneg 0 F))
    calc cNorm r (fun x ↦ s x • F x)
        ≤ K * ‖B‖ * (cNorm 0 s * cNorm r F + cNorm r s * cNorm 0 F) := tame_bilinear_cNorm B r hs hF
      _ ≤ K * 1 * (cNorm 0 s * cNorm r F + cNorm r s * cNorm r F) := mul_le_mul
          (mul_le_mul_of_nonneg_left hB_norm hK_nn)
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cNorm_mono (Nat.zero_le r) F)
            (cNorm_nonneg r s))) hsum_nn (mul_nonneg hK_nn zero_le_one)
      _ = K * (cNorm 0 s + cNorm r s) * cNorm r F := by ring
      _ ≤ C * cNorm r F := mul_le_mul_of_nonneg_right (le_max_right _ _) (cNorm_nonneg r F)

private lemma cNorm_bch_add_le (r : ℕ) {A B : ℝ → ℝ × ℂ} (hA : IsSmoothBounded A)
    (hB : IsSmoothBounded B) (hrem : IsSmoothBounded (fun x ↦ bchRemainderCoord (A x) (B x) 0)) :
    cNorm r (fun x ↦ bchCoord (A x) (B x) 0) ≤
      cNorm r A + cNorm r B + cNorm r (fun x ↦ bchRemainderCoord (A x) (B x) 0) := by
  have heq : (fun x ↦ bchCoord (A x) (B x) 0) =
      A + B + fun x ↦ bchRemainderCoord (A x) (B x) 0 := by
    ext x <;> simp [bchRemainderCoord_def]
  rw [heq]
  exact (cNorm_add_le r (hA.add hB) hrem).trans (add_le_add (cNorm_add_le r hA hB) le_rfl)

/-- On `[0, 2]`, `su2GlueNormalizer Ft x` equals `su2Geodesic (1 / 4) (-x) * su2Exp (W x)` with
smooth bounded `W` whose `C^r` norm is controlled linearly by the closeness and `C^r` norm of `Ft`
to `su2Geodesic (1 / 4) 1` on `[-1, 2]`. -/
theorem su2GlueNormalizer_eq_on_Icc (r : ℕ) :
    ∃ C > 0, ∃ δ₀ > 0, δ₀ ≤ 1 / 16 ∧
      ∀ (Ft : ℝ → TauCeti.SU2) (δ : ℝ), 0 ≤ δ → δ ≤ δ₀ →
        ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (Ft x : Matrix (Fin 2) (Fin 2) ℂ)) →
        (∀ x ∈ Set.Icc (-1 : ℝ) 2,
          ‖((su2Geodesic (1 / 4) (-1) * Ft x : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ δ) →
        (∀ j < r, ∀ x ∈ Set.Icc (-1 : ℝ) 2,
          ‖iteratedDeriv (j + 1) (fun y ↦ (Ft y : Matrix (Fin 2) (Fin 2) ℂ)) x‖ ≤ δ) →
        ∃ W : ℝ → ℝ × ℂ, IsSmoothBounded W ∧ cNorm r W ≤ C * δ ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 2,
            su2GlueNormalizer Ft x = su2Geodesic (1 / 4) (-x) * su2Exp (W x).1 (W x).2 := by
  obtain ⟨C_log0, C_gl, hC_log0, hC_gl, hgl_bd⟩ := cNorm_plateauLog_le (su2Geodesic (1 / 4) (-1)) r
  obtain ⟨C_st1, hC_st1, hst1⟩ := cNorm_smoothTransition_smul_le 1 r
  obtain ⟨C_st5, hC_st5, hst5⟩ := cNorm_smoothTransition_smul_le 5 r
  obtain ⟨C_bch, hC_bch, hbch⟩ := cNorm_bchRemainderCoord_le r
  set C_base : ℝ := (C_st5 + C_st1) * C_gl; set C : ℝ := (1 + C_bch / 8) * C_base
  set δ₀ : ℝ := min (1 / 16) (1 / (16 * C_log0))
  refine ⟨C, by positivity, δ₀, by positivity, min_le_left _ _,
    fun Ft δ hδ0 hδδ₀ hFt hclose hderiv ↦ ?_⟩
  have hδ_half : δ ≤ 1 / 2 := hδδ₀.trans ((min_le_left _ _).trans (by norm_num))
  obtain ⟨hgl_sb, hgl_0, hgl_r⟩ := hgl_bd Ft δ hδ0 hδ_half hFt hclose hderiv
  have hgl_16 : cNorm 0 (su2PlateauLog (su2Geodesic (1 / 4) (-1)) Ft) ≤ 1 / 16 := hgl_0.trans <|
    (mul_le_mul_of_nonneg_left (hδδ₀.trans (min_le_right _ _)) hC_log0.le).trans_eq
      (by field_simp)
  obtain ⟨hgl2_sb, hgl2_cn⟩ := isSmoothBounded_comp_sub_const hgl_sb 2
  obtain ⟨hgl1_sb, hgl1_cn⟩ := isSmoothBounded_comp_sub_const hgl_sb 1
  have hJ3 : ‖su2ConjJ3CLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let F₁ : ℝ → ℝ × ℂ := -fun x ↦ su2PlateauLog (su2Geodesic (1 / 4) (-1)) Ft (x - 2)
  let F₂ : ℝ → ℝ × ℂ :=
    fun x ↦ su2ConjJ3CLM (-su2PlateauLog (su2Geodesic (1 / 4) (-1)) Ft (x - 1))
  let A : ℝ → ℝ × ℂ := fun x ↦ Real.smoothTransition (4 * x - 5) • F₁ x
  let B : ℝ → ℝ × ℂ := fun x ↦ Real.smoothTransition (4 * x - 1) • F₂ x
  have hA_res := hst5 hgl2_sb.neg
  have hB_res := hst1 (hgl1_sb.neg.comp_clm_left su2ConjJ3CLM)
  have hA_sb : IsSmoothBounded A := hA_res.1
  have hB_sb : IsSmoothBounded B := hB_res.1
  have hA_0 : cNorm 0 A ≤ 1 / 16 :=
    hA_res.2.1.trans (by simpa only [cNorm_neg, hgl2_cn 0] using hgl_16)
  have hB_0 : cNorm 0 B ≤ 1 / 16 := hB_res.2.1.trans <|
    ((cNorm_comp_clm_left_le 0 su2ConjJ3CLM hgl1_sb.neg).trans
      (mul_le_of_le_one_left (cNorm_nonneg 0 _) hJ3)).trans <| by
      simpa only [cNorm_neg, hgl1_cn 0] using hgl_16
  have hA_r : cNorm r A ≤ C_st5 * C_gl * δ := hA_res.2.2.trans <| by
    rw [cNorm_neg, hgl2_cn r]
    exact (mul_le_mul_of_nonneg_left hgl_r hC_st5.le).trans_eq (by ring)
  have hB_r : cNorm r B ≤ C_st1 * C_gl * δ := hB_res.2.2.trans <| by
    have hF₂_r : cNorm r F₂ ≤ cNorm r (su2PlateauLog (su2Geodesic (1 / 4) (-1)) Ft) :=
      ((cNorm_comp_clm_left_le r su2ConjJ3CLM hgl1_sb.neg).trans
        (mul_le_of_le_one_left (cNorm_nonneg r _) hJ3)).trans <| by
        simp only [cNorm_neg, hgl1_cn r]; exact le_rfl
    exact (mul_le_mul_of_nonneg_left (hF₂_r.trans hgl_r) hC_st1.le).trans_eq (by ring)
  have hZ0 : cNorm 0 (0 : ℝ → ℝ × ℂ) ≤ 1 / 16 := by rw [cNorm_zero_fun]; norm_num
  have hrem_sb : IsSmoothBounded (fun x ↦ bchRemainderCoord (A x) (B x) 0) :=
    isSmoothBounded_bchRemainderCoord hA_sb hB_sb isSmoothBounded_zero hA_0 hB_0 hZ0
  have hrem_r := hbch A B 0 hA_sb hB_sb isSmoothBounded_zero hA_0 hB_0 hZ0
  let W : ℝ → ℝ × ℂ := fun x ↦ bchCoord (A x) (B x) 0
  have hW_sb : IsSmoothBounded W := by
    have heq : W = A + B + fun x ↦ bchRemainderCoord (A x) (B x) 0 := by
      ext x <;> simp [W, bchRemainderCoord_def]
    exact heq ▸ (hA_sb.add hB_sb).add hrem_sb
  refine ⟨W, hW_sb, ?_, ?_⟩
  · have h0sum : cNorm 0 A + cNorm 0 B + cNorm 0 (0 : ℝ → ℝ × ℂ) ≤ 1 / 8 := by
      rw [cNorm_zero_fun, add_zero]; linarith
    have hrsum : cNorm r A + cNorm r B + cNorm r (0 : ℝ → ℝ × ℂ) ≤ C_base * δ := by
      rw [cNorm_zero_fun, add_zero]; simp only [C_base]; linarith
    have hrsum_nn : 0 ≤ cNorm r A + cNorm r B + cNorm r (0 : ℝ → ℝ × ℂ) :=
      add_nonneg (add_nonneg (cNorm_nonneg r A) (cNorm_nonneg r B)) (cNorm_nonneg r _)
    have hrem_bd := hrem_r.trans (mul_le_mul (mul_le_mul_of_nonneg_left h0sum hC_bch.le) hrsum
      hrsum_nn (mul_nonneg hC_bch.le (by norm_num)))
    exact (cNorm_bch_add_le r hA_sb hB_sb hrem_sb).trans (by
      calc cNorm r A + cNorm r B + cNorm r (fun x ↦ bchRemainderCoord (A x) (B x) 0)
          ≤ C_base * δ + C_bch * (1 / 8) * (C_base * δ) :=
            add_le_add ((add_le_add hA_r hB_r).trans_eq (by simp only [C_base]; ring)) hrem_bd
        _ = C * δ := by simp only [C]; ring)
  · have hW_ico (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 2) :
        su2GlueNormalizer Ft x = su2Geodesic (1 / 4) (-x) * su2Exp (W x).1 (W x).2 := by
      have hW_exp :
          su2Exp (W x).1 (W x).2 = su2Exp (A x).1 (A x).2 * su2Exp (B x).1 (B x).2 := by
        dsimp only [W]; rw [bchCoord_def, Prod.fst_zero, Prod.snd_zero, su2Exp_zero, mul_one]
        exact su2Exp_su2LogCoord (su2DistOneSq_mul_lt_one
          ((norm_apply_le_cNorm_zero hA_sb x).trans hA_0)
          ((norm_apply_le_cNorm_zero hB_sb x).trans hB_0))
      rw [hW_exp]
      rcases lt_or_ge x 1 with hx1 | hx1
      · have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx.1, by simpa using hx1⟩
        have hAx : A x = 0 := by
          simp [A, Real.smoothTransition.zero_of_nonpos (show 4 * x - 5 ≤ 0 by linarith)]
        rw [su2GlueNormalizer_def, hfl, Int.fract_eq_self.mpr ⟨hx.1, hx1⟩, cocycleIterate_zero,
          inv_one, mul_one, hAx, Prod.fst_zero, Prod.snd_zero, su2Exp_zero, one_mul]
        dsimp only [B, F₂]
        by_cases hxq : x ≤ 1 / 4
        · simp [Real.smoothTransition.zero_of_nonpos (show 4 * x - 1 ≤ 0 by linarith)]
        · simp [su2PlateauLog_eq_su2LogCoord _ Ft
            (⟨by linarith, by linarith⟩ : x - 1 ∈ Set.Icc (-3 / 4 : ℝ) (7 / 4)), su2ConjJ3CLM]
      · have hfl : ⌊x⌋ = 1 :=
          Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith [hx.2]⟩
        have hfr : Int.fract x = x - 1 := by rw [Int.fract, hfl]; push_cast; ring
        have hBx_exp : su2Exp (B x).1 (B x).2 = su2Geodesic (1 / 4) 1 * (Ft (x - 1))⁻¹ := by
          have hu : x - 1 ∈ Set.Icc (-3 / 4 : ℝ) (7 / 4) := ⟨by linarith, by linarith [hx.2]⟩
          have hBx : B x = (-(su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft (x - 1))).1,
              (su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft (x - 1))).2) := by
            ext <;> simp [B, F₂, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * x - 1),
              su2PlateauLog_eq_su2LogCoord _ Ft hu, su2ConjJ3CLM]
          have hsq : su2DistOneSq (su2Geodesic (1 / 4) (-1) * Ft (x - 1)) < 1 :=
            su2DistOneSq_lt_one_of_norm_lt
              ((hclose (x - 1) ⟨by linarith, by linarith [hx.2]⟩).trans_lt
                ((hδδ₀.trans (min_le_left _ _)).trans_lt (by norm_num)))
          rw [hBx, ← neg_neg (su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft (x - 1))).2,
            ← su2Geodesic_quarter_conj_exp 1 (Or.inl rfl), neg_neg, su2Exp_neg,
            su2Exp_su2LogCoord hsq, mul_inv_rev, ← su2Geodesic_neg, neg_neg]
          simp only [mul_assoc]; rw [← su2Geodesic_add, add_neg_cancel, su2Geodesic_zero, mul_one]
        have hAx_conj : su2Exp (A x).1 (A x).2 = su2Geodesic (1 / 4) 1 *
            su2Exp (Real.smoothTransition (4 * (x - 1) - 1) •
              (-(su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft (x - 2))).1,
                (su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft (x - 2))).2)).1
              (Real.smoothTransition (4 * (x - 1) - 1) •
              (-(su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft (x - 2))).1,
                (su2LogCoord (su2Geodesic (1 / 4) (-1) * Ft (x - 2))).2)).2 *
            su2Geodesic (1 / 4) (-1) := by
          by_cases hxq : x ≤ 5 / 4
          · simp [A, Real.smoothTransition.zero_of_nonpos (show 4 * x - 5 ≤ 0 by linarith),
              Real.smoothTransition.zero_of_nonpos (show 4 * (x - 1) - 1 ≤ 0 by linarith)]
          · have hu : x - 2 ∈ Set.Icc (-3 / 4 : ℝ) (7 / 4) := ⟨by linarith, by linarith [hx.2]⟩
            simp only [A, F₁, Pi.neg_apply, show 4 * x - 5 = 4 * (x - 1) - 1 by ring,
              su2PlateauLog_eq_su2LogCoord _ Ft hu, su2Geodesic_quarter_conj_exp 1 (Or.inl rfl)]
            simp [Prod.smul_fst, Prod.smul_snd]
        rw [su2GlueNormalizer_def, hfl, hfr, cocycleIterate_one, hAx_conj, hBx_exp]
        dsimp only; rw [show x - 1 - 1 = x - 2 by ring, show -(x - 1) = -x + 1 by ring,
          su2Geodesic_add, mul_assoc, mul_assoc, mul_assoc,
          ← mul_assoc (su2Geodesic (1 / 4) (-1)), ← su2Geodesic_add]
        simp [mul_assoc]
    intro x hx
    rcases lt_or_eq_of_le hx.2 with hx_lt | rfl
    · exact hW_ico x ⟨hx.1, hx_lt⟩
    · have hclose_lt : ∀ u ∈ Set.Icc (-1 : ℝ) 2,
          ‖((su2Geodesic (1 / 4) (-1) * Ft u : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ <
            1 / 2 := fun u hu ↦
        (hclose u hu).trans_lt (hδδ₀.trans_lt ((min_le_left _ _).trans_lt (by norm_num)))
      have hcL := (contDiff_su2GlueNormalizer hFt hclose_lt).continuous
      have hcR : Continuous fun y ↦ ((su2Geodesic (1 / 4) (-y) * su2Exp (W y).1 (W y).2 :
          TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [Submonoid.coe_mul]
        exact ((contDiff_coe_su2Geodesic (1 / 4)).comp contDiff_id.neg).continuous.mul
          (contDiff_coe_su2Exp.comp hW_sb.1).continuous
      let seq : ℕ → ℝ := fun n ↦ 2 - ((n + 2 : ℕ) : ℝ)⁻¹
      have hseq : Filter.Tendsto seq Filter.atTop (𝓝 2) := by
        simpa [seq] using (tendsto_const_nhds (x := (2 : ℝ))).sub
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
            (Filter.tendsto_add_atTop_nat 2))
      exact Subtype.ext <| tendsto_nhds_unique ((hcL.tendsto 2).comp hseq)
        (((hcR.tendsto 2).comp hseq).congr fun n ↦ by
          have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
          have hinv : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 :=
            (inv_anti₀ zero_lt_two (by exact_mod_cast (by omega : 2 ≤ n + 2))).trans_eq
              (one_div 2).symm
          exact (congrArg Subtype.val (hW_ico (seq n)
            ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith⟩)).symm)

/-- Smoothness (`C^∞`) of the `SO(3)` projection of a `C^∞` `SU(2)` curve. -/
theorem contDiff_toSO3_of_su2 {B : ℝ → TauCeti.SU2}
    (hB : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (B x : Matrix (Fin 2) (Fin 2) ℂ))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (TauCeti.SU2.toSO3 (B x) : Matrix (Fin 3) (Fin 3) ℝ)) := by
  let _instAlg : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.l2OpNormedAlgebraReal (n := Fin 2) (𝕜 := ℂ)
  let pauliCoordL : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ) := fun i ↦
    ((LinearMap.proj i).comp TauCeti.pauliCoord).toContinuousLinearMap
  have hentry (i j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x ↦ (TauCeti.SU2.toSO3 (B x) : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    have hfun : (fun x ↦ (TauCeti.SU2.toSO3 (B x) : Matrix (Fin 3) (Fin 3) ℝ) i j) =
        fun x ↦ pauliCoordL i ((B x : Matrix (Fin 2) (Fin 2) ℂ) *
          TauCeti.pauli (Pi.single j 1) * (B x : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
      ext x; rw [TauCeti.SU2.coe_toSO3]
      simpa [pauliCoordL, Matrix.star_eq_conjTranspose] using congrFun
        ((Matrix.mulVec_single_one _ j).symm.trans (TauCeti.pauliRotation_mulVec
          (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup (B x))
          (Pi.single j 1))) i
    rw [hfun]
    exact (pauliCoordL i).contDiff.comp
      ((hB.mul contDiff_const).mul (su2ConjTransposeCLM.contDiff.comp hB))
  have hsum : (fun x ↦ (TauCeti.SU2.toSO3 (B x) : Matrix (Fin 3) (Fin 3) ℝ)) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        ((TauCeti.SU2.toSO3 (B x) : Matrix (Fin 3) (Fin 3) ℝ) i j) • Matrix.single i j (1 : ℝ) := by
    ext x a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
  rw [hsum]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hentry i j).smul contDiff_const

end GluingAndNormalization

end Dynamics
