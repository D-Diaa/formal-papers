module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusUniformization
public import PaperLib.Dynamics.Teichmuller.StratumRigidity.Basic

/-!
# Unconditional Genus-$1$ Realizations of Stratum Rigidity Properties

Pure-proofs under standard Lean axioms of all six canonical Teichmüller rigidity predicates from
`PaperLib.Dynamics.Teichmuller.StratumRigidity.Basic` on genus-$1$ flat tori
(`Dynamics.TorusPeriodCone`) and the genus-$1$ stratum `Dynamics.TorusStratum`:

1. **Canonical genus-$1$ surface model and equivariance**:
   - `Dynamics.flatArea_torusTranslationStructure` and `Dynamics.flatArea_torusStratumSurfaceModel`
     match `flatArea` to `torusConeArea` and `torusStratumArea`.
   - `Dynamics.torusStratumSurfaceModel` has subsingleton (hence finite) marked-$C^1$-diffeomorphism
     fibers (`Dynamics.finite_fiber_torusStratumSurfaceModel`) and is equivariant under both
     $\mathrm{SL}_2(\mathbb{R})$ (`Dynamics.sl2_equivariant_torusStratumSurfaceModel`) and
     $\mathbb{R}_{>0}$ (`Dynamics.posReal_equivariant_torusStratumSurfaceModel`).
2. **All six canonical rigidity properties unconditionally under standard Lean axioms, plus
   sharpness**:
   - `Dynamics.veechDichotomyProperty_torus`,
   - `Dynamics.cylinderOpenPersistenceProperty_torusStratum` (accompanied by the `[Nontrivial]`
     discontinuous counterexample
     `Dynamics.not_cylinderOpenPersistenceProperty_discontinuousTorusFamily`),
   - `Dynamics.wrightCylinderDeformationProperty_torusStratum`,
   - `Dynamics.masurTransverseParabolicsProperty_torus`,
   - `Dynamics.mcMullenSimpleHyperbolicProperty_torus`,
   - `Dynamics.hubertLanneauTraceFieldProperty_torus`.

## Main declarations

- `Dynamics.flatArea_torusTranslationStructure`, `Dynamics.torusStratumSurfaceModel`,
  `Dynamics.torusStratumSurfaceModel_def`, `Dynamics.flatArea_torusStratumSurfaceModel`,
  `Dynamics.finite_fiber_torusStratumSurfaceModel`,
  `Dynamics.sl2_equivariant_torusStratumSurfaceModel`,
  `Dynamics.posReal_equivariant_torusStratumSurfaceModel`.
- `Dynamics.veechDichotomyProperty_torus`,
  `Dynamics.cylinderOpenPersistenceProperty_torusStratum`,
  `Dynamics.discontinuousTorusFamily`,
  `Dynamics.not_cylinderOpenPersistenceProperty_discontinuousTorusFamily`,
  `Dynamics.wrightCylinderDeformationProperty_torusStratum`,
  `Dynamics.masurTransverseParabolicsProperty_torus`,
  `Dynamics.mcMullenSimpleHyperbolicProperty_torus`,
  `Dynamics.hubertLanneauTraceFieldProperty_torus`.
-/

@[expose] public section

noncomputable section

open Filter IsManifold MeasureTheory Set Topology
open scoped ContDiff Dynamics ENNReal Manifold Matrix MatrixGroups Pointwise

namespace Dynamics

/-! ### Unconditional standard Lean axioms Genus-$1$ Proofs on `TorusPeriodCone` and
`TorusStratum` -/

section GenusOneProofs

/-- Exact flat area of every genus-$1$ linear torus translation structure:
`flatArea (torusTranslationStructure p) = torusConeArea p`. -/
@[simp, grind =] theorem flatArea_torusTranslationStructure (p : TorusPeriodCone) :
    flatArea (torusTranslationStructure p) = torusConeArea p := by
  rw [flatArea_of_linearDeform (by rw [torusPeriodMatrix_det]; exact p.2)
      (torusTranslationStructure_isLinearlyDeformedBy p),
    flatArea_gaussianTorusTranslationStructure, torusPeriodMatrix_det, mul_one]

/-- Canonical marked translation-surface moduli map on `Dynamics.TorusStratum` selecting a lift in
`Dynamics.TorusPeriodCone` via `Dynamics.torusPeriodConeProj_surjective`. -/
def torusStratumSurfaceModel (x : TorusStratum) :
    TranslationStructure GaussianTorus (fun _ : Fin 1 ↦ torusProj 0) (![0] : Fin 1 → ℕ) :=
  torusTranslationStructure (torusPeriodConeProj_surjective x).choose

/-- Definitional formula for `Dynamics.torusStratumSurfaceModel`. -/
lemma torusStratumSurfaceModel_def (x : TorusStratum) :
    torusStratumSurfaceModel x =
      torusTranslationStructure (torusPeriodConeProj_surjective x).choose := rfl

/-- The flat area of `Dynamics.torusStratumSurfaceModel x` equals `Dynamics.torusStratumArea x`. -/
@[simp, grind =] theorem flatArea_torusStratumSurfaceModel (x : TorusStratum) :
    flatArea (torusStratumSurfaceModel x) = torusStratumArea x := by
  let p := (torusPeriodConeProj_surjective x).choose
  have hp : torusPeriodConeProj p = x := (torusPeriodConeProj_surjective x).choose_spec
  change flatArea (torusTranslationStructure p) = torusStratumArea x
  rw [flatArea_torusTranslationStructure, ← hp, torusPeriodConeProj_def, torusStratumArea_def]
  change torusConeArea p = (√(torusConeArea p)) ^ 2
  exact (Real.sq_sqrt p.2.le).symm

/-- `Dynamics.torusStratumSurfaceModel` has finite (in fact subsingleton) marked-diffeomorphism
fibers. -/
theorem finite_fiber_torusStratumSurfaceModel
    (q : TranslationStructure GaussianTorus (fun _ : Fin 1 ↦ torusProj 0) (![0] : Fin 1 → ℕ)) :
    {x : TorusStratum | (torusStratumSurfaceModel x).IsMarkedDiffeoEquiv q}.Finite := by
  refine Set.Subsingleton.finite fun x₁ hx₁ x₂ hx₂ ↦ ?_
  have heq : (torusStratumSurfaceModel x₁).IsMarkedDiffeoEquiv (torusStratumSurfaceModel x₂) :=
    hx₁.trans hx₂.symm
  dsimp only [torusStratumSurfaceModel] at heq
  rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff,
    (torusPeriodConeProj_surjective x₁).choose_spec,
    (torusPeriodConeProj_surjective x₂).choose_spec] at heq
  exact heq

/-- Left $\mathrm{SL}_2(\mathbb{R})$-equivariance of `Dynamics.torusStratumSurfaceModel`. -/
theorem sl2_equivariant_torusStratumSurfaceModel (B : SL(2, ℝ)) (x : TorusStratum) :
    ∃ β : TranslationStructure GaussianTorus (fun _ : Fin 1 ↦ torusProj 0) (![0] : Fin 1 → ℕ),
      (torusStratumSurfaceModel x).IsLinearlyDeformedBy B.1 β ∧
      (torusStratumSurfaceModel (B • x)).IsMarkedDiffeoEquiv β := by
  let p := (torusPeriodConeProj_surjective x).choose
  refine ⟨torusTranslationStructure (B • p), fun z v ↦ ?_, ?_⟩
  · change (torusTranslationStructure (B • p)).realCovector z v =
      B.1.mulVec ((torusTranslationStructure p).realCovector z v)
    rw [torusTranslationStructure_realCovector, torusTranslationStructure_realCovector,
      torusPeriodMatrix_sl2_smul, Matrix.mulVec_mulVec]
  · dsimp only [torusStratumSurfaceModel]
    rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff,
      (torusPeriodConeProj_surjective (B • x)).choose_spec,
      torusPeriodConeProj_sl2_smul, (torusPeriodConeProj_surjective x).choose_spec]

/-- Positive-scalar $\mathbb{R}_{>0}$-equivariance of `Dynamics.torusStratumSurfaceModel`. -/
theorem posReal_equivariant_torusStratumSurfaceModel (r : {r : ℝ // 0 < r}) (x : TorusStratum) :
    ∃ β : TranslationStructure GaussianTorus (fun _ : Fin 1 ↦ torusProj 0) (![0] : Fin 1 → ℕ),
      (torusStratumSurfaceModel x).IsLinearlyDeformedBy
        ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
      (torusStratumSurfaceModel (r • x)).IsMarkedDiffeoEquiv β := by
  let p := (torusPeriodConeProj_surjective x).choose
  refine ⟨torusTranslationStructure (r • p), fun z v ↦ ?_, ?_⟩
  · change (torusTranslationStructure (r • p)).realCovector z v =
      ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec
        ((torusTranslationStructure p).realCovector z v)
    rw [torusTranslationStructure_realCovector, torusTranslationStructure_realCovector,
      torusPeriodMatrix_posReal_smul, Matrix.mulVec_mulVec]
  · dsimp only [torusStratumSurfaceModel]
    rw [isMarkedDiffeoEquiv_torusTranslationStructure_iff,
      (torusPeriodConeProj_surjective (r • x)).choose_spec,
      torusPeriodConeProj_posReal_smul, (torusPeriodConeProj_surjective x).choose_spec]

private lemma torusConeArea_pos (p : TorusPeriodCone) : 0 < torusConeArea p := p.2

private def torusUnitPeriodMatrix (p : TorusPeriodCone) : SL(2, ℝ) :=
  ⟨(Real.sqrt (torusConeArea p))⁻¹ • torusPeriodMatrix p, by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt (torusConeArea_pos p).le,
      torusPeriodMatrix_det, inv_mul_cancel₀ (torusConeArea_pos p).ne']⟩

private lemma linearDeformAngle_smul_pos {r : ℝ} (hr : 0 < r) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (θ : ℝ) : linearDeformAngle (r • M) θ = linearDeformAngle M θ := by
  rw [linearDeformAngle_eq_arg, linearDeformAngle_eq_arg]
  have hsm : matRealCLM (r • M) (Complex.exp ((θ : ℂ) * Complex.I)) =
      r • matRealCLM M (Complex.exp ((θ : ℂ) * Complex.I)) := by
    apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im, smul_eq_mul] <;> ring
  rw [hsm, Complex.real_smul, Complex.arg_real_mul _ hr]

private lemma linearDeformAngle_torusUnitPeriodMatrix (p : TorusPeriodCone) (θ : ℝ) :
    linearDeformAngle (torusUnitPeriodMatrix p).1 θ =
      linearDeformAngle (torusPeriodMatrix p) θ :=
  linearDeformAngle_smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (torusConeArea_pos p)))
    (torusPeriodMatrix p) θ

private lemma translationVeechGroup_torusTranslationStructure (p : TorusPeriodCone) :
    translationVeechGroup (torusTranslationStructure p) =
      ConjAct.toConjAct (torusUnitPeriodMatrix p) • specialLinearIntSubgroup 2 := by
  have hp : 0 < (torusPeriodMatrix p).det := by rw [torusPeriodMatrix_det]; exact p.2
  rw [translationVeechGroup_of_linearDeform hp (torusTranslationStructure_isLinearlyDeformedBy p),
    translationVeechGroup_gaussianTorusTranslationStructure]
  congr 2; ext i j
  simp [torusUnitPeriodMatrix, torusPeriodMatrix_det]

private lemma isParabolicSL2_conj (g B : SL(2, ℝ)) (hB : IsParabolicSL2 B) :
    IsParabolicSL2 (g * B * g⁻¹) := by
  obtain ⟨h1, hneg1, htr⟩ := (isParabolicSL2_iff B).mp hB
  refine (isParabolicSL2_iff _).mpr ⟨?_, ?_, ?_⟩
  · intro h; apply h1
    calc B = g⁻¹ * (g * B * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [h]
      _ = 1 := by group
  · intro h; apply hneg1
    have hval : B.1 = (-1 : SL(2, ℝ)).1 := by
      have hc : (g⁻¹ * (g * B * g⁻¹) * g).1 = (g⁻¹ * (-1 : SL(2, ℝ)) * g).1 := by rw [h]
      have hL : g⁻¹ * (g * B * g⁻¹) * g = B := by group
      rw [hL] at hc
      have hneg_coe : (-1 : SL(2, ℝ)).1 = -1 := by ext i j; rfl
      simpa [Matrix.SpecialLinearGroup.coe_mul, hneg_coe] using hc
    exact Subtype.ext hval
  · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    exact htr

private lemma linearDeformAngle_mul_sl2 (A B : SL(2, ℝ)) (θ : ℝ) :
    linearDeformAngle (A * B).1 θ = linearDeformAngle A.1 (linearDeformAngle B.1 θ) := by
  have hB_ne : matRealCLM B.1 (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 :=
    FlatCylinder.matRealCLM_exp_ne_zero (by rw [B.2]; exact one_ne_zero) θ
  have hr_pos : 0 < ‖matRealCLM B.1 (Complex.exp ((θ : ℂ) * Complex.I))‖ :=
    norm_pos_iff.mpr hB_ne
  have hexp : matRealCLM B.1 (Complex.exp ((θ : ℂ) * Complex.I)) =
      ‖matRealCLM B.1 (Complex.exp ((θ : ℂ) * Complex.I))‖ •
        Complex.exp ((linearDeformAngle B.1 θ : ℂ) * Complex.I) := by
    rw [Complex.real_smul, linearDeformAngle_eq_arg]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have hmul : matRealCLM (A * B).1 (Complex.exp ((θ : ℂ) * Complex.I)) =
      matRealCLM A.1 (matRealCLM B.1 (Complex.exp ((θ : ℂ) * Complex.I))) := by
    apply Complex.ext <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, matRealCLM_re, matRealCLM_im,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [linearDeformAngle_eq_arg, hmul, hexp, map_smul, Complex.real_smul,
    Complex.arg_real_mul _ hr_pos, ← linearDeformAngle_eq_arg]

private lemma isParallelAngle_linearDeformAngle_inv_mul (B : SL(2, ℝ)) (θ : ℝ) :
    IsParallelAngle (linearDeformAngle B⁻¹.1 (linearDeformAngle B.1 θ)) θ := by
  rw [← linearDeformAngle_mul_sl2, inv_mul_cancel]
  have hid : matRealCLM (1 : SL(2, ℝ)).1 (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im]
  rw [linearDeformAngle_eq_arg, hid, isParallelAngle_iff_sin_sub_eq_zero, Real.sin_sub,
    Complex.sin_arg, Complex.cos_arg (Complex.exp_ne_zero _), Complex.norm_exp_ofReal_mul_I,
    div_one, div_one, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← Real.sin_sub]
  simp

/-- **Unconditional genus-$1$ Veech dichotomy**: every flat torus family indexed by `p : X →
TorusPeriodCone` satisfies `Dynamics.VeechDichotomyProperty`. -/
theorem veechDichotomyProperty_torus {X : Type*} (p : X → TorusPeriodCone) :
    VeechDichotomyProperty (fun x ↦ torusTranslationStructure (p x)) := by
  intro x _
  let P₀ : SL(2, ℝ) := torusUnitPeriodMatrix (p x)
  have hp_pos : 0 < torusConeArea (p x) := torusConeArea_pos (p x)
  have hp_det : 0 < (torusPeriodMatrix (p x)).det := by
    rw [torusPeriodMatrix_det]; exact hp_pos
  have hp_inv_det : 0 < (torusPeriodMatrix (p x))⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.mpr hp_det
  have hdef_inv : (torusTranslationStructure (p x)).IsLinearlyDeformedBy
      (torusPeriodMatrix (p x))⁻¹ gaussianTorusTranslationStructure :=
    TranslationStructure.isLinearlyDeformedBy_inv hp_det.ne'
      (torusTranslationStructure_isLinearlyDeformedBy (p x))
  have hP₀_inv_ang : ∀ θ : ℝ, linearDeformAngle P₀⁻¹.1 θ =
      linearDeformAngle (torusPeriodMatrix (p x))⁻¹ θ := fun θ ↦ by
    have hinv : P₀⁻¹.1 = Real.sqrt (torusConeArea (p x)) • (torusPeriodMatrix (p x))⁻¹ := by
      have hmul : P₀.1 * (Real.sqrt (torusConeArea (p x)) • (torusPeriodMatrix (p x))⁻¹) = 1 := by
        dsimp only [P₀, torusUnitPeriodMatrix]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hp_pos).ne', one_smul,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp_det.ne')]
      have h1 : P₀⁻¹.1 * P₀.1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      calc P₀⁻¹.1 = P₀⁻¹.1 * (P₀.1 *
            (Real.sqrt (torusConeArea (p x)) • (torusPeriodMatrix (p x))⁻¹)) := by
              rw [hmul, Matrix.mul_one]
        _ = (P₀⁻¹.1 * P₀.1) *
            (Real.sqrt (torusConeArea (p x)) • (torusPeriodMatrix (p x))⁻¹) :=
              (Matrix.mul_assoc _ _ _).symm
        _ = Real.sqrt (torusConeArea (p x)) • (torusPeriodMatrix (p x))⁻¹ := by
              rw [h1, Matrix.one_mul]
    rw [hinv, linearDeformAngle_smul_pos (Real.sqrt_pos.mpr hp_pos)]
  have horb : ∀ θ : ℝ, HasCylinderInDirection (torusTranslationStructure (p x)) θ →
      ∃ γ ∈ specialLinearIntSubgroup 2,
        IsParallelAngle (linearDeformAngle (P₀ * γ * P₀⁻¹).1 θ) (linearDeformAngle P₀.1 0) := by
    intro θ ⟨C, hC_par⟩
    let C₀ : FlatCylinder gaussianTorusTranslationStructure :=
      C.linearDeform hp_inv_det hdef_inv
    obtain ⟨γ, hγ_mem, hγ_zero⟩ := exists_sl2Int_map_corePeriod_horizontal C₀
    rw [translationVeechGroup_gaussianTorusTranslationStructure] at hγ_mem
    refine ⟨γ, hγ_mem, ?_⟩
    have hC₀_par : IsParallelAngle (linearDeformAngle P₀⁻¹.1 θ) C₀.angle := by
      rw [hP₀_inv_ang, FlatCylinder.linearDeform_angle, ← linearDeformAngle_eq_arg]
      exact isParallelAngle_linearDeformAngle hp_inv_det.ne' hC_par.symm
    have hγ_par : IsParallelAngle (linearDeformAngle γ.1 (linearDeformAngle P₀⁻¹.1 θ)) 0 := by
      rw [← hγ_zero]
      exact isParallelAngle_linearDeformAngle (by rw [γ.2]; exact one_ne_zero) hC₀_par
    rw [mul_assoc, linearDeformAngle_mul_sl2, linearDeformAngle_mul_sl2]
    exact isParallelAngle_linearDeformAngle (by rw [P₀.2]; exact one_ne_zero) hγ_par
  refine ⟨(isCompletelyParabolic_torusTranslationStructure (p x)).isCompletelyPeriodic,
    fun θ hθ ↦ ?_, ⟨{linearDeformAngle P₀.1 0}, fun θ hθ ↦ ?_⟩⟩
  · obtain ⟨γ, hγ_mem, hpar⟩ := horb θ hθ
    let B : SL(2, ℝ) := P₀ * (γ⁻¹ * sl2ShearUpper * γ) * P₀⁻¹
    have hB_mem : B ∈ translationVeechGroup (torusTranslationStructure (p x)) := by
      rw [translationVeechGroup_torusTranslationStructure]
      refine ⟨γ⁻¹ * sl2ShearUpper * γ,
        (specialLinearIntSubgroup 2).mul_mem
          ((specialLinearIntSubgroup 2).mul_mem ((specialLinearIntSubgroup 2).inv_mem hγ_mem)
            sl2ShearUpper_mem_specialLinearIntSubgroup) hγ_mem, ?_⟩
      simp [B, P₀, ConjAct.toConjAct_smul, mul_assoc]
    have hB_par : IsParabolicSL2 B := by
      have hmid : IsParabolicSL2 (γ⁻¹ * sl2ShearUpper * γ) := by
        simpa [inv_inv] using isParabolicSL2_conj γ⁻¹ sl2ShearUpper isParabolicSL2_sl2ShearUpper
      exact isParabolicSL2_conj P₀ _ hmid
    refine ⟨B, hB_mem, hB_par, ?_⟩
    have hrew : B = (P₀ * γ * P₀⁻¹)⁻¹ * (P₀ * sl2ShearUpper * P₀⁻¹) * (P₀ * γ * P₀⁻¹) := by
      dsimp only [B]; group
    have hS0 : linearDeformAngle sl2ShearUpper.1 0 = 0 := by
      rw [linearDeformAngle_eq_arg]
      have h1 : matRealCLM sl2ShearUpper.1 (Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) = 1 := by
        apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im, sl2ShearUpper_val_apply]
      rw [h1, Complex.arg_one]
    have hstep1 : IsParallelAngle
        (linearDeformAngle (P₀ * sl2ShearUpper * P₀⁻¹).1
          (linearDeformAngle (P₀ * γ * P₀⁻¹).1 θ))
        (linearDeformAngle (P₀ * γ * P₀⁻¹).1 θ) := by
      have hp1 : IsParallelAngle
          (linearDeformAngle P₀⁻¹.1 (linearDeformAngle (P₀ * γ * P₀⁻¹).1 θ)) 0 := by
        have := isParallelAngle_linearDeformAngle (by rw [P₀⁻¹.2]; exact one_ne_zero) hpar
        exact this.trans (isParallelAngle_linearDeformAngle_inv_mul P₀ 0)
      have hp2 : IsParallelAngle
          (linearDeformAngle sl2ShearUpper.1
            (linearDeformAngle P₀⁻¹.1 (linearDeformAngle (P₀ * γ * P₀⁻¹).1 θ))) 0 := by
        have := isParallelAngle_linearDeformAngle
          (by rw [sl2ShearUpper.2]; exact one_ne_zero) hp1
        rwa [hS0] at this
      have hp3 : IsParallelAngle
          (linearDeformAngle (P₀ * sl2ShearUpper * P₀⁻¹).1
            (linearDeformAngle (P₀ * γ * P₀⁻¹).1 θ))
          (linearDeformAngle P₀.1 0) := by
        rw [mul_assoc, linearDeformAngle_mul_sl2, linearDeformAngle_mul_sl2]
        exact isParallelAngle_linearDeformAngle (by rw [P₀.2]; exact one_ne_zero) hp2
      exact hp3.trans hpar.symm
    rw [hrew, mul_assoc, linearDeformAngle_mul_sl2, linearDeformAngle_mul_sl2]
    exact (isParallelAngle_linearDeformAngle
      (by rw [(P₀ * γ * P₀⁻¹)⁻¹.2]; exact one_ne_zero) hstep1).trans
      (isParallelAngle_linearDeformAngle_inv_mul (P₀ * γ * P₀⁻¹) θ)
  · obtain ⟨γ, hγ_mem, hpar⟩ := horb θ hθ
    refine ⟨P₀ * γ * P₀⁻¹, ?_, linearDeformAngle P₀.1 0, Finset.mem_singleton_self _, hpar⟩
    rw [translationVeechGroup_torusTranslationStructure]
    exact ⟨γ, hγ_mem, by simp [P₀, ConjAct.toConjAct_smul, mul_assoc]⟩

/-- **Unconditional genus-$1$ open persistence of cylinder areas** on `Dynamics.TorusStratum`:
every unit-area torus has `cylinderAreas = {1}`, which is locally constant on `unitAreaLocus
torusStratumArea`. -/
theorem cylinderOpenPersistenceProperty_torusStratum :
    CylinderOpenPersistenceProperty torusStratumArea torusStratumSurfaceModel := by
  have hareas : ∀ z : unitAreaLocus torusStratumArea,
      cylinderAreas (torusStratumSurfaceModel z.1) = {1} := fun z ↦ by
    let p := (torusPeriodConeProj_surjective z.1).choose
    change cylinderAreas (torusTranslationStructure p) = {1}
    have hcone : torusConeArea p = 1 := by
      have h1 := flatArea_torusStratumSurfaceModel z.1
      rw [z.2] at h1
      simpa [torusStratumSurfaceModel, p] using h1
    rw [cylinderAreas_torusTranslationStructure p, hcone]
  intro y a ha δ hδ
  rw [hareas y, Set.mem_singleton_iff] at ha
  subst ha
  exact Filter.Eventually.of_forall fun z ↦ ⟨1, by rw [hareas z]; rfl, one_pos, by simpa using hδ⟩

/-- **Unconditional genus-$1$ Wright cylinder deformation property** on `Dynamics.TorusStratum`:
every point of `TorusStratum` is a Veech surface (`Dynamics.isVeechSurface_torusStratum`). -/
theorem wrightCylinderDeformationProperty_torusStratum :
    WrightCylinderDeformationProperty (abelianPeriodDim 1 1) torusStratumArea
      torusStratumSurfaceModel :=
  fun _ _ x _ hnotV ↦ False.elim (hnotV (isVeechSurface_torusStratum x.1))

/-- **Unconditional genus-$1$ Masur transverse-parabolics property**: every flat torus carries two
transverse parabolic Veech-group elements obtained by conjugating `sl2ShearUpper` and
`sl2ShearLower`. -/
theorem masurTransverseParabolicsProperty_torus {X : Type*} (p : X → TorusPeriodCone) :
    MasurTransverseParabolicsProperty (fun x ↦ torusTranslationStructure (p x)) := by
  intro x _
  let P₀ : SL(2, ℝ) := torusUnitPeriodMatrix (p x)
  let p₁ : SL(2, ℝ) := P₀ * sl2ShearUpper * P₀⁻¹
  let q₁ : SL(2, ℝ) := P₀ * sl2ShearLower * P₀⁻¹
  have hp₁_mem : p₁ ∈ translationVeechGroup (torusTranslationStructure (p x)) := by
    rw [translationVeechGroup_torusTranslationStructure]
    exact ⟨sl2ShearUpper, sl2ShearUpper_mem_specialLinearIntSubgroup,
      by simp [p₁, P₀, ConjAct.toConjAct_smul, mul_assoc]⟩
  have hq₁_mem : q₁ ∈ translationVeechGroup (torusTranslationStructure (p x)) := by
    rw [translationVeechGroup_torusTranslationStructure]
    exact ⟨sl2ShearLower, sl2ShearLower_mem_specialLinearIntSubgroup,
      by simp [q₁, P₀, ConjAct.toConjAct_smul, mul_assoc]⟩
  refine ⟨p₁, q₁, hp₁_mem, hq₁_mem, isParabolicSL2_conj P₀ _ isParabolicSL2_sl2ShearUpper,
    isParabolicSL2_conj P₀ _ isParabolicSL2_sl2ShearLower, ?_⟩
  obtain ⟨_, _, hno_eig⟩ := (areTransverseParabolicsSL2_iff _ _).mp
    areTransverseParabolicsSL2_sl2ShearUpper_sl2ShearLower
  rintro ⟨v, hv0, ⟨μ, hpv⟩, ⟨ν, hqv⟩⟩
  apply hno_eig
  refine ⟨P₀⁻¹.1.mulVec v, fun h0 ↦ hv0 ?_, ⟨μ, ?_⟩, ⟨ν, ?_⟩⟩
  · have h1 := congrArg (P₀.1.mulVec) h0
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  · have h1 := congrArg (P₀⁻¹.1.mulVec) hpv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
    have hmat : P₀⁻¹.1 * p₁.1 = sl2ShearUpper.1 * P₀⁻¹.1 := by
      have : P₀⁻¹ * p₁ = sl2ShearUpper * P₀⁻¹ := by dsimp [p₁]; group
      simpa [Matrix.SpecialLinearGroup.coe_mul] using congrArg Subtype.val this
    rwa [hmat, ← Matrix.mulVec_mulVec] at h1
  · have h1 := congrArg (P₀⁻¹.1.mulVec) hqv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
    have hmat : P₀⁻¹.1 * q₁.1 = sl2ShearLower.1 * P₀⁻¹.1 := by
      have : P₀⁻¹ * q₁ = sl2ShearLower * P₀⁻¹ := by dsimp [q₁]; group
      simpa [Matrix.SpecialLinearGroup.coe_mul] using congrArg Subtype.val this
    rwa [hmat, ← Matrix.mulVec_mulVec] at h1

private lemma finrank_ker_transpose_sub_smul_eq_one (γR : SL(2, ℝ)) {lam μ : ℝ}
    (hlam_abs : 1 < |lam|) (hlam_ne : lam ≠ 0) (hlam_tr : lam + lam⁻¹ = Matrix.trace γR.1)
    (hμ : μ = lam ∨ μ = lam⁻¹) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
      (γR.1ᵀ - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) = 1 := by
  have hquad : μ ^ 2 - Matrix.trace γR.1 * μ + 1 = 0 := by
    rcases hμ with rfl | rfl <;> (rw [← hlam_tr]; field_simp [hlam_ne]; ring)
  have hdet1 : γR.1 0 0 * γR.1 1 1 - γR.1 0 1 * γR.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γR.2
  have htr_sum : γR.1 0 0 + γR.1 1 1 = Matrix.trace γR.1 := (Matrix.trace_fin_two γR.1).symm
  have hdet_zero : (γR.1ᵀ - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    norm_num; linear_combination hquad + hdet1 - μ * htr_sum
  obtain ⟨u, hu0, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  have hmat_ne : γR.1ᵀ - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun hzero ↦ by
    have h01 : γR.1 1 0 = 0 := by
      have := congrFun (congrFun hzero 0) 1; simpa using this
    have h10 : γR.1 0 1 = 0 := by
      have := congrFun (congrFun hzero 1) 0; simpa using this
    have h00 : γR.1 0 0 = μ := by
      have := congrFun (congrFun hzero 0) 0; simp at this; linarith
    have h11 : γR.1 1 1 = μ := by
      have := congrFun (congrFun hzero 1) 1; simp at this; linarith
    rw [h00, h11, h01, h10] at hdet1
    have hμ_sq : μ ^ 2 = 1 := by linarith
    have hμ_abs : |μ| = 1 := by
      have : |μ| ^ 2 = 1 := by rw [sq_abs]; exact hμ_sq
      nlinarith [abs_nonneg μ]
    rcases hμ with rfl | rfl
    · linarith
    · rw [abs_inv] at hμ_abs
      have : |lam| = 1 := inv_eq_one.mp hμ_abs
      linarith
  let T := Matrix.toLin' (γR.1ᵀ - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hdim_sum : Module.finrank ℝ (LinearMap.range T) +
      Module.finrank ℝ (LinearMap.ker T) = 2 := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker T
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker T) := by
    by_contra hlt
    have h0 : Module.finrank ℝ (LinearMap.ker T) = 0 := by omega
    have hbot : LinearMap.ker T = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hu_mem : u ∈ LinearMap.ker T := by rw [LinearMap.mem_ker]; exact hu_ker
    rw [hbot, Submodule.mem_bot] at hu_mem
    exact hu0 hu_mem
  have hrange_pos : 1 ≤ Module.finrank ℝ (LinearMap.range T) := by
    by_contra hlt
    have h0 : Module.finrank ℝ (LinearMap.range T) = 0 := by omega
    have hbot : LinearMap.range T = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hT0 : T = 0 := LinearMap.range_eq_bot.mp hbot
    exact hmat_ne (Matrix.toLin'.injective (by simpa [T] using hT0))
  change Module.finrank ℝ (LinearMap.ker T) = 1
  omega

/-- **Unconditional genus-$1$ McMullen simple-hyperbolic property**: for every flat torus
`torusTranslationStructure (p x)`, its `2`-element lattice basis `v = ![P 1, P i]` generates
`relPeriodGroup`, is $\mathbb{R}$-linearly independent, and represents every hyperbolic element of
`translationVeechGroup` by an integral $2 \times 2$ matrix with simple real eigenvalues
$\lambda, \lambda^{-1}$. -/
theorem mcMullenSimpleHyperbolicProperty_torus {X : Type*} (p : X → TorusPeriodCone) :
    McMullenSimpleHyperbolicProperty (fun x ↦ torusTranslationStructure (p x)) := by
  intro x _
  let Pmat := torusPeriodMatrix (p x)
  let P₀ : SL(2, ℝ) := torusUnitPeriodMatrix (p x)
  have hp_pos : 0 < torusConeArea (p x) := torusConeArea_pos (p x)
  let v₀ : Fin 2 → ℂ := ![1, Complex.I]
  let v : Fin 2 → ℂ := fun j ↦ matRealLM Pmat (v₀ j)
  refine ⟨2, v, ?_, ?_, ?_⟩
  · rw [relPeriodGroup_eq_map_of_linearDeform
        (torusTranslationStructure_isLinearlyDeformedBy (p x)),
      relPeriodGroup_gaussianTorusTranslationStructure]
    have hlat : gaussianLattice.toAddSubgroup = AddSubgroup.closure (Set.range v₀) := by
      apply le_antisymm
      · intro z hz
        obtain ⟨a, b, rfl⟩ := mem_gaussianLattice_iff.mp hz
        have h1 : (1 : ℂ) ∈ AddSubgroup.closure (Set.range v₀) :=
          AddSubgroup.subset_closure ⟨0, rfl⟩
        have hI : Complex.I ∈ AddSubgroup.closure (Set.range v₀) :=
          AddSubgroup.subset_closure ⟨1, rfl⟩
        simpa [zsmul_eq_mul] using (AddSubgroup.closure (Set.range v₀)).add_mem
          ((AddSubgroup.closure (Set.range v₀)).zsmul_mem h1 a)
          ((AddSubgroup.closure (Set.range v₀)).zsmul_mem hI b)
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · exact (mem_gaussianLattice_iff (z := 1)).mpr ⟨1, 0, by simp⟩
        · exact (mem_gaussianLattice_iff (z := Complex.I)).mpr ⟨0, 1, by simp⟩
    rw [hlat, AddMonoidHom.map_closure]
    congr 1; ext z; simp [v, Pmat]
  · refine ⟨0, 1, ?_⟩
    have hdet : (v 0).re * (v 1).im - (v 0).im * (v 1).re = Pmat.det := by
      rw [Matrix.det_fin_two]
      simp [v, v₀, matRealLM_re, matRealLM_im]; ring
    rw [hdet, torusPeriodMatrix_det]
    exact hp_pos.ne'
  · intro B hB_mem hB_hyp
    rw [translationVeechGroup_torusTranslationStructure] at hB_mem
    obtain ⟨γR, hγR_int, hB_conj⟩ := hB_mem
    obtain ⟨γZ, hγZ_eq⟩ := (mem_specialLinearIntSubgroup_iff γR).mp hγR_int
    have hB_eq_sl : B = P₀ * γR * P₀⁻¹ := by
      simpa [ConjAct.toConjAct_smul, mul_assoc] using hB_conj.symm
    have hB_mat : B.1 * Pmat = Pmat * γR.1 := by
      have hPmat_eq : Pmat = Real.sqrt (torusConeArea (p x)) • P₀.1 := by
        dsimp only [Pmat, P₀, torusUnitPeriodMatrix]
        rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp_pos).ne', one_smul]
      have hsl : (B * P₀).1 = (P₀ * γR).1 := by
        have : B * P₀ = P₀ * γR := by rw [hB_eq_sl]; group
        exact congrArg Subtype.val this
      rw [hPmat_eq, Matrix.mul_smul, Matrix.smul_mul]
      simpa only [Matrix.SpecialLinearGroup.coe_mul] using
        congrArg (Real.sqrt (torusConeArea (p x)) • ·) hsl
    let M : Matrix (Fin 2) (Fin 2) ℚ := (γZ.1.map (Int.castRingHom ℚ))ᵀ
    have hM_real : M.map (Rat.castHom ℝ) = γR.1ᵀ := by
      ext i j; simp [M, ← hγZ_eq]
    have hequiv : ∀ j, matTwoRealAct B.1 (v j) = ∑ k, (M j k : ℝ) • v k := fun j ↦ by
      rw [← matRealLM_eq_matTwoRealAct]
      have hmul_z : ∀ z : ℂ, matRealLM B.1 (matRealLM Pmat z) =
          matRealLM Pmat (matRealLM γR.1 z) := fun z ↦ by
        have h1 : ∀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ,
            matRealLM A₁ (matRealLM A₂ z) = matRealLM (A₁ * A₂) z := fun A₁ A₂ ↦ by
          apply Complex.ext <;>
            simp [matRealLM_re, matRealLM_im, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        rw [h1, h1, hB_mat]
      change matRealLM B.1 (matRealLM Pmat (v₀ j)) = _
      rw [hmul_z]
      have hv₀_exp : matRealLM γR.1 (v₀ j) = ∑ k : Fin 2, (M j k : ℝ) • v₀ k := by
        have hMk : ∀ (a b : Fin 2), (M a b : ℝ) = γR.1 b a := fun a b ↦ by
          have h := congrFun (congrFun hM_real a) b
          simpa [Matrix.map_apply, Matrix.transpose_apply] using h
        fin_cases j <;> apply Complex.ext
        · simp [v₀, matRealLM_re, Fin.sum_univ_two, hMk 0 0]
        · simp [v₀, matRealLM_im, Fin.sum_univ_two, hMk 0 1]
        · simp [v₀, matRealLM_re, Fin.sum_univ_two, hMk 1 0]
        · simp [v₀, matRealLM_im, Fin.sum_univ_two, hMk 1 1]
      rw [hv₀_exp, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul (matRealLM Pmat) (M j k : ℝ) (v₀ k)
    obtain ⟨lam, hlam_abs, _, ⟨u_eig, hu_ne, hu_eig⟩, _⟩ := hB_hyp.exists_eigenvalues
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlam_abs; linarith
    have hlam_tr : lam + lam⁻¹ = Matrix.trace B.1 := by
      have hdet0 : (B.1 - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨u_eig, hu_ne, by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu_eig, sub_self]⟩
      have hdet1 : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact B.2
      have htrB : B.1 0 0 + B.1 1 1 = Matrix.trace B.1 := (Matrix.trace_fin_two B.1).symm
      rw [Matrix.det_fin_two] at hdet0
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ↓reduceIte, mul_one, zero_ne_one, one_ne_zero, mul_zero, sub_zero] at hdet0
      have hquad : lam ^ 2 - Matrix.trace B.1 * lam + 1 = 0 := by
        linear_combination hdet0 - hdet1 + lam * htrB
      apply mul_left_cancel₀ hlam_ne
      rw [mul_add, mul_inv_cancel₀ hlam_ne]; linarith
    have htr_γ : lam + lam⁻¹ = Matrix.trace γR.1 := by
      rw [hlam_tr, hB_eq_sl, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    exact ⟨M, lam, hequiv, hlam_abs, hlam_tr,
      by rw [hM_real]; exact finrank_ker_transpose_sub_smul_eq_one γR hlam_abs hlam_ne htr_γ
          (Or.inl rfl),
      by rw [hM_real]; exact finrank_ker_transpose_sub_smul_eq_one γR hlam_abs hlam_ne htr_γ
          (Or.inr rfl)⟩

/-- **Unconditional genus-$1$ Hubert–Lanneau trace-field property**: every flat torus has Veech
group conjugate in $\mathrm{SL}_2(\mathbb{R})$ to $\mathrm{SL}_2(\mathbb{Z})$, hence trace field
$\bot = \mathbb{Q} \le \mathbb{Q}(1)$ realized by the $1 \times 1$ identity Thurston–Veech
intersection matrix. -/
theorem hubertLanneauTraceFieldProperty_torus {X : Type*} (p : X → TorusPeriodCone) :
    HubertLanneauTraceFieldProperty (fun x ↦ torusTranslationStructure (p x)) := by
  intro x _
  let P₀ : SL(2, ℝ) := torusUnitPeriodMatrix (p x)
  have htr_bot : traceField (translationVeechGroup (torusTranslationStructure (p x))) = ⊥ := by
    rw [translationVeechGroup_torusTranslationStructure, le_antisymm_iff]
    refine ⟨?_, bot_le⟩
    rw [traceField_def, Subfield.closure_le]
    rintro t ⟨B, rfl⟩
    obtain ⟨γ, hγ, hB_eq⟩ := B.2
    have htr_eq : Matrix.trace B.1.1 = Matrix.trace γ.1 := by
      have h1 : B.1 = P₀ * γ * P₀⁻¹ := by
        simpa [ConjAct.toConjAct_smul, mul_assoc] using hB_eq.symm
      rw [h1, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
        inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    change Matrix.trace B.1.1 ∈ (⊥ : Subfield ℝ)
    rw [htr_eq]
    have hmem : Matrix.trace γ.1 ∈ traceField (specialLinearIntSubgroup 2) :=
      trace_mem_traceField hγ
    rwa [traceField_specialLinearIntSubgroup_two_eq_bot] at hmem
  refine ⟨1, 1, ![1], ![1], 1, 1, ![1], fun i ↦ by fin_cases i; norm_num,
    fun h0 ↦ one_ne_zero (congrFun h0 0), ?_, by rw [htr_bot]; exact bot_le⟩
  ext i; fin_cases i; simp

/-- Discontinuous family of flat tori indexed by `t : ℝ`, equal to the unit-area
`gaussianTorusTranslationStructure` at `t = 0` (`cylinderAreas = {1}`) and scaled by `2` for
`t ≠ 0` (`cylinderAreas = {4}`). -/
def discontinuousTorusFamily (t : ℝ) :
    TranslationStructure GaussianTorus (fun _ : Fin 1 ↦ torusProj 0) (![0] : Fin 1 → ℕ) :=
  if t = 0 then gaussianTorusTranslationStructure
  else scaleTranslationStructure gaussianTorusTranslationStructure ⟨2, two_pos⟩

/-- Definitional formula for `Dynamics.discontinuousTorusFamily`. -/
lemma discontinuousTorusFamily_def (t : ℝ) :
    discontinuousTorusFamily t =
      if t = 0 then gaussianTorusTranslationStructure
      else scaleTranslationStructure gaussianTorusTranslationStructure ⟨2, two_pos⟩ := rfl

/-- Negative `[Nontrivial]` witness: `Dynamics.CylinderOpenPersistenceProperty` fails on `ℝ` for the
discontinuous jump family `Dynamics.discontinuousTorusFamily`. -/
theorem not_cylinderOpenPersistenceProperty_discontinuousTorusFamily :
    ¬ CylinderOpenPersistenceProperty (fun _ : ℝ ↦ (1 : ℝ)) discontinuousTorusFamily := by
  intro hpersist
  let y₀ : unitAreaLocus (fun _ : ℝ ↦ (1 : ℝ)) := ⟨0, rfl⟩
  have h1_mem : (1 : ℝ) ∈ cylinderAreas (discontinuousTorusFamily y₀.1) := by
    simp [y₀, discontinuousTorusFamily_def, cylinderAreas_gaussianTorusTranslationStructure]
  have hev := hpersist y₀ 1 h1_mem 1 one_pos
  have hcont : Continuous (fun t : ℝ ↦ (⟨t, rfl⟩ : unitAreaLocus (fun _ : ℝ ↦ (1 : ℝ)))) :=
    Continuous.subtype_mk continuous_id (fun _ ↦ rfl)
  have hev_real : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ∃ a' ∈ cylinderAreas (discontinuousTorusFamily t), 0 < a' ∧ |a' - 1| < 1 :=
    hcont.continuousAt.tendsto hev
  obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_real
  have hdist : dist (ε / 2) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]
    linarith
  obtain ⟨a', ha'_mem, _, ha'_lt⟩ := hball hdist
  have hne : ε / 2 ≠ 0 := (half_pos hε_pos).ne'
  simp only [discontinuousTorusFamily_def, hne, ↓reduceIte] at ha'_mem
  have hdet4 : 0 < ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  rw [cylinderAreas_of_linearDeform hdet4
      (scaleTranslationStructure_isLinearlyDeformedBy gaussianTorusTranslationStructure
        ⟨2, two_pos⟩),
    cylinderAreas_gaussianTorusTranslationStructure] at ha'_mem
  obtain ⟨w, hw, rfl⟩ := ha'_mem
  rw [Set.mem_singleton_iff] at hw
  subst hw
  have hdet_eq : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 4 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
  rw [hdet_eq] at ha'_lt
  norm_num at ha'_lt

end GenusOneProofs

end Dynamics
end
