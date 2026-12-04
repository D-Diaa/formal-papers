module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.Summability
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusDirac.Basic
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusRepresentation.GaugeAction
public import TauCeti.NoncommutativeGeometry.SmoothTorus.Derivation

import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusDirac.Spectral
import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.TorusRepresentation.Fejer

/-!
# Equivariant Spectral Triple and Compact Quantum Metric on the Noncommutative Torus

This module unites the covariant left regular representation `leftRegularRep θ` and
$C^*$-completion `cstarSubalgebra θ` of `TauCeti.SmoothNoncommutativeTorus θ` with the flat spinor
Dirac operator `flatDirac` on `SpinorHilbert` to establish (all under standard Lean axioms):

1. **Spinor representation and exact Dirac commutator**: the diagonal `⋆`-representation
   `spinorRep θ` preserves `flatDirac.domain`, is `flatDirac`-Lipschitz for every
   `a : SmoothNoncommutativeTorus θ`, and has extended commutator
   `[D_θ, π_θ(a)]_ext =`
   `spinorOffDiagCLM (-I • λ_θ(δ₁ a - I • δ₂ a)) (-I • λ_θ(δ₁ a + I • δ₂ a))`
   satisfying the sharp two-sided Lip-norm inequalities
   `max (cstarNorm θ (δ₁ a)) (cstarNorm θ (δ₂ a)) ≤ ‖[D_θ, π_θ(a)]_ext‖` and
   `‖[D_θ, π_θ(a)]_ext‖ ≤ cstarNorm θ (δ₁ a) + cstarNorm θ (δ₂ a)`.
2. **Two-summable compact even spectral triple**: `smoothEvenSpectralTriple θ` packages
   `(𝒜_θ, H_θ, π_θ, D_θ, γ_θ)` as a `(2, ∞)`-summable (and `2p`-Schatten summable for all
   `p > 1`, yet not `2`-Schatten summable) compact even spectral triple whose resolvent weight
   `(I + D_θ²)⁻¹` acts diagonally on both spinor components with eigenvalue
   `(1 + 4π² (x₁² + x₂²))⁻¹`.
3. **Compact quantum metric space on $A_\theta$**: Connes's extended Lip-seminorm
   `torusLipSeminorm θ` on `cstarSubalgebra θ` induced by `cstarSpinorInclusion θ` satisfies the
   Leibniz inequality, vanishes on scalars, has norm-dense Lipschitz submodule containing
   `Set.range (toCStarSubalgebra θ)`, satisfies the radius-`1/2` centering estimate
   `‖T - vacuumState θ T • 1‖ ≤ 1 / 2` on its closed Lip-unit ball, has norm-totally bounded
   centered self-adjoint Lip-unit ball, and makes `(cstarSubalgebra θ, torusLipSeminorm θ)` a
   compact quantum metric space of state-space diameter at most `1`.
4. **Non-vacuity witnesses**: positive/finite vs infinite (`= ⊤`) values of
   `torusLipSeminorm θ` on `cstarSubalgebra θ`, and explicit state separation
   `(4π)⁻¹ ≤ ρ_{L_θ}(ω_ξ, τ̃_θ) ≤ 1` between a two-mode superposition vector state and
   `vacuumState θ`.

## Main declarations

* `TauCeti.SmoothNoncommutativeTorus.spinorRep`,
  `TauCeti.SmoothNoncommutativeTorus.isOperatorLipschitz_spinorRep`,
  `TauCeti.SmoothNoncommutativeTorus.commutatorCLM_spinorRep`
* `TauCeti.SmoothNoncommutativeTorus.smoothEvenSpectralTriple`,
  `TauCeti.SmoothNoncommutativeTorus.commutator_smoothEvenSpectralTriple`,
  `TauCeti.SmoothNoncommutativeTorus.max_cstarNorm_derivation_le_norm_commutator`,
  `TauCeti.SmoothNoncommutativeTorus.norm_commutator_le_add_cstarNorm_derivation`,
  `TauCeti.SmoothNoncommutativeTorus.isTwoInftySummable_smoothEvenSpectralTriple`,
  `TauCeti.SmoothNoncommutativeTorus.isTwoSchattenSummable_smoothEvenSpectralTriple`
* `TauCeti.SmoothNoncommutativeTorus.cstarSpinorInclusion`,
  `TauCeti.SmoothNoncommutativeTorus.torusLipSeminorm`,
  `TauCeti.SmoothNoncommutativeTorus.dense_lipschitzSubmodule_torusLipSeminorm`,
  `TauCeti.SmoothNoncommutativeTorus.norm_sub_vacuumState_smul_one_le_half`,
  `TauCeti.SmoothNoncommutativeTorus.totallyBounded_centeredSelfAdjointUnitBall_torusLipSeminorm`,
  `TauCeti.SmoothNoncommutativeTorus.isCompactQuantumMetric_torusLipSeminorm`,
  `TauCeti.SmoothNoncommutativeTorus.mongeKantorovichEDist_torusLipSeminorm_le_one`
* `TauCeti.SmoothNoncommutativeTorus.exists_torusLipSeminorm_eq_top`,
  `TauCeti.SmoothNoncommutativeTorus.firstModeSuperpositionState`,
  `TauCeti.SmoothNoncommutativeTorus.exists_states_mongeKantorovichEDist_pos_and_le_one`
-/

public section
noncomputable section

open Complex Filter Set Topology WeakDual CStarAlgebra
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp

namespace TauCeti.SmoothNoncommutativeTorus

/-! ### 1. Spinor Representation, Dirac Commutator, and Even Spectral Triple on $\mathcal{A}_\theta$
-/

section SmoothSpectralTriple
variable (θ : ℝ)

/-- The diagonal unital `⋆`-representation $\pi_\theta(a) = \lambda_\theta(a) \oplus
\lambda_\theta(a)$ of `SmoothNoncommutativeTorus θ` on `SpinorHilbert`. -/
def spinorRep : SmoothNoncommutativeTorus θ →⋆ₐ[ℂ] SpinorHilbert →L[ℂ] SpinorHilbert :=
  spinorDiagStarAlgHom.comp (leftRegularRep θ)

/-- Definitional factorization `spinorRep θ = spinorDiagStarAlgHom.comp (leftRegularRep θ)`. -/
theorem spinorRep_def :
    spinorRep θ = spinorDiagStarAlgHom.comp (leftRegularRep θ) := by rw [spinorRep]

variable {θ}

/-- Action of `spinorRep θ` on `a : SmoothNoncommutativeTorus θ` as the block-diagonal operator
`spinorDiagCLM (leftRegularRep θ a)`. -/
@[simp, grind =] theorem spinorRep_apply (a : SmoothNoncommutativeTorus θ) :
    spinorRep θ a = spinorDiagCLM (leftRegularRep θ a) := by
  rw [spinorRep_def, StarAlgHom.comp_apply, spinorDiagStarAlgHom_apply]

/-- Spinor-component evaluation of `spinorRep θ a` on `ξ : SpinorHilbert`. -/
@[grind =] theorem spinorRep_apply_spinor (a : SmoothNoncommutativeTorus θ) (ξ : SpinorHilbert) :
    spinorRep θ a ξ = WithLp.toLp 2 (leftRegularRep θ a ξ.fst, leftRegularRep θ a ξ.snd) := by
  rw [spinorRep_apply, spinorDiagCLM_apply]

/-- The spinor representation preserves the $C^*$-norm `cstarNorm θ`. -/
@[grind =] theorem norm_spinorRep (a : SmoothNoncommutativeTorus θ) :
    ‖spinorRep θ a‖ = cstarNorm θ a := by
  rw [spinorRep_apply, norm_spinorDiagCLM, norm_leftRegularRep]

/-- `spinorRep θ` is injective for every `θ : ℝ`. -/
theorem spinorRep_injective : Function.Injective (spinorRep θ) := fun a b hab ↦
  leftRegularRep_injective <| ContinuousLinearMap.ext fun u ↦ by
    simpa [spinorRep_apply_spinor] using
      congrArg WithLp.fst (congrFun (congrArg DFunLike.coe hab) (WithLp.toLp 2 (u, 0)))

/-- The chiral holomorphic derivation combination $\delta_1(a) - i \delta_2(a)$ in
$\mathcal{A}_\theta$. -/
def chiralDerivationNeg (a : SmoothNoncommutativeTorus θ) : SmoothNoncommutativeTorus θ :=
  (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a -
    I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a

/-- Definitional formula for `chiralDerivationNeg`. -/
theorem chiralDerivationNeg_def (a : SmoothNoncommutativeTorus θ) :
    chiralDerivationNeg a =
      (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a -
        I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a := by
  rw [chiralDerivationNeg]

/-- The chiral anti-holomorphic derivation combination $\delta_1(a) + i \delta_2(a)$ in
$\mathcal{A}_\theta$. -/
def chiralDerivationPos (a : SmoothNoncommutativeTorus θ) : SmoothNoncommutativeTorus θ :=
  (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a +
    I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a

/-- Definitional formula for `chiralDerivationPos`. -/
theorem chiralDerivationPos_def (a : SmoothNoncommutativeTorus θ) :
    chiralDerivationPos a =
      (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a +
        I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a := by
  rw [chiralDerivationPos]

/-- Fourier coefficient formula for `(-I) • chiralDerivationNeg a`. -/
@[grind =] theorem coeff_neg_I_smul_chiralDerivationNeg
    (a : SmoothNoncommutativeTorus θ) (y : ℤ × ℤ) :
    ((-I) • chiralDerivationNeg a).coeff y =
      2 * Real.pi * ((y.1 : ℂ) - I * y.2) * a.coeff y := by
  rw [chiralDerivationNeg_def, coeff_smul, Pi.smul_apply, coeff_sub, Pi.sub_apply,
    coeff_smul, Pi.smul_apply, coeff_derivation₁, coeff_derivation₂, smul_eq_mul, smul_eq_mul]
  calc (-I) * (2 * (Real.pi : ℂ) * I * y.1 * a.coeff y -
          I * (2 * Real.pi * I * y.2 * a.coeff y))
      = (-I * I) * (2 * (Real.pi : ℂ) * ((y.1 : ℂ) - I * y.2) * a.coeff y) := by ring
    _ = 2 * (Real.pi : ℂ) * ((y.1 : ℂ) - I * y.2) * a.coeff y := by
        rw [neg_mul, I_mul_I, neg_neg, one_mul]

/-- Fourier coefficient formula for `(-I) • chiralDerivationPos a`. -/
@[grind =] theorem coeff_neg_I_smul_chiralDerivationPos
    (a : SmoothNoncommutativeTorus θ) (y : ℤ × ℤ) :
    ((-I) • chiralDerivationPos a).coeff y =
      2 * Real.pi * ((y.1 : ℂ) + I * y.2) * a.coeff y := by
  rw [chiralDerivationPos_def, coeff_smul, Pi.smul_apply, coeff_add, Pi.add_apply,
    coeff_smul, Pi.smul_apply, coeff_derivation₁, coeff_derivation₂, smul_eq_mul, smul_eq_mul]
  calc (-I) * (2 * (Real.pi : ℂ) * I * y.1 * a.coeff y +
          I * (2 * Real.pi * I * y.2 * a.coeff y))
      = (-I * I) * (2 * (Real.pi : ℂ) * ((y.1 : ℂ) + I * y.2) * a.coeff y) := by ring
    _ = 2 * (Real.pi : ℂ) * ((y.1 : ℂ) + I * y.2) * a.coeff y := by
        rw [neg_mul, I_mul_I, neg_neg, one_mul]

private lemma chiral_convolution_leibniz_fst (a : SmoothNoncommutativeTorus θ)
    (ξ : flatDirac.domain) (x : ℤ × ℤ) :
    (2 * Real.pi * ((x.1 : ℂ) - I * x.2)) * leftRegularRep θ a (ξ : SpinorHilbert).snd x =
      (leftRegularRep θ ((-I) • chiralDerivationNeg a) (ξ : SpinorHilbert).snd +
        leftRegularRep θ a (flatDirac ξ).fst) x := by
  rw [lp.coeFn_add, Pi.add_apply, leftRegularRep_apply_coe, leftRegularRep_apply_coe,
    leftRegularRep_apply_coe, ← tsum_mul_left,
    ← (summable_leftRegularRep_term _ _ x).tsum_add (summable_leftRegularRep_term _ _ x)]
  refine tsum_congr fun y ↦ ?_
  rw [coeff_neg_I_smul_chiralDerivationNeg, flatDirac_apply_fst]
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

private lemma chiral_convolution_leibniz_snd (a : SmoothNoncommutativeTorus θ)
    (ξ : flatDirac.domain) (x : ℤ × ℤ) :
    (2 * Real.pi * ((x.1 : ℂ) + I * x.2)) * leftRegularRep θ a (ξ : SpinorHilbert).fst x =
      (leftRegularRep θ ((-I) • chiralDerivationPos a) (ξ : SpinorHilbert).fst +
        leftRegularRep θ a (flatDirac ξ).snd) x := by
  rw [lp.coeFn_add, Pi.add_apply, leftRegularRep_apply_coe, leftRegularRep_apply_coe,
    leftRegularRep_apply_coe, ← tsum_mul_left,
    ← (summable_leftRegularRep_term _ _ x).tsum_add (summable_leftRegularRep_term _ _ x)]
  refine tsum_congr fun y ↦ ?_
  rw [coeff_neg_I_smul_chiralDerivationPos, flatDirac_apply_snd]
  simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

/-- Every smooth element `a : SmoothNoncommutativeTorus θ` preserves `flatDirac.domain` under
`spinorRep θ`. -/
theorem spinorRep_mem_flatDirac_domain (a : SmoothNoncommutativeTorus θ) (ξ : flatDirac.domain) :
    spinorRep θ a (ξ : SpinorHilbert) ∈ flatDirac.domain := by
  rw [mem_flatDirac_domain_iff_memℓp]
  refine ⟨?_, ?_⟩
  · convert lp.memℓp
      (leftRegularRep θ ((-I) • chiralDerivationNeg a) (ξ : SpinorHilbert).snd +
        leftRegularRep θ a (flatDirac ξ).fst) using 1
    ext x
    rw [spinorRep_apply_spinor, WithLp.toLp_snd]
    exact chiral_convolution_leibniz_fst a ξ x
  · convert lp.memℓp
      (leftRegularRep θ ((-I) • chiralDerivationPos a) (ξ : SpinorHilbert).fst +
        leftRegularRep θ a (flatDirac ξ).snd) using 1
    ext x
    rw [spinorRep_apply_spinor, WithLp.toLp_fst]
    exact chiral_convolution_leibniz_snd a ξ x

/-- The bounded off-diagonal commutator operator associated with `a : SmoothNoncommutativeTorus θ`,
sending `(ξ₊, ξ₋)` to
`(-i λ_θ(δ₁ a - i δ₂ a) ξ₋, -i λ_θ(δ₁ a + i δ₂ a) ξ₊)`. -/
def diracCommutatorModel (a : SmoothNoncommutativeTorus θ) :
    SpinorHilbert →L[ℂ] SpinorHilbert :=
  spinorOffDiagCLM ((-I) • leftRegularRep θ (chiralDerivationNeg a))
    ((-I) • leftRegularRep θ (chiralDerivationPos a))

/-- Definitional formula for `diracCommutatorModel`. -/
theorem diracCommutatorModel_def (a : SmoothNoncommutativeTorus θ) :
    diracCommutatorModel a =
      spinorOffDiagCLM ((-I) • leftRegularRep θ (chiralDerivationNeg a))
        ((-I) • leftRegularRep θ (chiralDerivationPos a)) := by
  rw [diracCommutatorModel]

private lemma flatDirac_spinorRep_sub_eq_diracCommutatorModel (a : SmoothNoncommutativeTorus θ)
    (ξ : flatDirac.domain) :
    flatDirac ⟨spinorRep θ a (ξ : SpinorHilbert), spinorRep_mem_flatDirac_domain a ξ⟩ -
        spinorRep θ a (flatDirac ξ) =
      diracCommutatorModel a (ξ : SpinorHilbert) := by
  refine spinor_ext ?_ ?_
  · refine lp.ext (funext fun x ↦ ?_)
    have hfst_sub : (flatDirac ⟨spinorRep θ a (ξ : SpinorHilbert),
          spinorRep_mem_flatDirac_domain a ξ⟩ - spinorRep θ a (flatDirac ξ)).fst =
        (flatDirac ⟨spinorRep θ a (ξ : SpinorHilbert),
          spinorRep_mem_flatDirac_domain a ξ⟩).fst - (spinorRep θ a (flatDirac ξ)).fst := rfl
    rw [hfst_sub, lp.coeFn_sub, Pi.sub_apply, flatDirac_apply_fst,
      show (⟨spinorRep θ a (ξ : SpinorHilbert), spinorRep_mem_flatDirac_domain a ξ⟩ :
        flatDirac.domain).1 = spinorRep θ a (ξ : SpinorHilbert) from rfl,
      spinorRep_apply, spinorDiagCLM_snd, spinorDiagCLM_fst,
      chiral_convolution_leibniz_fst a ξ x, lp.coeFn_add, Pi.add_apply, add_sub_cancel_right,
      diracCommutatorModel_def, spinorOffDiagCLM_fst, ← map_smul]
  · refine lp.ext (funext fun x ↦ ?_)
    have hsnd_sub : (flatDirac ⟨spinorRep θ a (ξ : SpinorHilbert),
          spinorRep_mem_flatDirac_domain a ξ⟩ - spinorRep θ a (flatDirac ξ)).snd =
        (flatDirac ⟨spinorRep θ a (ξ : SpinorHilbert),
          spinorRep_mem_flatDirac_domain a ξ⟩).snd - (spinorRep θ a (flatDirac ξ)).snd := rfl
    rw [hsnd_sub, lp.coeFn_sub, Pi.sub_apply, flatDirac_apply_snd,
      show (⟨spinorRep θ a (ξ : SpinorHilbert), spinorRep_mem_flatDirac_domain a ξ⟩ :
        flatDirac.domain).1 = spinorRep θ a (ξ : SpinorHilbert) from rfl,
      spinorRep_apply, spinorDiagCLM_fst, spinorDiagCLM_snd,
      chiral_convolution_leibniz_snd a ξ x, lp.coeFn_add, Pi.add_apply, add_sub_cancel_right,
      diracCommutatorModel_def, spinorOffDiagCLM_snd, ← map_smul]

/-- For every `a : SmoothNoncommutativeTorus θ`, `spinorRep θ a` is `flatDirac`-Lipschitz. -/
theorem isOperatorLipschitz_spinorRep (a : SmoothNoncommutativeTorus θ) :
    flatDirac.IsOperatorLipschitz (spinorRep θ a) := by
  rw [LinearPMap.isOperatorLipschitz_iff]
  refine ⟨spinorRep_mem_flatDirac_domain a, ‖diracCommutatorModel a‖, norm_nonneg _,
    fun ξ ↦ ?_⟩
  rw [flatDirac_spinorRep_sub_eq_diracCommutatorModel a ξ]
  exact (diracCommutatorModel a).le_opNorm (ξ : SpinorHilbert)

/-- Exact formula for `[D_θ, π_θ(a)]_ext` on `SpinorHilbert` in terms of `derivation₁` and
`derivation₂`. -/
theorem commutatorCLM_spinorRep (a : SmoothNoncommutativeTorus θ)
    (h : flatDirac.IsOperatorLipschitz (spinorRep θ a)) :
    flatDirac.commutatorCLM isSelfAdjoint_flatDirac.dense_domain h =
      spinorOffDiagCLM
        ((-I) • leftRegularRep θ
          ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a -
            I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a))
        ((-I) • leftRegularRep θ
          ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a +
            I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a)) := by
  rw [← chiralDerivationNeg_def, ← chiralDerivationPos_def, ← diracCommutatorModel_def]
  exact (flatDirac.commutatorCLM_unique isSelfAdjoint_flatDirac.dense_domain h fun ξ ↦
    (flatDirac_spinorRep_sub_eq_diracCommutatorModel a ξ).symm)

variable (θ) in
/-- The **flat spinor even spectral triple** $(\mathcal{A}_\theta, H_\theta, \pi_\theta, D_\theta,
\gamma_\theta)$ over `SmoothNoncommutativeTorus θ`. -/
def smoothEvenSpectralTriple : EvenSpectralTriple (SmoothNoncommutativeTorus θ) SpinorHilbert where
  toSpectralTriple := SpectralTriple.ofHasCompactResolvent (spinorRep θ).toNonUnitalStarAlgHom
    flatDirac isSelfAdjoint_flatDirac isOperatorLipschitz_spinorRep hasCompactResolvent_flatDirac
  grading := spinorGrading
  isSelfAdjoint_grading := isSelfAdjoint_spinorGrading
  grading_mul_grading := spinorGrading_mul_spinorGrading
  commute_grading_rep a := by
    change Commute spinorGrading (spinorRep θ a)
    rw [spinorRep_apply]
    exact commute_spinorGrading_spinorDiagCLM (leftRegularRep θ a)
  grading_mem_domain := grading_mem_flatDirac_domain
  dirac_grading := flatDirac_spinorGrading

/-- Underlying odd spectral triple of `smoothEvenSpectralTriple θ`. -/
theorem smoothEvenSpectralTriple_toSpectralTriple :
    (smoothEvenSpectralTriple θ).toSpectralTriple =
      SpectralTriple.ofHasCompactResolvent (spinorRep θ).toNonUnitalStarAlgHom
        flatDirac isSelfAdjoint_flatDirac isOperatorLipschitz_spinorRep
        hasCompactResolvent_flatDirac := by
  rw [smoothEvenSpectralTriple]

/-- Representation of `smoothEvenSpectralTriple θ` evaluated at
`a : SmoothNoncommutativeTorus θ`. -/
@[simp] theorem smoothEvenSpectralTriple_rep_apply (a : SmoothNoncommutativeTorus θ) :
    (smoothEvenSpectralTriple θ).rep a = spinorRep θ a := by
  rw [smoothEvenSpectralTriple]; rfl

/-- The Dirac operator of `smoothEvenSpectralTriple θ` is `flatDirac`. -/
@[simp] theorem smoothEvenSpectralTriple_dirac :
    (smoothEvenSpectralTriple θ).dirac = flatDirac := by
  rw [smoothEvenSpectralTriple]; rfl

/-- The chiral grading operator of `smoothEvenSpectralTriple θ` is `spinorGrading`. -/
@[simp] theorem smoothEvenSpectralTriple_grading :
    (smoothEvenSpectralTriple θ).grading = spinorGrading := by
  rw [smoothEvenSpectralTriple]

/-- `smoothEvenSpectralTriple θ` is a compact spectral triple
(`flatDirac` has compact resolvent). -/
theorem isCompact_smoothEvenSpectralTriple :
    (smoothEvenSpectralTriple θ).toSpectralTriple.IsCompact := by
  rw [SpectralTriple.isCompact_iff, smoothEvenSpectralTriple_dirac]
  exact hasCompactResolvent_flatDirac

/-- The positive resolvent weight `(I + D_θ²)⁻¹` of `smoothEvenSpectralTriple θ` acts diagonally
on both spinor components with eigenvalue `(1 + 4π² (x₁² + x₂²))⁻¹` at `x ∈ ℤ × ℤ`. -/
theorem resolventWeight_smoothEvenSpectralTriple :
    (smoothEvenSpectralTriple θ).toSpectralTriple.resolventWeight =
      spinorDiagCLM (lp.diagonalCLM invOneAddLaplacianSeq) := by
  rw [SpectralTriple.resolventWeight_def, smoothEvenSpectralTriple_dirac, invOneAddSq_flatDirac]

/-- `smoothEvenSpectralTriple θ` is `(2, ∞)`-summable (its resolvent weight lies in the
Dixmier–Macaev logarithmic ideal $\mathcal{L}^{(1,\infty)}(H_\theta)$). -/
theorem isTwoInftySummable_smoothEvenSpectralTriple :
    (smoothEvenSpectralTriple θ).IsTwoInftySummable := by
  rw [EvenSpectralTriple.isTwoInftySummable_def, SpectralTriple.isTwoInftySummable_def,
    SpectralTriple.resolventWeight_def, smoothEvenSpectralTriple_dirac]
  exact ⟨isCompact_smoothEvenSpectralTriple, invOneAddSq_flatDirac_mem_logarithmic⟩

/-- `smoothEvenSpectralTriple θ` is `2p`-Schatten summable for every `p > 1`. -/
theorem isTwoSchattenSummable_smoothEvenSpectralTriple {p : ℝ} (hp1 : 1 ≤ p) (hp : 1 < p) :
    (smoothEvenSpectralTriple θ).IsTwoSchattenSummable p hp1 := by
  rw [EvenSpectralTriple.isTwoSchattenSummable_def, SpectralTriple.isTwoSchattenSummable_def,
    SpectralTriple.resolventWeight_def, smoothEvenSpectralTriple_dirac]
  exact ⟨isCompact_smoothEvenSpectralTriple, invOneAddSq_flatDirac_mem_schatten hp1 hp⟩

/-- Sharpness of two-dimensional summability: `smoothEvenSpectralTriple θ` is **not** `2`-Schatten
summable (`p = 1`). -/
theorem not_isTwoSchattenSummable_one_smoothEvenSpectralTriple :
    ¬ (smoothEvenSpectralTriple θ).IsTwoSchattenSummable 1 le_rfl := by
  rw [EvenSpectralTriple.isTwoSchattenSummable_def, SpectralTriple.isTwoSchattenSummable_def,
    SpectralTriple.resolventWeight_def, smoothEvenSpectralTriple_dirac,
    OperatorIdealFamily.mem_finiteSubmodule_schatten_iff, ← NNReal.summable_coe]
  rintro ⟨-, hsum⟩
  have htr : flatDirac.invOneAddSq ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge
        SpinorHilbert SpinorHilbert).finiteSubmodule := by
    rw [OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff, ← NNReal.summable_coe]
    exact hsum.congr fun n ↦ by rw [NNReal.coe_rpow, Real.rpow_one]
  exact invOneAddSq_flatDirac_notMem_traceClass htr

/-- Operator formula for the extended commutator `[D_θ, π_θ(a)]_ext` of
`smoothEvenSpectralTriple θ`. -/
theorem commutator_smoothEvenSpectralTriple (a : SmoothNoncommutativeTorus θ) :
    (smoothEvenSpectralTriple θ).toSpectralTriple.commutator a =
      spinorOffDiagCLM
        ((-I) • leftRegularRep θ
          ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a -
            I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a))
        ((-I) • leftRegularRep θ
          ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a +
            I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a)) := by
  rw [smoothEvenSpectralTriple_toSpectralTriple, SpectralTriple.commutator_def]
  exact commutatorCLM_spinorRep a _

/-- Spinor evaluation formula for `[D_θ, π_θ(a)]_ext (ξ₊, ξ₋)`. -/
theorem commutator_smoothEvenSpectralTriple_apply (a : SmoothNoncommutativeTorus θ)
    (ξ : SpinorHilbert) :
    (smoothEvenSpectralTriple θ).toSpectralTriple.commutator a ξ =
      WithLp.toLp 2
        ((-I) • leftRegularRep θ
            ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a -
              I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a) ξ.snd,
         (-I) • leftRegularRep θ
            ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a +
              I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a)
            ξ.fst) := by
  rw [commutator_smoothEvenSpectralTriple, spinorOffDiagCLM_apply]
  rfl

/-- Exact operator-norm formula for `[D_θ, π_θ(a)]_ext` in terms of `cstarNorm θ`. -/
theorem norm_commutator_smoothEvenSpectralTriple (a : SmoothNoncommutativeTorus θ) :
    ‖(smoothEvenSpectralTriple θ).toSpectralTriple.commutator a‖ =
      max (cstarNorm θ ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a -
            I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a))
        (cstarNorm θ ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a +
            I • (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a)) := by
  rw [commutator_smoothEvenSpectralTriple, norm_spinorOffDiagCLM, norm_smul, norm_smul,
    norm_neg, norm_I, one_mul, one_mul, norm_leftRegularRep, norm_leftRegularRep]

/-- **Lower Lip-norm inequality** on $\mathcal{A}_\theta$:
`max (‖δ₁ a‖_{C*,θ}) (‖δ₂ a‖_{C*,θ}) ≤ ‖[D_θ, π_θ(a)]_ext‖`. -/
theorem max_cstarNorm_derivation_le_norm_commutator (a : SmoothNoncommutativeTorus θ) :
    max (cstarNorm θ ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a))
        (cstarNorm θ ((derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a)) ≤
      ‖(smoothEvenSpectralTriple θ).toSpectralTriple.commutator a‖ := by
  set d₁ : SmoothNoncommutativeTorus θ :=
    (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a
  set d₂ : SmoothNoncommutativeTorus θ :=
    (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a
  rw [norm_commutator_smoothEvenSpectralTriple]
  set M := max (cstarNorm θ (d₁ - I • d₂)) (cstarNorm θ (d₁ + I • d₂))
  refine max_le ?_ ?_
  · have hd₁ : d₁ = ((2 : ℂ)⁻¹) • ((d₁ - I • d₂) + (d₁ + I • d₂)) := by
      rw [show (d₁ - I • d₂) + (d₁ + I • d₂) = (2 : ℂ) • d₁ by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    calc cstarNorm θ d₁
        = ‖(2 : ℂ)⁻¹‖ * cstarNorm θ ((d₁ - I • d₂) + (d₁ + I • d₂)) := by
            conv_lhs => rw [hd₁]
            rw [cstarNorm_smul]
      _ ≤ 2⁻¹ * (cstarNorm θ (d₁ - I • d₂) + cstarNorm θ (d₁ + I • d₂)) := by
            rw [norm_inv, Complex.norm_ofNat]
            exact mul_le_mul_of_nonneg_left (cstarNorm_add_le _ _) (by positivity)
      _ ≤ M := by
            linarith [le_max_left (cstarNorm θ (d₁ - I • d₂)) (cstarNorm θ (d₁ + I • d₂)),
              le_max_right (cstarNorm θ (d₁ - I • d₂)) (cstarNorm θ (d₁ + I • d₂))]
  · have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    have hd₂ : d₂ = ((2 * I : ℂ)⁻¹) • ((d₁ + I • d₂) - (d₁ - I • d₂)) := by
      rw [show (d₁ + I • d₂) - (d₁ - I • d₂) = (2 * I : ℂ) • d₂ by
        rw [mul_smul, two_smul]; abel, smul_smul, inv_mul_cancel₀ h2I, one_smul]
    have hnorm_inv : ‖(2 * I : ℂ)⁻¹‖ = 2⁻¹ := by simp
    calc cstarNorm θ d₂
        = 2⁻¹ * cstarNorm θ ((d₁ + I • d₂) - (d₁ - I • d₂)) := by
            conv_lhs => rw [hd₂]
            rw [cstarNorm_smul, hnorm_inv]
      _ ≤ 2⁻¹ * (cstarNorm θ (d₁ + I • d₂) + cstarNorm θ (d₁ - I • d₂)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa only [sub_eq_add_neg, cstarNorm_neg] using
              cstarNorm_add_le (d₁ + I • d₂) (-(d₁ - I • d₂))
      _ ≤ M := by
            linarith [le_max_left (cstarNorm θ (d₁ - I • d₂)) (cstarNorm θ (d₁ + I • d₂)),
              le_max_right (cstarNorm θ (d₁ - I • d₂)) (cstarNorm θ (d₁ + I • d₂))]

/-- **Upper Lip-norm inequality** on $\mathcal{A}_\theta$:
`‖[D_θ, π_θ(a)]_ext‖ ≤ ‖δ₁ a‖_{C*,θ} + ‖δ₂ a‖_{C*,θ}`. -/
theorem norm_commutator_le_add_cstarNorm_derivation (a : SmoothNoncommutativeTorus θ) :
    ‖(smoothEvenSpectralTriple θ).toSpectralTriple.commutator a‖ ≤
      cstarNorm θ ((derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a) +
        cstarNorm θ ((derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a) := by
  set d₁ : SmoothNoncommutativeTorus θ :=
    (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a
  set d₂ : SmoothNoncommutativeTorus θ :=
    (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) a
  rw [norm_commutator_smoothEvenSpectralTriple]
  refine max_le ?_ ?_
  · calc cstarNorm θ (d₁ - I • d₂)
        = cstarNorm θ (d₁ + (-I) • d₂) := by rw [sub_eq_add_neg, neg_smul]
      _ ≤ cstarNorm θ d₁ + cstarNorm θ ((-I) • d₂) := cstarNorm_add_le _ _
      _ = cstarNorm θ d₁ + cstarNorm θ d₂ := by rw [cstarNorm_smul, norm_neg, norm_I, one_mul]
  · calc cstarNorm θ (d₁ + I • d₂)
        ≤ cstarNorm θ d₁ + cstarNorm θ (I • d₂) := cstarNorm_add_le _ _
      _ = cstarNorm θ d₁ + cstarNorm θ d₂ := by rw [cstarNorm_smul, norm_I, one_mul]

/-- Exact operator norm `2π √(x₁² + x₂²) ‖c‖` of the Dirac commutator
`[D_θ, π_θ(single x c)]_ext` on a single Fourier mode `single x c`. -/
@[simp, grind =] theorem norm_commutator_smoothEvenSpectralTriple_single
    (x : ℤ × ℤ) (c : ℂ) :
    ‖(smoothEvenSpectralTriple θ).toSpectralTriple.commutator (single x c)‖ =
      2 * Real.pi * Real.sqrt ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * ‖c‖ := by
  have hd₁ : (derivation₁ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (single x c) =
      (2 * Real.pi * I * x.1) • single x c := by rw [derivation₁_single, smul_single]
  have hd₂ : (derivation₂ θ : Module.End ℂ (SmoothNoncommutativeTorus θ)) (single x c) =
      (2 * Real.pi * I * x.2) • single x c := by rw [derivation₂_single, smul_single]
  rw [norm_commutator_smoothEvenSpectralTriple, hd₁, hd₂, smul_smul, ← sub_smul, ← add_smul,
    cstarNorm_smul, cstarNorm_smul, cstarNorm_single]
  have hneg : 2 * (Real.pi : ℂ) * I * x.1 - I * (2 * Real.pi * I * x.2) =
      (2 * Real.pi * I) * ((x.1 : ℂ) - I * x.2) := by ring
  have hpos : 2 * (Real.pi : ℂ) * I * x.1 + I * (2 * Real.pi * I * x.2) =
      (2 * Real.pi * I) * ((x.1 : ℂ) + I * x.2) := by ring
  have hnorm_neg : ‖(x.1 : ℂ) - I * x.2‖ = Real.sqrt ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) := by
    have hre : ((x.1 : ℂ) - I * x.2).re = x.1 := by simp
    have him : ((x.1 : ℂ) - I * x.2).im = -x.2 := by simp
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]; ring_nf
  have hnorm_pos : ‖(x.1 : ℂ) + I * x.2‖ = Real.sqrt ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) := by
    have hre : ((x.1 : ℂ) + I * x.2).re = x.1 := by simp
    have him : ((x.1 : ℂ) + I * x.2).im = x.2 := by simp
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]; ring_nf
  have hpi : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hneg, hpos, norm_mul (2 * Real.pi * I), norm_mul (2 * Real.pi * I),
    hpi, hnorm_neg, hnorm_pos, max_self]

end SmoothSpectralTriple

/-! ### 2. Connes's Extended Lip-Seminorm $L_\theta$ and Compact Quantum Metric Space on
$A_\theta$ -/

section TorusCompactQuantumMetric
variable (θ : ℝ)

/-- The diagonal unital `⋆`-inclusion $\iota_\theta \colon A_\theta \hookrightarrow
\mathcal{B}(H_\theta)$, $T \mapsto T \oplus T$. -/
def cstarSpinorInclusion :
    cstarSubalgebra θ →⋆ₐ[ℂ] SpinorHilbert →L[ℂ] SpinorHilbert :=
  spinorDiagStarAlgHom.comp (cstarSubalgebra θ).subtype

/-- Definitional formula for `cstarSpinorInclusion`. -/
theorem cstarSpinorInclusion_def :
    cstarSpinorInclusion θ = spinorDiagStarAlgHom.comp (cstarSubalgebra θ).subtype := by
  rw [cstarSpinorInclusion]

/-- **Connes's extended Lip-seminorm** $L_\theta = L_{D_\theta, \iota_\theta}$ on the
noncommutative two-torus $C^*$-algebra `cstarSubalgebra θ`. -/
def torusLipSeminorm : ExtendedLipSeminorm (cstarSubalgebra θ) :=
  connesExtendedLipSeminorm (cstarSpinorInclusion θ).toNonUnitalStarAlgHom isSelfAdjoint_flatDirac

/-- Definitional formula for `torusLipSeminorm`. -/
theorem torusLipSeminorm_def :
    torusLipSeminorm θ =
      connesExtendedLipSeminorm (cstarSpinorInclusion θ).toNonUnitalStarAlgHom
        isSelfAdjoint_flatDirac := by
  rw [torusLipSeminorm]

variable {θ}

/-- Evaluation of `cstarSpinorInclusion θ` on `T : cstarSubalgebra θ` as the block-diagonal
operator `spinorDiagCLM (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))`. -/
@[simp, grind =] theorem cstarSpinorInclusion_apply (T : cstarSubalgebra θ) :
    cstarSpinorInclusion θ T =
      spinorDiagCLM (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) := by
  rw [cstarSpinorInclusion_def, StarAlgHom.comp_apply, spinorDiagStarAlgHom_apply]; rfl

/-- Compatibility of `cstarSpinorInclusion θ` with `toCStarSubalgebra θ` and `spinorRep θ`. -/
@[grind =] theorem cstarSpinorInclusion_toCStarSubalgebra
    (a : SmoothNoncommutativeTorus θ) :
    cstarSpinorInclusion θ (toCStarSubalgebra θ a) = spinorRep θ a := by
  rw [cstarSpinorInclusion_apply, coe_toCStarSubalgebra, spinorRep_apply]

/-- `cstarSpinorInclusion θ` is isometric on `cstarSubalgebra θ`. -/
@[grind =] theorem norm_cstarSpinorInclusion (T : cstarSubalgebra θ) :
    ‖cstarSpinorInclusion θ T‖ = ‖T‖ := by
  rw [cstarSpinorInclusion_apply, norm_spinorDiagCLM]; rfl

/-- `torusLipSeminorm θ` satisfies the Leibniz inequality on `cstarSubalgebra θ`. -/
theorem isLeibniz_torusLipSeminorm : (torusLipSeminorm θ).IsLeibniz := by
  rw [torusLipSeminorm_def]
  exact isLeibniz_connesExtendedLipSeminorm _ isSelfAdjoint_flatDirac

/-- `torusLipSeminorm θ` vanishes on scalars (`torusLipSeminorm θ 1 = 0`). -/
theorem vanishesOnScalars_torusLipSeminorm : (torusLipSeminorm θ).VanishesOnScalars := by
  rw [torusLipSeminorm_def]
  exact vanishesOnScalars_connesExtendedLipSeminorm_of_map_one _ isSelfAdjoint_flatDirac
    (map_one (cstarSpinorInclusion θ))

/-- Connes's extended Lip-seminorm `torusLipSeminorm θ` vanishes at the identity `1`. -/
@[simp, grind =] theorem torusLipSeminorm_one : torusLipSeminorm θ 1 = 0 :=
  vanishesOnScalars_torusLipSeminorm

/-- Characterization of the Lipschitz domain of `torusLipSeminorm θ`: `torusLipSeminorm θ T < ⊤`
iff `spinorDiagCLM (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))` is
`flatDirac`-Lipschitz. -/
@[simp, grind =] theorem torusLipSeminorm_lt_top_iff {T : cstarSubalgebra θ} :
    torusLipSeminorm θ T < ⊤ ↔
      flatDirac.IsOperatorLipschitz
        (spinorDiagCLM (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))) := by
  rw [torusLipSeminorm_def, connesExtendedLipSeminorm_apply, connesLipENorm_lt_top_iff,
    StarAlgHom.coe_toNonUnitalStarAlgHom, cstarSpinorInclusion_apply]

/-- Evaluation of `torusLipSeminorm θ` on the image `toCStarSubalgebra θ a` of a smooth
element. -/
@[simp, grind =] theorem torusLipSeminorm_toCStarSubalgebra (a : SmoothNoncommutativeTorus θ) :
    torusLipSeminorm θ (toCStarSubalgebra θ a) =
      (‖(smoothEvenSpectralTriple θ).toSpectralTriple.commutator a‖₊ : ℝ≥0∞) := by
  have hlip : flatDirac.IsOperatorLipschitz
      ((cstarSpinorInclusion θ).toNonUnitalStarAlgHom (toCStarSubalgebra θ a)) := by
    rw [StarAlgHom.coe_toNonUnitalStarAlgHom, cstarSpinorInclusion_toCStarSubalgebra]
    exact isOperatorLipschitz_spinorRep a
  rw [torusLipSeminorm_def, connesExtendedLipSeminorm_apply,
    connesLipENorm_of_isOperatorLipschitz _ _ _ hlip,
    LinearPMap.commutatorCLM_congr isSelfAdjoint_flatDirac.dense_domain hlip
      (isOperatorLipschitz_spinorRep a)
      (by rw [StarAlgHom.coe_toNonUnitalStarAlgHom, cstarSpinorInclusion_toCStarSubalgebra]),
    commutatorCLM_spinorRep a (isOperatorLipschitz_spinorRep a),
    ← commutator_smoothEvenSpectralTriple a]

/-- Every smooth element `toCStarSubalgebra θ a` lies in
`(torusLipSeminorm θ).lipschitzSubmodule`. -/
theorem toCStarSubalgebra_mem_lipschitzSubmodule (a : SmoothNoncommutativeTorus θ) :
    toCStarSubalgebra θ a ∈ (torusLipSeminorm θ).lipschitzSubmodule := by
  rw [ExtendedLipSeminorm.mem_lipschitzSubmodule_iff, torusLipSeminorm_toCStarSubalgebra]
  exact ENNReal.coe_lt_top

/-- Inclusion $\lambda_\theta(\mathcal{A}_\theta) \subseteq \mathcal{A}_{L_\theta}$ inside
`cstarSubalgebra θ`. -/
theorem range_toCStarSubalgebra_subset_lipschitzSubmodule :
    Set.range (toCStarSubalgebra θ) ⊆
      ((torusLipSeminorm θ).lipschitzSubmodule : Set (cstarSubalgebra θ)) := by
  rintro _ ⟨a, rfl⟩
  exact toCStarSubalgebra_mem_lipschitzSubmodule a

/-- The Lipschitz domain `(torusLipSeminorm θ).lipschitzSubmodule` is operator-norm dense in
`cstarSubalgebra θ`. -/
theorem dense_lipschitzSubmodule_torusLipSeminorm :
    Dense ((torusLipSeminorm θ).lipschitzSubmodule : Set (cstarSubalgebra θ)) :=
  denseRange_toCStarSubalgebra.mono range_toCStarSubalgebra_subset_lipschitzSubmodule

/-- Gauge-translation Lipschitz bound on `cstarSubalgebra θ` from `torusLipSeminorm θ`: whenever
`torusLipSeminorm θ T < ⊤`,
`‖cstarGaugeAut θ t T - T‖ ≤ (|t.1| + |t.2|) * (torusLipSeminorm θ T).toReal`. -/
theorem norm_cstarGaugeAut_sub_le_mul_torusLipSeminorm {T : cstarSubalgebra θ}
    (hT : torusLipSeminorm θ T < ⊤) (t : ℝ × ℝ) :
    ‖cstarGaugeAut θ t T - T‖ ≤ (|t.1| + |t.2|) * (torusLipSeminorm θ T).toReal := by
  have hlip : flatDirac.IsOperatorLipschitz
      (spinorDiagCLM (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))) :=
    torusLipSeminorm_lt_top_iff.mp hT
  have hlip' : flatDirac.IsOperatorLipschitz
      ((cstarSpinorInclusion θ).toNonUnitalStarAlgHom T) := by
    rwa [StarAlgHom.coe_toNonUnitalStarAlgHom, cstarSpinorInclusion_apply]
  have heq : (torusLipSeminorm θ T).toReal =
      ‖flatDirac.commutatorCLM isSelfAdjoint_flatDirac.dense_domain hlip‖ := by
    rw [torusLipSeminorm_def, connesExtendedLipSeminorm_apply,
      connesLipENorm_of_isOperatorLipschitz _ _ _ hlip', ENNReal.coe_toReal, coe_nnNorm,
      LinearPMap.commutatorCLM_congr isSelfAdjoint_flatDirac.dense_domain hlip' hlip
        (by rw [StarAlgHom.coe_toNonUnitalStarAlgHom, cstarSpinorInclusion_apply])]
  change ‖(cstarGaugeAut θ t T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) -
      (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))‖ ≤ _
  rw [coe_cstarGaugeAut_apply, heq]
  exact norm_conjStarAlgEquiv_sub_le_of_isOperatorLipschitz t (gaugeUnitary t)
    (gaugeUnitary_apply t) hlip

/-- Specialization of `norm_cstarGaugeAut_sub_le_mul_torusLipSeminorm` to the closed Lip-unit ball
`torusLipSeminorm θ T ≤ 1`. -/
theorem norm_conjStarAlgEquiv_gaugeUnitary_sub_le_of_torusLipSeminorm_le_one
    {T : cstarSubalgebra θ} (hT : torusLipSeminorm θ T ≤ 1) (t : ℝ × ℝ) :
    ‖(gaugeUnitary t).conjStarAlgEquiv
        (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) -
        (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))‖ ≤ |t.1| + |t.2| := by
  rw [← coe_cstarGaugeAut_apply]
  change ‖cstarGaugeAut θ t T - T‖ ≤ _
  have hlt : torusLipSeminorm θ T < ⊤ := hT.trans_lt ENNReal.one_lt_top
  have htoReal : (torusLipSeminorm θ T).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hT
  exact (norm_cstarGaugeAut_sub_le_mul_torusLipSeminorm hlt t).trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left htoReal (add_nonneg (abs_nonneg t.1) (abs_nonneg t.2)))

/-- **Radius-$1/2$ centering estimate** on `(torusLipSeminorm θ).closedUnitBall`: every
`T : cstarSubalgebra θ` with `torusLipSeminorm θ T ≤ 1` satisfies
`‖T - vacuumState θ T • 1‖ ≤ 1 / 2`. -/
theorem norm_sub_vacuumState_smul_one_le_half {T : cstarSubalgebra θ}
    (hT : torusLipSeminorm θ T ≤ 1) :
    ‖T - vacuumState θ T • (1 : cstarSubalgebra θ)‖ ≤ 1 / 2 := by
  simpa only [mul_one] using norm_sub_vacuumState_smul_one_le (T := T) (C := 1) fun t ↦ by
    simpa only [mul_one] using
      norm_conjStarAlgEquiv_gaugeUnitary_sub_le_of_torusLipSeminorm_le_one hT t

/-- **Fejér total boundedness of the centered self-adjoint Lip-unit ball**
`ℬ_{L_θ, τ̃_θ}^sa` in `cstarSubalgebra θ`. -/
theorem totallyBounded_centeredSelfAdjointUnitBall_torusLipSeminorm :
    TotallyBounded
      ((torusLipSeminorm θ).centeredSelfAdjointUnitBall (vacuumState θ)) := by
  refine totallyBounded_of_vacuumState_eq_zero_of_norm_conjStarAlgEquiv_sub_le fun B hB ↦ ?_
  obtain ⟨T, ⟨-, hTL⟩, rfl⟩ :=
    ExtendedLipSeminorm.mem_centeredSelfAdjointUnitBall_iff.mp hB
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [map_sub, map_smul, smul_eq_mul, vacuumState_one, mul_one, sub_self]
  · have hBL : torusLipSeminorm θ (T - vacuumState θ T • (1 : cstarSubalgebra θ)) ≤ 1 := by
      rwa [ExtendedLipSeminorm.map_sub_smul_one vanishesOnScalars_torusLipSeminorm]
    exact norm_conjStarAlgEquiv_gaugeUnitary_sub_le_of_torusLipSeminorm_le_one hBL t

/-- **Rieffel's compact quantum metric space theorem for the noncommutative two-torus**:
`(cstarSubalgebra θ, torusLipSeminorm θ)` is a compact quantum metric space, so
`(torusLipSeminorm θ).mongeKantorovichEDist` is finite on `stateSpace (cstarSubalgebra θ)` and
induces the relative weak-$*$ topology. -/
theorem isCompactQuantumMetric_torusLipSeminorm :
    (torusLipSeminorm θ).IsCompactQuantumMetric :=
  ((torusLipSeminorm θ).isCompactQuantumMetric_of_totallyBounded
    dense_lipschitzSubmodule_torusLipSeminorm
    totallyBounded_centeredSelfAdjointUnitBall_torusLipSeminorm).1

/-- For every state `ν ∈ TauCeti.stateSpace (cstarSubalgebra θ)`, the `ν`-centered self-adjoint
Lip-unit ball `(torusLipSeminorm θ).centeredSelfAdjointUnitBall ν` is norm-totally bounded in
`cstarSubalgebra θ`. -/
theorem totallyBounded_centeredSelfAdjointUnitBall_torusLipSeminorm_of_mem_stateSpace
    {ν : WeakDual ℂ (cstarSubalgebra θ)}
    (hν : ν ∈ TauCeti.stateSpace (cstarSubalgebra θ)) :
    TotallyBounded ((torusLipSeminorm θ).centeredSelfAdjointUnitBall ν) :=
  (torusLipSeminorm θ).totallyBounded_of_isCompactQuantumMetric
    isCompactQuantumMetric_torusLipSeminorm hν

/-- **Diameter bound `≤ 1`** for the Monge–Kantorovich metric `ρ_{L_θ}` on the state space
`TauCeti.stateSpace (cstarSubalgebra θ)`. -/
theorem mongeKantorovichEDist_torusLipSeminorm_le_one
    {φ ψ : WeakDual ℂ (cstarSubalgebra θ)}
    (hφ : φ ∈ TauCeti.stateSpace (cstarSubalgebra θ))
    (hψ : ψ ∈ TauCeti.stateSpace (cstarSubalgebra θ)) :
    (torusLipSeminorm θ).mongeKantorovichEDist φ ψ ≤ 1 := by
  have hquot : ∀ T ∈ (torusLipSeminorm θ).selfAdjointUnitBall,
      sInf ((fun c : ℂ ↦ ‖T - c • (1 : cstarSubalgebra θ)‖) '' Set.univ) ≤ 1 / 2 := by
    rintro T ⟨-, hTL⟩
    have hbdd : BddBelow ((fun c : ℂ ↦ ‖T - c • (1 : cstarSubalgebra θ)‖) '' Set.univ) :=
      ⟨0, by rintro _ ⟨c, -, rfl⟩; exact norm_nonneg _⟩
    exact (csInf_le hbdd (Set.mem_image_of_mem _ (Set.mem_univ (vacuumState θ T)))).trans
      (norm_sub_vacuumState_smul_one_le_half hTL)
  simpa using (torusLipSeminorm θ).mongeKantorovichEDist_le_two_mul_of_quotient_bound hquot hφ hψ

end TorusCompactQuantumMetric

/-! ### 3. Non-Vacuity Witnesses: Lip-Domain Separation and State-Space Metric Bounds -/

section NonVacuity
variable (θ : ℝ)

/-- Exact Lip-seminorm `2π` of the first unitary generator `toCStarSubalgebra θ (U₁ θ)` in
`cstarSubalgebra θ`. -/
theorem torusLipSeminorm_toCStarSubalgebra_U₁ :
    torusLipSeminorm θ (toCStarSubalgebra θ (U₁ θ)) = ENNReal.ofReal (2 * Real.pi) := by
  have hU₁ : (U₁ θ : SmoothNoncommutativeTorus θ) = single (1, 0) 1 := by rw [coe_U₁]
  rw [torusLipSeminorm_toCStarSubalgebra, hU₁, ENNReal.coe_nnreal_eq, coe_nnNorm,
    norm_commutator_smoothEvenSpectralTriple_single]
  simp

/-- **Non-Lipschitz $C^*$-element witness**: there exists `T : cstarSubalgebra θ` outside
`(torusLipSeminorm θ).lipschitzSubmodule` (`torusLipSeminorm θ T = ⊤`). -/
theorem exists_torusLipSeminorm_eq_top :
    ∃ T : cstarSubalgebra θ, torusLipSeminorm θ T = ⊤ := by
  let c : ℕ → ℂ := fun k ↦ (((1 / 2 : ℝ) ^ k : ℝ) : ℂ)
  let g : ℕ → cstarSubalgebra θ := fun k ↦
    c k • toCStarSubalgebra θ (single ((2 ^ k : ℕ), 0) 1)
  have hnorm_g (k : ℕ) : ‖g k‖ = (1 / 2 : ℝ) ^ k := by
    change ‖c k • toCStarSubalgebra θ (single ((2 ^ k : ℕ), 0) 1)‖ = (1 / 2 : ℝ) ^ k
    rw [norm_smul, norm_toCStarSubalgebra, cstarNorm_single, norm_one, mul_one]
    dsimp [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_norm : Summable fun k : ℕ ↦ ‖g k‖ := by
    simp_rw [hnorm_g]
    exact summable_geometric_two
  have hsum_g : Summable g := hsum_norm.of_norm
  let T : cstarSubalgebra θ := ∑' k : ℕ, g k
  refine ⟨T, ?_⟩
  rw [torusLipSeminorm_def, connesExtendedLipSeminorm_apply]
  refine connesLipENorm_of_not_isOperatorLipschitz _ _ _ fun hlip ↦ ?_
  let e₀ : ℓ^2(ℤ × ℤ, ℂ) := lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 0 1
  let ξ₀ : SpinorHilbert := WithLp.toLp 2 (e₀, 0)
  have hξ₀_dom : ξ₀ ∈ flatDirac.domain := by
    rw [mem_flatDirac_domain_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun x hx ↦ ?_
    have hx0 : x ≠ 0 := Finset.mem_singleton.not.mp hx
    have he₀x : e₀ x = 0 := lp.single_apply_ne 2 0 1 hx0
    simp [ξ₀, he₀x]
  have himg_dom : cstarSpinorInclusion θ T ξ₀ ∈ flatDirac.domain :=
    hlip.map_mem_domain ⟨ξ₀, hξ₀_dom⟩
  rw [mem_flatDirac_domain_iff] at himg_dom
  have hT_pow (m : ℕ) :
      (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) e₀
        ((2 ^ m : ℕ), 0) = c m := by
    let evalHom : cstarSubalgebra θ →+ ℂ :=
      { toFun S :=
          (S : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) e₀ ((2 ^ m : ℕ), 0)
        map_zero' := by simp
        map_add' S₁ S₂ := by simp }
    have heval_cont : Continuous evalHom :=
      (lp.evalCLM ℂ (fun _ : ℤ × ℤ ↦ ℂ) 2 ((2 ^ m : ℕ), 0)).continuous.comp
        ((ContinuousLinearMap.apply ℂ ℓ^2(ℤ × ℤ, ℂ) e₀).continuous.comp
          continuous_subtype_val)
    have hhas := hsum_g.hasSum.map evalHom heval_cont
    change evalHom T = c m
    rw [← hhas.tsum_eq]
    have hterm (k : ℕ) : evalHom (g k) = if m = k then c k else 0 := by
      change ((c k • toCStarSubalgebra θ (single ((2 ^ k : ℕ), 0) 1) : cstarSubalgebra θ) :
          ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) e₀ ((2 ^ m : ℕ), 0) = _
      rw [SetLike.val_smul, smul_apply, lp.coeFn_smul, Pi.smul_apply,
        coe_toCStarSubalgebra, leftRegularRep_single_apply_single, add_zero, smul_eq_mul]
      by_cases hmk : m = k
      · subst hmk
        simp [twist_zero_right]
      · have hne : (((2 ^ m : ℕ) : ℤ), (0 : ℤ)) ≠ (((2 ^ k : ℕ) : ℤ), (0 : ℤ)) := by
          intro heq
          have hpow : (2 : ℕ) ^ m = 2 ^ k := by exact_mod_cast (Prod.mk.inj heq).1
          exact hmk (Nat.pow_right_injective (by norm_num : 1 < 2) hpow)
        rw [lp.single_apply_ne 2 _ _ hne, mul_zero]
        simp [hmk]
    simp_rw [Function.comp_apply, hterm]
    simp
  have hinj : Function.Injective (fun m : ℕ ↦ (((2 ^ m : ℕ) : ℤ), (0 : ℤ))) :=
    fun m k hmk ↦ by
      have hpow : (2 : ℕ) ^ m = 2 ^ k := by exact_mod_cast (Prod.mk.inj hmk).1
      exact Nat.pow_right_injective (by norm_num : 1 < 2) hpow
  have hcomp := himg_dom.comp_injective hinj
  have hconst : Summable fun _ : ℕ ↦ (1 : ℝ) := by
    refine hcomp.congr fun m ↦ ?_
    have hfst : (cstarSpinorInclusion θ T ξ₀).fst =
        (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) e₀ := by
      rw [cstarSpinorInclusion_apply, spinorDiagCLM_fst]; rfl
    have hsnd : (cstarSpinorInclusion θ T ξ₀).snd = 0 := by
      rw [cstarSpinorInclusion_apply, spinorDiagCLM_snd]
      exact map_zero (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))
    have hnc : ‖c m‖ = (2 : ℝ)⁻¹ ^ m := by
      dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
    have hcast2 : (((((2 ^ m : ℕ) : ℤ) : ℝ)) ^ 2) = ((2 : ℝ) ^ m) ^ 2 := by norm_cast
    dsimp only [Function.comp_apply]
    rw [hfst, hsnd, hT_pow m, lp.coeFn_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      add_zero, Int.cast_zero, zero_pow two_ne_zero, add_zero, hcast2, hnc,
      ← mul_pow, ← mul_pow, mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_pow, one_pow]
  exact (one_ne_zero (α := ℝ))
    (tendsto_nhds_unique hconst.tendsto_atTop_zero tendsto_const_nhds).symm

private def superpositionVec : ℓ^2(ℤ × ℤ, ℂ) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (0, 0) 1 +
      lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (1, 0) 1)

private lemma norm_superpositionVec : ‖superpositionVec‖ = 1 := by
  let e₀ : ℓ^2(ℤ × ℤ, ℂ) := lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (0, 0) 1
  let e₁ : ℓ^2(ℤ × ℤ, ℂ) := lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (1, 0) 1
  have horth : ⟪e₀, e₁⟫_ℂ = 0 := by
    dsimp [e₀, e₁]
    rw [lp.inner_single_left, lp.single_apply_ne 2 (1, 0) 1 (by decide), inner_zero_right]
  have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
    rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
    dsimp [e₀, e₁]
    rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num), norm_one]
    norm_num
  have hsum_norm : ‖e₀ + e₁‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
  change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (e₀ + e₁)‖ = 1
  rw [norm_smul, hsum_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)]

private def firstModeSuperpositionCLM : cstarSubalgebra θ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun T := ⟪superpositionVec,
        (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) superpositionVec⟫_ℂ
      map_add' S T := by simp [inner_add_right]
      map_smul' c T := by simp [inner_smul_right] }
    1 fun T ↦ by
      refine (norm_inner_le_norm (𝕜 := ℂ) superpositionVec
        ((T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) superpositionVec)).trans ?_
      rw [norm_superpositionVec, one_mul]
      simpa [norm_superpositionVec] using
        (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)).le_opNorm superpositionVec

/-- Vector state $\omega_\xi(T) = \langle \xi, T \xi \rangle$ on `cstarSubalgebra θ` associated
with the unit two-mode superposition $\xi = 2^{-1/2}(e_{(0,0)} + e_{(1,0)})$. -/
def firstModeSuperpositionState : WeakDual ℂ (cstarSubalgebra θ) :=
  StrongDual.toWeakDual (firstModeSuperpositionCLM θ)

/-- Definitional formula for `firstModeSuperpositionState`. -/
theorem firstModeSuperpositionState_def (T : cstarSubalgebra θ) :
    firstModeSuperpositionState θ T =
      ⟪(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (0, 0) 1 +
            lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (1, 0) 1),
        (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (0, 0) 1 +
              lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (1, 0) 1))⟫_ℂ := by
  rfl

/-- `firstModeSuperpositionState θ` belongs to `TauCeti.stateSpace (cstarSubalgebra θ)`. -/
theorem firstModeSuperpositionState_mem_stateSpace :
    firstModeSuperpositionState θ ∈ TauCeti.stateSpace (cstarSubalgebra θ) := by
  have h1 : firstModeSuperpositionState θ 1 = 1 := by
    change ⟪superpositionVec,
      ((1 : cstarSubalgebra θ) : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) superpositionVec⟫_ℂ = 1
    rw [OneMemClass.coe_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, norm_superpositionVec]
    simp
  rw [TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one]
  have hup : ‖toStrongDual (firstModeSuperpositionState θ)‖ ≤ 1 := by
    change ‖firstModeSuperpositionCLM θ‖ ≤ 1
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  refine ⟨le_antisymm hup ?_, h1⟩
  have hle := (toStrongDual (firstModeSuperpositionState θ)).le_opNorm (1 : cstarSubalgebra θ)
  have hval : (toStrongDual (firstModeSuperpositionState θ)) 1 = 1 := h1
  have hn1 : ‖(1 : cstarSubalgebra θ)‖ = 1 := norm_one
  simpa [hval, hn1] using hle

private lemma firstModeSuperpositionState_U₁ :
    firstModeSuperpositionState θ (toCStarSubalgebra θ (U₁ θ)) = (2⁻¹ : ℂ) := by
  rw [firstModeSuperpositionState_def, coe_toCStarSubalgebra]
  have hU₁ : (U₁ θ : SmoothNoncommutativeTorus θ) = single (1, 0) 1 := by rw [coe_U₁]
  let a₀ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let e₀ : ℓ^2(ℤ × ℤ, ℂ) := lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (0, 0) 1
  let e₁ : ℓ^2(ℤ × ℤ, ℂ) := lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (1, 0) 1
  let e₂ : ℓ^2(ℤ × ℤ, ℂ) := lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 (2, 0) 1
  change ⟪a₀ • (e₀ + e₁), leftRegularRep θ (U₁ θ) (a₀ • (e₀ + e₁))⟫_ℂ = (2⁻¹ : ℂ)
  rw [hU₁, ContinuousLinearMap.map_smul, map_add]
  have he0 : leftRegularRep θ (single (1, 0) 1) e₀ = e₁ := by
    dsimp [e₀, e₁]
    rw [leftRegularRep_single_apply_single]
    have ht0 : (twist θ (1, 0) (0, 0) : ℂ) = 1 := by simp [twist_apply]
    rw [ht0]
    simp [show ((1 : ℤ), (0 : ℤ)) + (0, 0) = (1, 0) by decide]
  have he1 : leftRegularRep θ (single (1, 0) 1) e₁ = e₂ := by
    dsimp [e₁, e₂]
    rw [leftRegularRep_single_apply_single]
    have ht1 : (twist θ (1, 0) (1, 0) : ℂ) = 1 := by simp [twist_apply]
    rw [ht1]
    simp [show ((1 : ℤ), (0 : ℤ)) + (1, 0) = (2, 0) by decide]
  rw [he0, he1, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right]
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by
    dsimp [e₀, e₁]; rw [lp.inner_single_left, lp.single_apply_ne 2 (1, 0) 1 (by decide),
      inner_zero_right]
  have h02 : ⟪e₀, e₂⟫_ℂ = 0 := by
    dsimp [e₀, e₂]; rw [lp.inner_single_left, lp.single_apply_ne 2 (2, 0) 1 (by decide),
      inner_zero_right]
  have h12 : ⟪e₁, e₂⟫_ℂ = 0 := by
    dsimp [e₁, e₂]; rw [lp.inner_single_left, lp.single_apply_ne 2 (2, 0) 1 (by decide),
      inner_zero_right]
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by
    dsimp [e₁]; rw [lp.inner_single_left, lp.single_apply_self]; simp
  rw [h01, h02, h12, h11]
  have ha₀_conj : starRingEnd ℂ a₀ = a₀ := by dsimp [a₀]; exact Complex.conj_ofReal _
  have ha₀_sq : a₀ * a₀ = (2⁻¹ : ℂ) := by
    dsimp [a₀]
    rw [← Complex.ofReal_mul, ← mul_inv_rev, Real.mul_self_sqrt zero_le_two]
    push_cast; rfl
  rw [ha₀_conj]
  linear_combination ha₀_sq

/-- **Active state-separation witness** on `TauCeti.stateSpace (cstarSubalgebra θ)`: for every
`θ : ℝ`, the Monge–Kantorovich distance between `firstModeSuperpositionState θ` and
`vacuumState θ` satisfies `(4π)⁻¹ ≤ ρ_{L_θ}(ω_ξ, τ̃_θ) ≤ 1`. -/
theorem exists_states_mongeKantorovichEDist_pos_and_le_one :
    ∃ φ ∈ TauCeti.stateSpace (cstarSubalgebra θ),
      ∃ ψ ∈ TauCeti.stateSpace (cstarSubalgebra θ),
        ENNReal.ofReal (4 * Real.pi)⁻¹ ≤
            (torusLipSeminorm θ).mongeKantorovichEDist φ ψ ∧
          (torusLipSeminorm θ).mongeKantorovichEDist φ ψ ≤ 1 := by
  refine ⟨firstModeSuperpositionState θ, firstModeSuperpositionState_mem_stateSpace θ,
    vacuumState θ, vacuumState_mem_stateSpace, ?_,
    mongeKantorovichEDist_torusLipSeminorm_le_one
      (firstModeSuperpositionState_mem_stateSpace θ) vacuumState_mem_stateSpace⟩
  let c₀ : ℂ := (((2 * Real.pi)⁻¹ : ℝ) : ℂ)
  let b : cstarSubalgebra θ := c₀ • toCStarSubalgebra θ (U₁ θ)
  have hb_ball : b ∈ (torusLipSeminorm θ).closedUnitBall := by
    rw [ExtendedLipSeminorm.mem_closedUnitBall_iff,
      show b = c₀ • toCStarSubalgebra θ (U₁ θ) from rfl,
      ExtendedLipSeminorm.map_smul, torusLipSeminorm_toCStarSubalgebra_U₁, ENNReal.coe_nnreal_eq,
      coe_nnNorm]
    have hc₀ : ‖c₀‖ = (2 * Real.pi)⁻¹ := by
      dsimp [c₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hc₀, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), ENNReal.ofReal_one]
  have hdiff : firstModeSuperpositionState θ b - vacuumState θ b =
      (((4 * Real.pi)⁻¹ : ℝ) : ℂ) := by
    rw [show b = c₀ • toCStarSubalgebra θ (U₁ θ) from rfl,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, firstModeSuperpositionState_U₁,
      vacuumState_toCStarSubalgebra]
    have htr : trace θ (U₁ θ) = 0 := by rw [coe_U₁]; simp
    rw [htr, mul_zero, sub_zero]
    dsimp [c₀]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  have hlow := ExtendedLipSeminorm.nnnorm_sub_apply_le_mongeKantorovichEDist
    (φ := firstModeSuperpositionState θ) (ψ := vacuumState θ) hb_ball
  rwa [ENNReal.coe_nnreal_eq, coe_nnNorm, hdiff, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hlow

end NonVacuity

end TauCeti.SmoothNoncommutativeTorus
end
