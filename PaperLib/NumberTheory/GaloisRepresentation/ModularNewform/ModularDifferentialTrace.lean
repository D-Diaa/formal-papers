module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularDifferentialHecke

import TauCeti.FieldTheory.FunctionField.Differential.Pullback
import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.RingTheory.LaurentSeries.KaehlerDifferential.Expansion
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Hecke Correspondence Differential Operator and `q`-Expansion Identification

This module defines the algebraic Hecke correspondence operator `heckeDiffOp` on Weil
differentials of `ℳ(X₁(M)) / ℂ` (`M ≥ 5`) and identifies the pullback product appearing in its
projection formula with an explicit meromorphic quotient on `X_Δ` (`Δ = Γ₁(M) ∩ Γ⁰(n)`), under
standard Lean axioms:

1. **Hecke correspondence differential operator (`corrDiffOp`, `heckeDiffOp`)**: for `M ≥ 5` and
   `n ≥ 1`, `heckeDiffOp hM n := Tr_{π₁} ∘ Cotr_{π₂}` preserves everywhere-regular Weil
   differentials (`heckeDiffOp_mem_regular`) and reduces on `g • dj` to
   `(Tr_{π₁}(π₂ g · d(π₂ j)/d(π₁ j))) • dj` (`corrDiffOp_mul_ofSeparating`).
2. **Cusp datum at `∞` on `X_Δ` (`cuspDatumInftyX1Cor`)**: normalized cusp datum of width `n` and
   scaling `1`, under which `corComapLeft M n` expands `q ↦ q^n` (`laurentQExpansion_corComapLeft`)
   and `corComapRight M n` preserves `q` (`laurentQExpansion_corComapRight`).
3. **Derivative identification
   (`corComapRight_cuspFormQuotientJ_mul_deriv_eq_translateQuotientJ`)**:
   comparing Laurent `q`-expansions via `TauCeti.derivative_algHom_eq_mul_of_D_eq_smul` proves
   `π₂^*(g_F) · d(π₂^* j)/d(π₁^* j) = translateQuotientJ M n F` in `ℳ(X_Δ)`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  Ch. 5 and Ch. 7.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton Univ.
  Press (1971), Ch. 3 and Ch. 6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Ch. 3 and Ch. 4.
-/

public section

noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction MulOpposite
  Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.ModularGroup TauCeti.UpperHalfPlane
  UpperHalfPlane
open OnePoint hiding map_smul
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open scoped IntermediateField LaurentSeries Manifold MatrixGroups ModularForm Pointwise
  Topology WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential

/-! ### 1. Hecke Correspondence Operator `heckeDiffOp` on Weil Differentials -/

section HeckeDiffOp

/-- Polymorphic correspondence action `Tr_{ι₁} ∘ Cotr_{ι₂}` on Weil differentials for two finite
separable embeddings `ι₁, ι₂ : F →ₐ[k] F'` of function fields. -/
def corrDiffOp {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (ι₁ ι₂ : F →ₐ[k] F')
    (hfin₁ : let _ := ι₁.toRingHom.toAlgebra; FiniteDimensional F F')
    (hfin₂ : let _ := ι₂.toRingHom.toAlgebra; FiniteDimensional F F')
    (hsep₂ : let _ := ι₂.toRingHom.toAlgebra; Algebra.IsSeparable F F') :
    Module.End k ↥(weilDifferentialSpace k F) :=
  let tr₁ : ↥(weilDifferentialSpace k F') →ₗ[k] ↥(weilDifferentialSpace k F) :=
    let _ : Algebra F F' := ι₁.toRingHom.toAlgebra
    let _ : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq' ι₁.comp_algebraMap.symm
    let _ : FiniteDimensional F F' := hfin₁
    weilDifferentialTrace (k := k) (F := F) (F' := F')
  let cotr₂ : ↥(weilDifferentialSpace k F) →ₗ[k] ↥(weilDifferentialSpace k F') :=
    let _ : Algebra F F' := ι₂.toRingHom.toAlgebra
    let _ : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq' ι₂.comp_algebraMap.symm
    let _ : FiniteDimensional F F' := hfin₂
    let _ : Algebra.IsSeparable F F' := hsep₂
    weilDifferentialCotrace k F' hF hF'
  tr₁.comp cotr₂

theorem corrDiffOp_mem_regular {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (ι₁ ι₂ : F →ₐ[k] F')
    (hfin₁ : let _ := ι₁.toRingHom.toAlgebra; FiniteDimensional F F')
    (hfin₂ : let _ := ι₂.toRingHom.toAlgebra; FiniteDimensional F F')
    (hsep₂ : let _ := ι₂.toRingHom.toAlgebra; Algebra.IsSeparable F F')
    {ω : ↥(weilDifferentialSpace k F)}
    (hω : (ω : Module.Dual k _) ∈ weilDifferentialFiltration (0 : Divisor k F)) :
    (corrDiffOp hF hF' ι₁ ι₂ hfin₁ hfin₂ hsep₂ ω : Module.Dual k _) ∈
      weilDifferentialFiltration (0 : Divisor k F) := by
  let hcotr :
      (let _ : Algebra F F' := ι₂.toRingHom.toAlgebra
       let _ : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq' ι₂.comp_algebraMap.symm
       let _ : FiniteDimensional F F' := hfin₂
       let _ : Algebra.IsSeparable F F' := hsep₂
       (weilDifferentialCotrace k F' hF hF' ω : Module.Dual k _)) ∈
        weilDifferentialFiltration (0 : Divisor k F') := by
    let _ : Algebra F F' := ι₂.toRingHom.toAlgebra
    let _ : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq' ι₂.comp_algebraMap.symm
    let _ : FiniteDimensional F F' := hfin₂
    let _ : Algebra.IsSeparable F F' := hsep₂
    exact weilDifferentialCotrace_mem_weilDifferentialFiltration_zero hF hF' hω
  let _ : Algebra F F' := ι₁.toRingHom.toAlgebra
  let _ : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq' ι₁.comp_algebraMap.symm
  let _ : FiniteDimensional F F' := hfin₁
  exact weilDifferentialTrace_mem_weilDifferentialFiltration_zero (k := k) (F := F) (F' := F') hcotr

/-- Projection reduction for `corrDiffOp` on a differential `g • dx`:
`Tr_{ι₁}(Cotr_{ι₂}(g • dx)) = (Tr_{ι₁}(ι₂ g · d(ι₂ x)/d(ι₁ x))) • dx`. -/
theorem corrDiffOp_mul_ofSeparating {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] [CharZero k]
    (hF : IsFunctionField k F) (hF' : IsFunctionField k F')
    (hex' : IsIntegrallyClosedIn k F')
    (ι₁ ι₂ : F →ₐ[k] F')
    (hfin₁ : let _ := ι₁.toRingHom.toAlgebra; FiniteDimensional F F')
    (hfin₂ : let _ := ι₂.toRingHom.toAlgebra; FiniteDimensional F F')
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (hsep₁' : Algebra.IsSeparable k⟮ι₁ x⟯ F')
    (hsep₂' : Algebra.IsSeparable k⟮ι₂ x⟯ F')
    (g : F) :
    let hsep₂ : let _ := ι₂.toRingHom.toAlgebra; Algebra.IsSeparable F F' :=
      let _ := ι₂.toRingHom.toAlgebra
      have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
      have _ : FiniteDimensional F F' := hfin₂
      Algebra.IsSeparable.of_integral F F'
    let hx₁ : Transcendental k (ι₁ x) :=
      fun ha ↦ hx ((isAlgebraic_algHom_iff ι₁ ι₁.injective).mp ha)
    let _ : Algebra F F' := ι₁.toRingHom.toAlgebra
    corrDiffOp hF hF' ι₁ ι₂ hfin₁ hfin₂ hsep₂
        (weilDifferentialSpaceMul hF g (weilDifferentialOfSeparating hF hx)) =
      weilDifferentialSpaceMul hF
        (Algebra.trace F F' (ι₂ g * derivativeOfSeparating hx₁ (ι₂ x)))
        (weilDifferentialOfSeparating hF hx) := by
  dsimp only
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hx₁ : Transcendental k (ι₁ x) :=
    fun ha ↦ hx ((isAlgebraic_algHom_iff ι₁ ι₁.injective).mp ha)
  have hx₂ : Transcendental k (ι₂ x) :=
    fun ha ↦ hx ((isAlgebraic_algHom_iff ι₂ ι₂.injective).mp ha)
  have hcotr₂ :
      (let _ : Algebra F F' := ι₂.toRingHom.toAlgebra
       let _ : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq' ι₂.comp_algebraMap.symm
       let _ : FiniteDimensional F F' := hfin₂
       let _ : Algebra.IsSeparable F F' := Algebra.IsSeparable.of_integral F F'
       weilDifferentialCotrace k F' hF hF'
         (weilDifferentialSpaceMul hF g (weilDifferentialOfSeparating hF hx))) =
        weilDifferentialSpaceMul hF' (ι₂ g * derivativeOfSeparating hx₁ (ι₂ x))
          (weilDifferentialOfSeparating hF' hx₁) := by
    let _ : Algebra F F' := ι₂.toRingHom.toAlgebra
    let _ : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq' ι₂.comp_algebraMap.symm
    let _ : FiniteDimensional F F' := hfin₂
    let _ : Algebra.IsSeparable F F' := Algebra.IsSeparable.of_integral F F'
    let _ := weilDifferentialSpaceModule hF
    let _ := weilDifferentialSpaceModule hF'
    have hsm_eq : ∀ (h : F) (ω : ↥(weilDifferentialSpace k F)),
        weilDifferentialSpaceMul hF h ω = h • ω := fun h ω ↦
      Subtype.ext <| by
        rw [coe_weilDifferentialSpaceMul_apply, coe_weilDifferentialSpaceModule_smul]
    have hsm_eq' : ∀ (h : F') (ω : ↥(weilDifferentialSpace k F')),
        weilDifferentialSpaceMul hF' h ω = h • ω := fun h ω ↦
      Subtype.ext <| by
        rw [coe_weilDifferentialSpaceMul_apply, coe_weilDifferentialSpaceModule_smul]
    have hsm : weilDifferentialCotrace k F' hF hF'
        (weilDifferentialSpaceMul hF g (weilDifferentialOfSeparating hF hx)) =
        weilDifferentialSpaceMul hF' (ι₂ g)
          (weilDifferentialCotrace k F' hF hF' (weilDifferentialOfSeparating hF hx)) := by
      rw [hsm_eq, hsm_eq']
      exact weilDifferentialCotrace_smul (k' := k) (F' := F') hF hF' g
        (weilDifferentialOfSeparating hF hx)
    rw [hsm, weilDifferentialCotrace_weilDifferentialOfSeparating_algebraMap hF hF' hx]
    have hchain := weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul hF' hex' hx₁ hx₂
    rw [hchain, ← hsm_eq']
    change (weilDifferentialSpaceMul hF' (ι₂ g) *
        weilDifferentialSpaceMul hF' (derivativeOfSeparating hx₁ (ι₂ x)))
      (weilDifferentialOfSeparating hF' hx₁) = _
    rw [← map_mul]
  let _ : Algebra F F' := ι₁.toRingHom.toAlgebra
  let _ : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq' ι₁.comp_algebraMap.symm
  let _ : FiniteDimensional F F' := hfin₁
  let _ : Algebra.IsSeparable F F' := Algebra.IsSeparable.of_integral F F'
  change weilDifferentialTrace (k := k) (F := F) (F' := F') _ = _
  rw [hcotr₂, ← weilDifferentialCotrace_weilDifferentialOfSeparating_algebraMap hF hF' hx]
  exact weilDifferentialTrace_weilDifferentialSpaceMul_cotrace hF hF' _ _

/-- **Hecke correspondence operator `T_n^* := Tr_{π₁} ∘ Cotr_{π₂}`** on Weil differentials of
`ℳ(X₁(M)) / ℂ` for `M ≥ 5` and `n ≥ 1`. -/
def heckeDiffOp {M : ℕ} (hM : 5 ≤ M) (n : ℕ) [NeZero n] :
    Module.End ℂ ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M))) :=
  have _ : NeZero M := ⟨by omega⟩
  have _ : CharZero (RiemannSurface.MeromorphicFunction (X1 M)) :=
    charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  corrDiffOp (isFunctionField_X1 hM) (isFunctionField_X1Cor hM n)
    (corComapLeft M n) (corComapRight M n)
    (finiteDimensional_corComapLeft hM n) (finiteDimensional_corComapRight hM n)
    (let _ := (corComapRight M n).toRingHom.toAlgebra
     have _ := finiteDimensional_corComapRight hM n
     Algebra.IsSeparable.of_integral _ _)

/-- Explicit characterization of `heckeDiffOp hM n` via `corrDiffOp`. -/
theorem heckeDiffOp_apply {M : ℕ} (hM : 5 ≤ M) (n : ℕ) [NeZero n]
    [CharZero (RiemannSurface.MeromorphicFunction (X1 M))]
    (ω : ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) :
    heckeDiffOp hM n ω =
      corrDiffOp (isFunctionField_X1 hM) (isFunctionField_X1Cor hM n)
        (corComapLeft M n) (corComapRight M n)
        (finiteDimensional_corComapLeft hM n) (finiteDimensional_corComapRight hM n)
        (let _ := (corComapRight M n).toRingHom.toAlgebra
         have _ := finiteDimensional_corComapRight hM n
         Algebra.IsSeparable.of_integral _ _) ω := by
  rfl

/-- `heckeDiffOp hM n` preserves everywhere-regular Weil differentials. -/
theorem heckeDiffOp_mem_regular {M : ℕ} (hM : 5 ≤ M) (n : ℕ) [NeZero n]
    {ω : ↥(weilDifferentialSpace ℂ (RiemannSurface.MeromorphicFunction (X1 M)))}
    (hω : (ω : Module.Dual ℂ _) ∈
      weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M)))) :
    (heckeDiffOp hM n ω : Module.Dual ℂ _) ∈
      weilDifferentialFiltration (0 : Divisor ℂ (RiemannSurface.MeromorphicFunction (X1 M))) := by
  have _ : NeZero M := ⟨by omega⟩
  exact corrDiffOp_mem_regular (isFunctionField_X1 hM) (isFunctionField_X1Cor hM n)
    (corComapLeft M n) (corComapRight M n)
    (finiteDimensional_corComapLeft hM n) (finiteDimensional_corComapRight hM n) _ hω

end HeckeDiffOp

/-! ### 2. Cusp Datum at `∞` on `X_Δ`, `translateQuotientJ`, and `derivativeOfSeparating` -/

section CuspAndDerivative

lemma T_zpow_mem_gamma1InterUpper_iff (M n : ℕ) (k : ℤ) :
    _root_.ModularGroup.T ^ k ∈ gamma1InterUpper M n ↔ (n : ℤ) ∣ k := by
  rw [mem_gamma1InterUpper_iff]
  have hT1 : _root_.ModularGroup.T ^ k ∈ Gamma1 M :=
    (Gamma1 M).zpow_mem ((Gamma1_mem M _).mpr (by simp [_root_.ModularGroup.T])) k
  have h01 : ((_root_.ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = k := by
    simp [_root_.ModularGroup.coe_T_zpow]
  exact ⟨fun h ↦ h01 ▸ h.2, fun h ↦ ⟨hT1, h01.symm ▸ h⟩⟩

/-- The cusp datum at `∞` on `X_Δ` (`Δ = Γ₁(M) ∩ Γ⁰(n)`) with width `n` and scaling `1`. -/
def cuspDatumInftyX1Cor (M n : ℕ) [NeZero n] :
    ((gamma1InterUpper M n).map sl2zToPSL2R).CuspDatum := by
  let γ : ((gamma1InterUpper M n).map sl2zToPSL2R) :=
    ⟨sl2zToPSL2R (_root_.ModularGroup.T ^ (n : ℤ)),
      Subgroup.mem_map_of_mem _ ((T_zpow_mem_gamma1InterUpper_iff M n n).mpr dvd_rfl)⟩
  have hγ : (γ : PSL(2, ℝ)) = Matrix.ProjectiveSpecialLinearGroup.upperRightHom (n : ℝ) := by
    apply eq_of_smul_eq_smul (α := ℍ); intro z
    calc
      (γ : PSL(2, ℝ)) • z = (_root_.ModularGroup.T ^ (n : ℤ)) • z :=
        UpperHalfPlane.sl2zToPSL2R_smul _ z
      _ = Matrix.ProjectiveSpecialLinearGroup.upperRightHom (n : ℝ) • z := by
        rw [upperRightHom_smul]; apply UpperHalfPlane.ext
        simpa [coe_vadd, add_comm] using (_root_.ModularGroup.coe_T_zpow_smul_eq z (n := (n : ℤ)))
  refine ⟨∞, 1, γ, (n : ℝ), Nat.cast_pos.mpr (NeZero.pos n), le_antisymm ?_ ?_,
    by simpa using hγ⟩
  · apply Subgroup.zpowers_le.mpr
    rw [mem_stabilizer_iff, Subgroup.smul_def, hγ]
    exact Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty (n : ℝ)
  · intro g hg
    obtain ⟨a, ha, hga⟩ := g.property
    have hfix : Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a) • (∞ : OnePoint ℝ) = ∞ := by
      have h := mem_stabilizer_iff.mp hg
      rwa [Subgroup.smul_def, ← hga, sl2zToPSL2R_apply, OnePoint.pslMk_smul] at h
    have hc : a 1 0 = 0 := by
      rw [OnePoint.smul_infty_eq_self_iff, Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at hfix
      simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
        Int.coe_castRingHom] at hfix
      exact_mod_cast hfix
    obtain ⟨k, hk⟩ := _root_.ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
    have hsign : a = _root_.ModularGroup.T ^ k ∨ a = -(_root_.ModularGroup.T ^ k) := by
      have hpsl : sl2zToPSL2R a = sl2zToPSL2R (_root_.ModularGroup.T ^ k) := by
        refine eq_of_smul_eq_smul (α := ℍ) fun z ↦ ?_
        rw [UpperHalfPlane.sl2zToPSL2R_smul, UpperHalfPlane.sl2zToPSL2R_smul]
        exact hk z
      have hker : a * (_root_.ModularGroup.T ^ k)⁻¹ ∈ Subgroup.center SL(2, ℤ) := by
        rw [← sl2zToPSL2R_ker, MonoidHom.mem_ker, map_mul, map_inv, hpsl, mul_inv_cancel]
      rw [Matrix.SpecialLinearGroup.mem_center_iff] at hker
      obtain ⟨r, hr_pow, hr_sc⟩ := hker
      have hr2 : r ^ 2 = 1 := by simpa [Fintype.card_fin] using hr_pow
      rcases sq_eq_one_iff.mp hr2 with rfl | rfl
      · left
        have h1 : a * (_root_.ModularGroup.T ^ k)⁻¹ = 1 := Subtype.ext (by simpa using hr_sc.symm)
        exact eq_of_mul_inv_eq_one h1
      · right
        have h1 : a * (_root_.ModularGroup.T ^ k)⁻¹ = -1 := Subtype.ext (by
          ext i j; have hij := congrFun (congrFun hr_sc.symm i) j
          fin_cases i <;> fin_cases j <;> simpa using hij)
        simpa using congrArg (· * (_root_.ModularGroup.T ^ k)) h1
    have hdvd : (n : ℤ) ∣ k := by
      have h01 : (n : ℤ) ∣ a 0 1 := (mem_gamma1InterUpper_iff.mp ha).2
      rcases hsign with rfl | rfl
      · simpa [_root_.ModularGroup.coe_T_zpow] using h01
      · simpa [_root_.ModularGroup.coe_T_zpow, dvd_neg] using h01
    obtain ⟨m, rfl⟩ := hdvd
    refine Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext ?_⟩
    apply eq_of_smul_eq_smul (α := ℍ); intro z
    rw [Subgroup.coe_zpow, ← hga, ← map_zpow, ← _root_.zpow_mul]
    simp only [UpperHalfPlane.sl2zToPSL2R_smul]
    exact (hk z).symm

@[simp]
theorem cuspDatumInftyX1Cor_width (M n : ℕ) [NeZero n] :
    (cuspDatumInftyX1Cor M n).width = (n : ℝ) := by rfl

@[simp]
theorem cuspDatumInftyX1Cor_scaling (M n : ℕ) [NeZero n] :
    (cuspDatumInftyX1Cor M n).scaling = 1 := by rfl

/-- Cross-width congruence for `TauCeti.UpperHalfPlane.laurentQExpansion`: if two functions at
positive widths `h₁, h₂` have meromorphic cusp functions that agree on `𝓝[≠] 0`, then their
Laurent `q`-expansions coincide. -/
private lemma laurentQExpansion_congr_width {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    {f₁ f₂ : ℍ → ℂ} (hf₁ : MeromorphicAt (UpperHalfPlane.cuspFunction h₁ f₁) 0)
    (heq : UpperHalfPlane.cuspFunction h₁ f₁ =ᶠ[𝓝[≠] 0] UpperHalfPlane.cuspFunction h₂ f₂) :
    TauCeti.UpperHalfPlane.laurentQExpansion h₁ f₁ =
      TauCeti.UpperHalfPlane.laurentQExpansion h₂ f₂ := by
  have hf₂ : MeromorphicAt (UpperHalfPlane.cuspFunction h₂ f₂) 0 := hf₁.congr heq
  let k : ℕ := (-(meromorphicOrderAt (UpperHalfPlane.cuspFunction h₁ f₁) 0).untop₀).toNat
  have hk₁ : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (UpperHalfPlane.cuspFunction h₁ f₁) 0 := by
    cases hn : meromorphicOrderAt (UpperHalfPlane.cuspFunction h₁ f₁) 0 using WithTop.recTopCoe with
    | top => exact le_top
    | coe m =>
      simp only [k, hn, WithTop.untop₀_coe]
      exact WithTop.coe_le_coe.mpr (by omega)
  have hk₂ : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (UpperHalfPlane.cuspFunction h₂ f₂) 0 := by
    rwa [← meromorphicOrderAt_congr heq]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq hh₁ hf₁ hk₁,
    TauCeti.UpperHalfPlane.laurentQExpansion_eq hh₂ hf₂ hk₂]
  congr 2
  have han₁ := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hf₁ hk₁
  have han₂ := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hf₂ hk₂
  have htw_ne : UpperHalfPlane.cuspFunction h₁ (fun τ ↦ Function.Periodic.qParam h₁ τ ^ k * f₁ τ)
      =ᶠ[𝓝[≠] 0]
      UpperHalfPlane.cuspFunction h₂ (fun τ ↦ Function.Periodic.qParam h₂ τ ^ k * f₂ τ) := by
    filter_upwards [TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq hh₁ k f₁,
      TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq hh₂ k f₂, heq] with
      q h1 h2 h12
    rw [h1, h2, h12]
  have htw_nhds : UpperHalfPlane.cuspFunction h₁ (fun τ ↦ Function.Periodic.qParam h₁ τ ^ k * f₁ τ)
      =ᶠ[𝓝 0]
      UpperHalfPlane.cuspFunction h₂ (fun τ ↦ Function.Periodic.qParam h₂ τ ^ k * f₂ τ) := by
    have hlim : Tendsto
        (UpperHalfPlane.cuspFunction h₁ (fun τ ↦ Function.Periodic.qParam h₁ τ ^ k * f₁ τ))
        (𝓝[≠] 0)
        (𝓝 (UpperHalfPlane.cuspFunction h₁ (fun τ ↦ Function.Periodic.qParam h₁ τ ^ k * f₁ τ) 0)) :=
      han₁.continuousAt.continuousWithinAt
    have hlim' : Tendsto
        (UpperHalfPlane.cuspFunction h₁ (fun τ ↦ Function.Periodic.qParam h₁ τ ^ k * f₁ τ))
        (𝓝[≠] 0)
        (𝓝 (UpperHalfPlane.cuspFunction h₂ (fun τ ↦ Function.Periodic.qParam h₂ τ ^ k * f₂ τ) 0)) :=
      han₂.continuousAt.continuousWithinAt.congr' htw_ne.symm
    have h0 : UpperHalfPlane.cuspFunction h₁ (fun τ ↦ Function.Periodic.qParam h₁ τ ^ k * f₁ τ) 0 =
        UpperHalfPlane.cuspFunction h₂ (fun τ ↦ Function.Periodic.qParam h₂ τ ^ k * f₂ τ) 0 :=
      tendsto_nhds_unique hlim hlim'
    exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE htw_ne h0
  ext m
  simp only [UpperHalfPlane.qExpansion, PowerSeries.coeff_mk]
  have heq_m := htw_nhds.iteratedDeriv m
  exact congrArg (fun x ↦ (m.factorial : ℂ)⁻¹ * x) heq_m.eq_of_nhds

theorem laurentQExpansion_corComapLeft (M n : ℕ) [NeZero n]
    (f : RiemannSurface.MeromorphicFunction (X1 M)) :
    Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1Cor M n)
        (corComapLeft M n f) =
      LaurentSeries.expand ℂ ⟨n, NeZero.pos n⟩
        (Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M) f) := by
  rw [corComapLeft_eq_compactifiedQuotientComap]
  exact Subgroup.CompactifiedQuotient.laurentQExpansion_compactifiedQuotientComap
    (Subgroup.map_mono (gamma1InterUpper_le_Gamma1 M n))
    (D := cuspDatumInftyX1Cor M n) (E := cuspDatumInftyX1 M)
    (by simp) (d := ⟨n, NeZero.pos n⟩) (by simp) f

private lemma invQParam_nat_eq_mul (n : ℕ) (q : ℂ) :
    Function.Periodic.invQParam (n : ℝ) q = (n : ℂ) * Function.Periodic.invQParam 1 q := by
  simp only [Function.Periodic.invQParam, Complex.ofReal_natCast, Complex.ofReal_one]
  ring

theorem laurentQExpansion_corComapRight (M n : ℕ) [NeZero n]
    (f : RiemannSurface.MeromorphicFunction (X1 M)) :
    Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1Cor M n)
        (corComapRight M n f) =
      Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1 M) f := by
  rw [Subgroup.CompactifiedQuotient.laurentQExpansion_apply,
    Subgroup.CompactifiedQuotient.laurentQExpansion_apply]
  have hmer := Subgroup.CompactifiedQuotient.meromorphicAt_cuspFunction_finitePart
    (cuspDatumInftyX1Cor M n) (corComapRight M n f)
  simp only [cuspDatumInftyX1Cor_width, cuspDatumInftyX1Cor_scaling,
    cuspDatumInftyX1_width, cuspDatumInftyX1_scaling, inv_one, one_smul] at hmer ⊢
  refine laurentQExpansion_congr_width (Nat.cast_pos.mpr (NeZero.pos n)) one_pos hmer ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq0 hqb
  have hlt1 : ‖q‖ < 1 := mem_ball_zero_iff.mp hqb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let τ₁ : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hlt1 hq0⟩
  let τₙ : ℍ := ⟨Function.Periodic.invQParam (n : ℝ) q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one hn_pos hlt1 hq0⟩
  have hof₁ : (ofComplex (Function.Periodic.invQParam 1 q) : ℍ) = τ₁ :=
    ofComplex_apply_of_im_pos τ₁.im_pos
  have hofₙ : (ofComplex (Function.Periodic.invQParam (n : ℝ) q) : ℍ) = τₙ :=
    ofComplex_apply_of_im_pos τₙ.im_pos
  have hscale : corScaleGL n • τₙ = τ₁ := by
    apply UpperHalfPlane.ext
    rw [corScaleGL_smul n τₙ]
    change Function.Periodic.invQParam (n : ℝ) q / (n : ℂ) = Function.Periodic.invQParam 1 q
    rw [invQParam_nat_eq_mul n q, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  rw [UpperHalfPlane.cuspFunction, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
    Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
  simp only [Function.comp_apply, hof₁, hofₙ, RiemannSurface.MeromorphicFunction.finitePart_def,
    corComapRight_apply_ofQuotient, hscale]

private lemma single_one_mul_derivative_expand (d : ℕ+) (f : LaurentSeries ℂ) :
    HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ (LaurentSeries.expand ℂ d f) =
      (d : ℂ) • LaurentSeries.expand ℂ d
        (HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ f) := by
  ext k
  rw [HahnSeries.coeff_single_mul, LaurentSeries.coeff_derivative_sub_one,
    HahnSeries.coeff_smul, smul_eq_mul, one_mul, zsmul_eq_mul]
  by_cases hd : ((d : ℕ) : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hd
    rw [LaurentSeries.coeff_expand_mul, LaurentSeries.coeff_expand_mul]
    have h2 : (HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ f).coeff m =
        (m : ℂ) * f.coeff m := by
      rw [HahnSeries.coeff_single_mul, LaurentSeries.coeff_derivative_sub_one]
      simp [zsmul_eq_mul]
    rw [h2, Int.cast_mul, Int.cast_natCast]; ring
  · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hd,
      LaurentSeries.coeff_expand_of_not_dvd d _ hd]
    ring

lemma gamma1InterUpper_map_le_conj_corScaleGL (M n : ℕ) [NeZero n] :
    (gamma1InterUpper M n).map (Matrix.SpecialLinearGroup.mapGL ℝ) ≤
      ConjAct.toConjAct (corScaleGL n)⁻¹ • (Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ) := by
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨δ, hδ, hconj⟩ := corScaleGL_conj_mem_Gamma1 hγ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
    ConjAct.toConjAct_smul, hconj]
  exact Subgroup.mem_map_of_mem _ hδ

/-- Level-`Δ` restriction of `E₄`. -/
def E4Cor (M n : ℕ) :
    ModularForm ((gamma1InterUpper M n).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 4 :=
  ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₄

/-- Level-`Δ` restriction of `E₆`. -/
def E6Cor (M n : ℕ) :
    ModularForm ((gamma1InterUpper M n).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 6 :=
  ModularForm.restrict (Subgroup.map_le_range _ _) ModularForm.E₆

/-- Level-`Δ` restriction of `Δ = CuspForm.discriminant`. -/
def discCor (M n : ℕ) :
    ModularForm ((gamma1InterUpper M n).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 12 :=
  ModularForm.restrict (Subgroup.map_le_range _ _)
    (CuspForm.toModularFormₗ CuspForm.discriminant)

/-- Weight-`14` denominator `E₄² E₆` on `Δ = Γ₁(M) ∩ Γ⁰(n)`. -/
def serreDerivJDenCor (M n : ℕ) :
    ModularForm ((gamma1InterUpper M n).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 14 :=
  (((E4Cor M n).mul (E4Cor M n)).mul (E6Cor M n)).mcast (by omega)

/-- Weight-`14` numerator `-(F ∣[2] α_n) · Δ` on `Δ = Γ₁(M) ∩ Γ⁰(n)`. -/
def translateNumCor (M n : ℕ) [NeZero n]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    ModularForm ((gamma1InterUpper M n).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 14 :=
  let Ftr : ModularForm ((gamma1InterUpper M n).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
    ModularForm.restrict (gamma1InterUpper_map_le_conj_corScaleGL M n)
      (CuspForm.toModularFormₗ (CuspForm.translate F (corScaleGL n)));
  -((Ftr.mul (discCor M n)).mcast (by omega))

@[simp]
private lemma serreDerivJDenCor_apply (M n : ℕ) (z : ℍ) :
    serreDerivJDenCor M n z = ModularForm.E₄ z ^ 2 * ModularForm.E₆ z := by
  unfold serreDerivJDenCor E4Cor E6Cor
  simp only [ModularForm.coe_mcast, ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_restrict]
  ring

@[simp]
private lemma translateNumCor_apply (M n : ℕ) [NeZero n]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (z : ℍ) :
    translateNumCor M n F z =
      -(CuspForm.translate F (corScaleGL n) z * ModularForm.discriminant z) := by
  unfold translateNumCor discCor
  change -((ModularForm.restrict _
      (CuspForm.toModularFormₗ (CuspForm.translate F (corScaleGL n)))).mul
    (ModularForm.restrict _ (CuspForm.toModularFormₗ CuspForm.discriminant)) z) = _
  rw [ModularForm.coe_mul, Pi.mul_apply, ModularForm.coe_restrict, ModularForm.coe_restrict,
    CuspForm.toModularFormₗ_apply, CuspForm.toModularFormₗ_apply, CuspForm.coe_discriminant]

/-- Meromorphic quotient `-(F ∣[2] α_n) Δ / (E₄² E₆)` on the correspondence curve `X_Δ`. -/
def translateQuotientJ (M n : ℕ) [NeZero M] [NeZero n]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    RiemannSurface.MeromorphicFunction (X1Cor M n) :=
  Subgroup.compactifiedQuotientComap
    (Subgroup.detOnePSLImage_map_mapGL (gamma1InterUpper M n)).symm.le
    (_root_.ModularForm.exists_meromorphicFunction_div (translateNumCor M n F)
      (serreDerivJDenCor M n)).choose

theorem translateQuotientJ_ofQuotient_mk_of_ne_zero (M n : ℕ) [NeZero M] [NeZero n]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (z : ℍ)
    (hE4 : ModularForm.E₄ z ≠ 0) (hE6 : ModularForm.E₆ z ≠ 0) :
    translateQuotientJ M n F (.ofQuotient (Quotient.mk _ z)) =
      ((-(CuspForm.translate F (corScaleGL n) z * ModularForm.discriminant z) /
          (ModularForm.E₄ z ^ 2 * ModularForm.E₆ z) : ℂ) : OnePoint ℂ) := by
  have hden : serreDerivJDenCor M n z ≠ 0 := by
    rw [serreDerivJDenCor_apply]; exact mul_ne_zero (pow_ne_zero 2 hE4) hE6
  have hspec := (_root_.ModularForm.exists_meromorphicFunction_div (translateNumCor M n F)
    (serreDerivJDenCor M n)).choose_spec.2 z hden
  unfold translateQuotientJ
  rw [Subgroup.compactifiedQuotientComap_apply, compactifiedQuotientMap_ofQuotient,
    TauCeti.Setoid.map_of_le_mk, hspec, translateNumCor_apply, serreDerivJDenCor_apply]

private lemma translate_corScaleGL_apply (M n : ℕ) [NeZero n]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (z : ℍ) :
    CuspForm.translate F (corScaleGL n) z = (n : ℂ)⁻¹ * F (corScaleGL n • z) := by
  have hdet : 0 < ((corScaleGL n).det : ℝ) := corScaleGL_det_pos n
  rw [CuspForm.coe_translate, ModularForm.slash_apply_of_det_pos 2 hdet]
  have hden : UpperHalfPlane.denom (corScaleGL n) z = (n : ℂ) := by
    simp [UpperHalfPlane.denom, corScaleGL_coe n]
  have habs : |(corScaleGL n).det.val| = (n : ℝ) := by
    rw [abs_of_pos hdet, corScaleGL_det n]
  rw [hden, habs, Complex.ofReal_natCast, show (2 : ℤ) - 1 = (1 : ℤ) by norm_num, zpow_one,
    _root_.zpow_neg, show (n : ℂ) ^ (2 : ℤ) = (n : ℂ) ^ (2 : ℕ) by norm_cast]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn0]

private lemma laurentQExpansion_translateQuotientJ (M n : ℕ) [NeZero M] [NeZero n]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    let d : ℕ+ := ⟨n, NeZero.pos n⟩
    Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1Cor M n)
        (translateQuotientJ M n F) =
      ((n : ℂ)⁻¹ • (qExpansion 1 F : LaurentSeries ℂ)) *
        (LaurentSeries.expand ℂ d
          (HahnSeries.single (1 : ℤ) (1 : ℂ) *
            LaurentSeries.derivative ℂ
              (TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j)))⁻¹ := by
  dsimp only
  let d : ℕ+ := ⟨n, NeZero.pos n⟩
  rw [Subgroup.CompactifiedQuotient.laurentQExpansion_apply]
  simp only [cuspDatumInftyX1Cor_width, cuspDatumInftyX1Cor_scaling, inv_one, one_smul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hE4_an := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL
  have hE6_an := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ one_pos
    one_mem_strictPeriods_SL
  have hΔ_an := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hF_an := ModularFormClass.analyticAt_cuspFunction_zero F one_pos
    (one_mem_strictPeriods_Gamma1 M)
  have hE46_ev : ∀ᶠ z : ℍ in atImInfty, ModularForm.E₄ z ≠ 0 ∧ ModularForm.E₆ z ≠ 0 :=
    ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).eventually_ne one_ne_zero).and
      ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).eventually_ne one_ne_zero)
  let denFun : ℍ → ℂ :=
    fun z ↦ -(ModularForm.E₄ z ^ 2 * ModularForm.E₆ z / ModularForm.discriminant z)
  have hcusp_eq : UpperHalfPlane.cuspFunction (n : ℝ) (fun z : ℍ ↦
        (translateQuotientJ M n F).finitePart (.ofQuotient (Quotient.mk _ z))) =ᶠ[𝓝[≠] 0]
      UpperHalfPlane.cuspFunction (n : ℝ)
        (fun z ↦ CuspForm.translate F (corScaleGL n) z / denFun z) := by
    obtain ⟨B, -, hB⟩ := (atImInfty_basis.eventually_iff).mp hE46_ev
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
        (Real.exp_pos (-2 * Real.pi * max B 1 / (n : ℝ))))] with q hq0 hqb
    have hlt_exp : ‖q‖ < Real.exp (-2 * Real.pi * max B 1 / (n : ℝ)) := mem_ball_zero_iff.mp hqb
    have hlt1 : ‖q‖ < 1 := lt_of_lt_of_le hlt_exp (Real.exp_le_one_iff.mpr (by
      have _h1 : (0 : ℝ) ≤ max B 1 := le_trans zero_le_one (le_max_right B 1)
      have h2 : (0 : ℝ) ≤ 2 * Real.pi * max B 1 / (n : ℝ) := by positivity
      linarith [show -2 * Real.pi * max B 1 / (n : ℝ) = -(2 * Real.pi * max B 1 / (n : ℝ)) by
        ring]))
    let τ : ℍ := ⟨Function.Periodic.invQParam (n : ℝ) q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one hn_pos hlt1 hq0⟩
    have hof : (ofComplex (Function.Periodic.invQParam (n : ℝ) q) : ℍ) = τ :=
      ofComplex_apply_of_im_pos τ.im_pos
    have hqτ : Function.Periodic.qParam (n : ℝ) (τ : ℂ) = q :=
      Function.Periodic.qParam_right_inv hn_pos.ne' hq0
    rw [← hqτ, norm_qParam_eq_exp (n : ℝ) τ, Real.exp_lt_exp] at hlt_exp
    have hB_le : B ≤ τ.im := by
      have := (div_lt_div_iff_of_pos_right hn_pos).mp hlt_exp
      exact le_of_lt (lt_of_le_of_lt (le_max_left B 1) (by nlinarith [Real.pi_pos]))
    obtain ⟨h4, h6⟩ := hB hB_le
    rw [UpperHalfPlane.cuspFunction, UpperHalfPlane.cuspFunction,
      Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
      Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
    simp only [Function.comp_apply, hof]
    rw [RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      (translateQuotientJ_ofQuotient_mk_of_ne_zero M n F τ h4 h6)]
    have hΔne : ModularForm.discriminant τ ≠ 0 := by
      rw [← CuspForm.coe_discriminant]; exact ModularForm.discriminant_ne_zero τ
    dsimp only [denFun]
    field_simp [h4, h6, hΔne]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_congr hcusp_eq]
  have htr_cusp : UpperHalfPlane.cuspFunction (n : ℝ)
        (fun z ↦ CuspForm.translate F (corScaleGL n) z) =ᶠ[𝓝[≠] 0]
      UpperHalfPlane.cuspFunction 1 (fun z ↦ (n : ℂ)⁻¹ * F z) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq0 hqb
    have hlt1 : ‖q‖ < 1 := mem_ball_zero_iff.mp hqb
    let τ₁ : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hlt1 hq0⟩
    let τₙ : ℍ := ⟨Function.Periodic.invQParam (n : ℝ) q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one hn_pos hlt1 hq0⟩
    have hof₁ : (ofComplex (Function.Periodic.invQParam 1 q) : ℍ) = τ₁ :=
      ofComplex_apply_of_im_pos τ₁.im_pos
    have hofₙ : (ofComplex (Function.Periodic.invQParam (n : ℝ) q) : ℍ) = τₙ :=
      ofComplex_apply_of_im_pos τₙ.im_pos
    have hscale : corScaleGL n • τₙ = τ₁ := by
      apply UpperHalfPlane.ext
      rw [corScaleGL_smul n τₙ]
      change Function.Periodic.invQParam (n : ℝ) q / (n : ℂ) = Function.Periodic.invQParam 1 q
      rw [invQParam_nat_eq_mul n q, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    rw [UpperHalfPlane.cuspFunction, UpperHalfPlane.cuspFunction,
      Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
      Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
    simp only [Function.comp_apply, hof₁, hofₙ, translate_corScaleGL_apply, hscale]
  have hF_scaled_mer : MeromorphicAt (UpperHalfPlane.cuspFunction 1 (fun z ↦ (n : ℂ)⁻¹ * F z)) 0 :=
    ((analyticAt_const (x := (0 : ℂ)) (v := (n : ℂ)⁻¹)).meromorphicAt.mul
      hF_an.meromorphicAt).congr (by
      filter_upwards [self_mem_nhdsWithin] with q hq0
      simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0])
  have htr_mer : MeromorphicAt
      (UpperHalfPlane.cuspFunction (n : ℝ) (fun z ↦ CuspForm.translate F (corScaleGL n) z)) 0 :=
    hF_scaled_mer.congr htr_cusp.symm
  have hden_per : Function.Periodic (denFun ∘ ofComplex) 1 := fun w ↦ by
    have h4 := SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
      one_mem_strictPeriods_SL w
    have h6 := SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
      one_mem_strictPeriods_SL w
    have hΔ := SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL w
    simp only [Function.comp_apply, Complex.ofReal_one,
      denFun, ← CuspForm.coe_discriminant] at h4 h6 hΔ ⊢
    rw [h4, h6, hΔ]
  have hden_mer1 : MeromorphicAt (UpperHalfPlane.cuspFunction 1 denFun) 0 := by
    have h1 : UpperHalfPlane.cuspFunction 1 denFun =ᶠ[𝓝[≠] 0]
        fun q ↦ -(UpperHalfPlane.cuspFunction 1 ModularForm.E₄ q ^ 2 *
          UpperHalfPlane.cuspFunction 1 ModularForm.E₆ q /
          UpperHalfPlane.cuspFunction 1 CuspForm.discriminant q) := by
      filter_upwards [self_mem_nhdsWithin] with q hq0
      simp only [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
        Function.comp_apply, denFun, CuspForm.coe_discriminant]
    exact (((hE4_an.meromorphicAt.pow 2).mul hE6_an.meromorphicAt).div
      hΔ_an.meromorphicAt).neg.congr h1.symm
  have hden_mer_n : MeromorphicAt (UpperHalfPlane.cuspFunction (n : ℝ) denFun) 0 := by
    let k : ℕ := (-(meromorphicOrderAt (UpperHalfPlane.cuspFunction 1 denFun) 0).untop₀).toNat
    have hk : ((-k : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (UpperHalfPlane.cuspFunction 1 denFun) 0 := by
      cases hn : meromorphicOrderAt (UpperHalfPlane.cuspFunction 1 denFun) 0 using
          WithTop.recTopCoe with
      | top => exact le_top
      | coe m => simp only [k, hn, WithTop.untop₀_coe]; exact WithTop.coe_le_coe.mpr (by omega)
    set g : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam 1 τ ^ k * denFun τ
    have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 g) 0 :=
      TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hden_mer1 hk
    have hgper : Function.Periodic (g ∘ ofComplex) 1 := fun w ↦ by
      have hqp := TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := (1 : ℝ)) w
      simp only [Function.comp_apply, Complex.ofReal_one] at hqp
      simpa [g] using congrArg₂ (fun a b ↦ a ^ k * b) hqp (hden_per w)
    have han' := TauCeti.analyticAt_cuspFunction_nat_mul one_ne_zero d.pos hgper han
    have hg_eq : (fun τ : ℍ ↦ Function.Periodic.qParam (n : ℝ) τ ^ (n * k) * denFun τ) = g := by
      funext τ
      have hq := TauCeti.Periodic.qParam_nat_mul_pow (h := (1 : ℝ)) d.ne_zero (τ : ℂ)
      simp only [d, PNat.mk_coe, mul_one] at hq
      simp only [g, pow_mul, hq]
    have han'' : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (n : ℝ)
        (fun τ ↦ Function.Periodic.qParam (n : ℝ) τ ^ (n * k) * denFun τ)) 0 := by
      simpa [d, hg_eq] using han'
    have htw :=
      TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq hn_pos (n * k) denFun
    have hinv : UpperHalfPlane.cuspFunction (n : ℝ) denFun =ᶠ[𝓝[≠] 0]
        fun q ↦ (q ^ (n * k))⁻¹ * UpperHalfPlane.cuspFunction (n : ℝ)
          (fun τ ↦ Function.Periodic.qParam (n : ℝ) τ ^ (n * k) * denFun τ) q := by
      filter_upwards [htw, self_mem_nhdsWithin] with q h1 hq0
      rw [h1, inv_mul_cancel_left₀ (pow_ne_zero (n * k) hq0)]
    exact ((analyticAt_id.pow (n * k)).meromorphicAt.inv.mul han''.meromorphicAt).congr hinv.symm
  have hdiv_eq : TauCeti.UpperHalfPlane.laurentQExpansion (n : ℝ)
      (fun z ↦ CuspForm.translate F (corScaleGL n) z / denFun z) =
      TauCeti.UpperHalfPlane.laurentQExpansion (n : ℝ)
        (fun z ↦ CuspForm.translate F (corScaleGL n) z) /
      TauCeti.UpperHalfPlane.laurentQExpansion (n : ℝ) denFun :=
    TauCeti.UpperHalfPlane.laurentQExpansion_div htr_mer hden_mer_n
  rw [hdiv_eq, div_eq_mul_inv]
  congr 1
  · rw [laurentQExpansion_congr_width hn_pos one_pos htr_mer htr_cusp]
    change TauCeti.UpperHalfPlane.laurentQExpansion 1 ((fun _ ↦ (n : ℂ)⁻¹) * ⇑F) = _
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul (meromorphicAt_cuspFunction_const _)
      hF_an.meromorphicAt, TauCeti.UpperHalfPlane.laurentQExpansion_const,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hF_an,
      HahnSeries.C_mul_eq_smul]
  · congr 1
    have hpm := TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul hden_per hden_mer1 d
    simp only [d, PNat.mk_coe, mul_one] at hpm
    rw [hpm]
    congr 1
    rw [laurentQExpansion_deriv_j]
    have h1 : TauCeti.UpperHalfPlane.laurentQExpansion 1 denFun =
        -((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.E₄ ^ 2 *
          TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.E₆) /
          TauCeti.UpperHalfPlane.laurentQExpansion 1 CuspForm.discriminant) := by
      have hfun : denFun = -(⇑ModularForm.E₄ ^ 2 * ⇑ModularForm.E₆ / ⇑CuspForm.discriminant) := by
        funext z; simp [denFun, CuspForm.coe_discriminant]
      have hE4sq : MeromorphicAt (UpperHalfPlane.cuspFunction 1 (⇑ModularForm.E₄ ^ 2)) 0 :=
        (hE4_an.meromorphicAt.pow 2).congr (by
          filter_upwards [self_mem_nhdsWithin] with q hq0
          simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0])
      have hnum : MeromorphicAt
          (UpperHalfPlane.cuspFunction 1 (⇑ModularForm.E₄ ^ 2 * ⇑ModularForm.E₆)) 0 :=
        (hE4sq.mul hE6_an.meromorphicAt).congr (by
          filter_upwards [self_mem_nhdsWithin] with q hq0
          simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0])
      have hquo : MeromorphicAt
          (UpperHalfPlane.cuspFunction 1
            (⇑ModularForm.E₄ ^ 2 * ⇑ModularForm.E₆ / ⇑CuspForm.discriminant)) 0 :=
        (hnum.div hΔ_an.meromorphicAt).congr (by
          filter_upwards [self_mem_nhdsWithin] with q hq0
          simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0])
      rw [hfun, TauCeti.UpperHalfPlane.laurentQExpansion_neg hquo,
        TauCeti.UpperHalfPlane.laurentQExpansion_div hnum hΔ_an.meromorphicAt,
        TauCeti.UpperHalfPlane.laurentQExpansion_mul hE4sq hE6_an.meromorphicAt,
        TauCeti.UpperHalfPlane.laurentQExpansion_pow hE4_an.meromorphicAt 2]
    rw [h1, TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hE4_an,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hE6_an,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ_an, CuspForm.coe_discriminant]
    exact (neg_div (R := LaurentSeries ℂ) _ _).symm

/-- Transcendence of `corComapLeft M n (jFuncX1 M)` over `ℂ` in `ℳ(X_Δ)`. -/
theorem transcendental_corComapLeft_jFuncX1 (M n : ℕ) [NeZero M] :
    Transcendental ℂ (corComapLeft M n (jFuncX1 M)) :=
  fun ha ↦ transcendental_jFuncX1 M
    ((isAlgebraic_algHom_iff (corComapLeft M n) (corComapLeft M n).injective).mp ha)

/-- Transcendence of `corComapRight M n (jFuncX1 M)` over `ℂ` in `ℳ(X_Δ)`. -/
theorem transcendental_corComapRight_jFuncX1 (M n : ℕ) [NeZero M] [NeZero n] :
    Transcendental ℂ (corComapRight M n (jFuncX1 M)) :=
  fun ha ↦ transcendental_jFuncX1 M
    ((isAlgebraic_algHom_iff (corComapRight M n) (corComapRight M n).injective).mp ha)

/-- Separability of `ℳ(X_Δ)` over `ℂ(π₁^* j)`. -/
theorem isSeparable_adjoin_corComapLeft_jFuncX1 {M : ℕ} [NeZero M] (hM : 5 ≤ M) (n : ℕ)
    [NeZero n] :
    Algebra.IsSeparable ℂ⟮corComapLeft M n (jFuncX1 M)⟯
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) := by
  have hx₁ := transcendental_corComapLeft_jFuncX1 M n
  let _ := ratFuncAlgebraOfTranscendental hx₁
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx₁
  have _ : FiniteDimensional (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    isFunctionField_iff_functionField.mp (isFunctionField_X1Cor hM n)
  have hsep : Algebra.IsSeparable (RatFunc ℂ)
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) := Algebra.IsSeparable.of_integral _ _
  have hX : corComapLeft M n (jFuncX1 M) =
      algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) RatFunc.X := by
    rw [algebraMap_ratFuncAlgebraOfTranscendental_apply]
    simp [RatFunc.algEquivOfTranscendental_X]
  rw [hX]
  exact (TauCeti.isSeparable_adjoin_algebraMap_X_iff (k := ℂ)
    (F := RiemannSurface.MeromorphicFunction (X1Cor M n))).mpr hsep

/-- Separability of `ℳ(X_Δ)` over `ℂ(π₂^* j)`. -/
theorem isSeparable_adjoin_corComapRight_jFuncX1 {M : ℕ} [NeZero M] (hM : 5 ≤ M) (n : ℕ)
    [NeZero n] :
    Algebra.IsSeparable ℂ⟮corComapRight M n (jFuncX1 M)⟯
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) := by
  have hx₂ := transcendental_corComapRight_jFuncX1 M n
  let _ := ratFuncAlgebraOfTranscendental hx₂
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx₂
  have _ : FiniteDimensional (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) :=
    isFunctionField_iff_functionField.mp (isFunctionField_X1Cor hM n)
  have hsep : Algebra.IsSeparable (RatFunc ℂ)
      (RiemannSurface.MeromorphicFunction (X1Cor M n)) := Algebra.IsSeparable.of_integral _ _
  have hX : corComapRight M n (jFuncX1 M) =
      algebraMap (RatFunc ℂ) (RiemannSurface.MeromorphicFunction (X1Cor M n)) RatFunc.X := by
    rw [algebraMap_ratFuncAlgebraOfTranscendental_apply]
    simp [RatFunc.algEquivOfTranscendental_X]
  rw [hX]
  exact (TauCeti.isSeparable_adjoin_algebraMap_X_iff (k := ℂ)
    (F := RiemannSurface.MeromorphicFunction (X1Cor M n))).mpr hsep

/-- Identification `π₂^*(g_F) · d(π₂^* j)/d(π₁^* j) = translateQuotientJ M n F` in `ℳ(X_Δ)`. -/
theorem corComapRight_cuspFormQuotientJ_mul_deriv_eq_translateQuotientJ
    {M : ℕ} [NeZero M] (_hM : 5 ≤ M) (n : ℕ) [NeZero n]
    [Algebra.IsSeparable ℂ⟮corComapLeft M n (jFuncX1 M)⟯
      (RiemannSurface.MeromorphicFunction (X1Cor M n))]
    (F : CuspForm ((Gamma1 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) :
    corComapRight M n (cuspFormQuotientJ M F) *
        derivativeOfSeparating (transcendental_corComapLeft_jFuncX1 M n)
          (corComapRight M n (jFuncX1 M)) =
      translateQuotientJ M n F := by
  let d : ℕ+ := ⟨n, NeZero.pos n⟩
  let e : RiemannSurface.MeromorphicFunction (X1Cor M n) →ₐ[ℂ] LaurentSeries ℂ :=
    Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyX1Cor M n)
  apply Subgroup.CompactifiedQuotient.laurentQExpansion_injective (cuspDatumInftyX1Cor M n)
  have hDrel : KaehlerDifferential.D ℂ _ (corComapRight M n (jFuncX1 M)) =
      derivativeOfSeparating (transcendental_corComapLeft_jFuncX1 M n)
          (corComapRight M n (jFuncX1 M)) •
        KaehlerDifferential.D ℂ _ (corComapLeft M n (jFuncX1 M)) :=
    (derivativeOfSeparating_smul_D (transcendental_corComapLeft_jFuncX1 M n)
      (corComapRight M n (jFuncX1 M))).symm
  have hder := TauCeti.derivative_algHom_eq_mul_of_D_eq_smul (e := e) hDrel
  have hj_ser := laurentQExpansion_jFuncX1 M
  set J : LaurentSeries ℂ := TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j
  set DJ : LaurentSeries ℂ := HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ J
  have hej₁ : e (corComapLeft M n (jFuncX1 M)) = LaurentSeries.expand ℂ d J := by
    dsimp only [e, J]; rw [laurentQExpansion_corComapLeft, hj_ser]
  have hej₂ : e (corComapRight M n (jFuncX1 M)) = J := by
    dsimp only [e, J]; rw [laurentQExpansion_corComapRight, hj_ser]
  rw [hej₁, hej₂] at hder
  have hDJ_rel : DJ =
      e (derivativeOfSeparating (transcendental_corComapLeft_jFuncX1 M n)
          (corComapRight M n (jFuncX1 M))) *
        ((d : ℂ) • LaurentSeries.expand ℂ d DJ) := by
    have hmul := congrArg (HahnSeries.single (1 : ℤ) (1 : ℂ) * ·) hder
    rw [mul_left_comm, single_one_mul_derivative_expand d J] at hmul
    exact hmul
  have hDJ_ne : DJ ≠ 0 := by
    intro h0
    have h1 := laurentQExpansion_deriv_j
    rw [show HahnSeries.single (1 : ℤ) (1 : ℂ) * LaurentSeries.derivative ℂ J = 0 from h0] at h1
    have hnum_ne : ((qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ^ 2 *
        (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ)) ≠ 0 := by
      have hE4 : (qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ≠ 0 := fun h ↦ by
        have hc := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff 0) h
        have h0' := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (qExpansion 1 ModularForm.E₄) 0
        rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h0'
        rw [h0', EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at hc
        exact one_ne_zero hc
      have hE6 : (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ) ≠ 0 := fun h ↦ by
        have hc := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff 0) h
        have h0' := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (qExpansion 1 ModularForm.E₆) 0
        rw [show ((0 : ℕ) : ℤ) = 0 from rfl] at h0'
        rw [h0', EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩] at hc
        exact one_ne_zero hc
      exact mul_ne_zero (pow_ne_zero 2 hE4) hE6
    have hΔ_ne : (qExpansion 1 ModularForm.discriminant : LaurentSeries ℂ) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff 1) h
      have h1' := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
        (qExpansion 1 ModularForm.discriminant) 1
      rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at h1'
      rw [h1', ModularForm.discriminant_qExpansion_coeff_one] at hc
      exact one_ne_zero hc
    exact (div_ne_zero (neg_ne_zero.mpr hnum_ne) hΔ_ne) h1.symm
  have hexpDJ_ne : LaurentSeries.expand ℂ d DJ ≠ 0 := by
    intro h0; exact hDJ_ne ((LaurentSeries.expand ℂ d).injective (by simpa using h0))
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hder_eq : e (derivativeOfSeparating (transcendental_corComapLeft_jFuncX1 M n)
        (corComapRight M n (jFuncX1 M))) =
      (n : ℂ)⁻¹ • (DJ * (LaurentSeries.expand ℂ d DJ)⁻¹) := by
    have hden_ne : (d : ℂ) • LaurentSeries.expand ℂ d DJ ≠ 0 :=
      smul_ne_zero (by simpa [d] using hn0) hexpDJ_ne
    have hdiv := eq_div_of_mul_eq hden_ne hDJ_rel.symm
    rw [hdiv, div_eq_mul_inv, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_inv]
    have hCinv : (HahnSeries.C (d : ℂ) : LaurentSeries ℂ)⁻¹ = HahnSeries.C (n : ℂ)⁻¹ := by
      have h1 : (HahnSeries.C (d : ℂ) : LaurentSeries ℂ) = HahnSeries.C (n : ℂ) := rfl
      rw [h1, ← map_inv₀ (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]
    rw [hCinv]; ring
  have hgF : e (corComapRight M n (cuspFormQuotientJ M F)) =
      (qExpansion 1 F : LaurentSeries ℂ) * DJ⁻¹ := by
    dsimp only [e]
    rw [laurentQExpansion_corComapRight, laurentQExpansion_cuspFormQuotientJ,
      show DJ = -((qExpansion 1 ModularForm.E₄ : LaurentSeries ℂ) ^ 2 *
        (qExpansion 1 ModularForm.E₆ : LaurentSeries ℂ)) /
        (qExpansion 1 ModularForm.discriminant : LaurentSeries ℂ) from laurentQExpansion_deriv_j]
    rw [neg_div (R := LaurentSeries ℂ), inv_neg, inv_div, mul_neg, mul_div_assoc]
  change e (corComapRight M n (cuspFormQuotientJ M F) *
      derivativeOfSeparating (transcendental_corComapLeft_jFuncX1 M n)
        (corComapRight M n (jFuncX1 M))) =
    e (translateQuotientJ M n F)
  rw [map_mul, hgF, hder_eq, laurentQExpansion_translateQuotientJ]
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc (qExpansion 1 F : LaurentSeries ℂ),
    inv_mul_cancel₀ hDJ_ne, mul_one]

end CuspAndDerivative

end PaperLib.GaloisRepresentation.ModularNewform.ModularDifferential
