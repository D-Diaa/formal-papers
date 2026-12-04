/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.SiegelL2Forms

import PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
import PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
import PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivariant `C^1` Lift of Relative `(𝔤, K)` `1`-Cochains to the Positive-Definite Cone

Lifts any `C^1` relative `(𝔤, K)` `1`-cochain `η : CartanH1 1 ρ` of a unitary strongly continuous
Hilbert representation `(ρ, W)` of `SL(N, 𝕜)` (`1 ≤ N`) to a `C^1`, scale-invariant,
`SL(N, 𝕜)`-equivariant, radial-vanishing `1`-form `liftOneForm hN η` on `posDefCone 𝕜 N` via
exponential-product coordinates (`contDiff_rep_prodExp`) and the inverse function theorem
(`ContDiffAt.to_localInverse`), under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`).
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex
open PaperLib.Algebra.KTheory.BorelRegulator.CartanH1Inversion
open PaperLib.Algebra.KTheory.BorelRegulator.ConeKernel
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.SiegelL2Forms
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped BigOperators ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Matrix
  NNReal
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex.CartanCochain
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CartanH1Inversion.CartanH1
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie

namespace PaperLib.Algebra.KTheory.BorelRegulator.ConeFormLift

/-! ### 0. Closed Relative `(𝔤, K)` `2`-Cochain from `coneTwoForm` -/

section CartanPullback

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}

/-- Inclusion of `SymLie 𝕜 N` into `HermSpace 𝕜 N` (`\label{def:br-slf-cartan}`). -/
@[expose]
def symToHerm (X : SymLie 𝕜 N) : HermSpace 𝕜 N := ⟨X.val, X.herm⟩

/-- Closed `C^1` relative `(𝔤, K)` `2`-cochain `cartanTwoForm` induced by `coneTwoForm`
(`\label{def:br-slf-cartan}`). -/
def cartanTwoForm (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ) : CartanCochain 2 ρ where
  toAlt :=
    { toFun := fun v ↦
        coneTwoForm μ ρ γ hermOne ((2 : ℝ) • symToHerm (v 0)) ((2 : ℝ) • symToHerm (v 1))
      map_update_add' := @fun inst v i x y ↦ by
        obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          have hadd : (2 : ℝ) • symToHerm (x + y) =
              (2 : ℝ) • symToHerm x + (2 : ℝ) • symToHerm y :=
            HermSpace.ext (by simp [symToHerm, smul_add])
          rw [hadd, coneTwoForm_add_left]
        · simp only [Fin.mk_one, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          have hadd : (2 : ℝ) • symToHerm (x + y) =
              (2 : ℝ) • symToHerm x + (2 : ℝ) • symToHerm y :=
            HermSpace.ext (by simp [symToHerm, smul_add])
          rw [hadd, coneTwoForm_add_right]
      map_update_smul' := @fun inst v i c x ↦ by
        obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          have hsm : (2 : ℝ) • symToHerm (c • x) = c • ((2 : ℝ) • symToHerm x) :=
            HermSpace.ext (by
              ext a b
              change ((2 : ℝ) • (c • x).val) a b = (c • ((2 : ℝ) • x.val)) a b
              simp [SymLie.val_smul, RCLike.real_smul_eq_coe_mul]; ring)
          rw [hsm, coneTwoForm_smul_left]; rfl
        · simp only [Fin.mk_one, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          have hsm : (2 : ℝ) • symToHerm (c • x) = c • ((2 : ℝ) • symToHerm x) :=
            HermSpace.ext (by
              ext a b
              change ((2 : ℝ) • (c • x).val) a b = (c • ((2 : ℝ) • x.val)) a b
              simp [SymLie.val_smul, RCLike.real_smul_eq_coe_mul]; ring)
          rw [hsm, coneTwoForm_smul_right]; rfl
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        have h01 : v 0 = v 1 := by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hv | exact hv.symm
        rw [h01, coneTwoForm_self] }
  equivariant k hk v := by
    have hk_one : hermAct k hermOne = hermOne := HermSpace.ext <| by
      rw [hermAct_val]
      change k.1 * 1 * k.1ᴴ = 1
      rw [Matrix.mul_one]
      have h1 : k.1ᴴ * k.1 = 1 := hk
      exact mul_eq_one_comm.mp h1
    have hk_sym : ∀ X : SymLie 𝕜 N, (2 : ℝ) • symToHerm (conjSym k hk X) =
        hermAct k ((2 : ℝ) • symToHerm X) := fun X ↦ HermSpace.ext <| by
      rw [HermSpace.val_smul, hermAct_val, HermSpace.val_smul]
      change (2 : ℝ) • (k.1 * X.val * k.1ᴴ) = k.1 * ((2 : ℝ) • X.val) * k.1ᴴ
      simp
    change coneTwoForm μ ρ γ hermOne ((2 : ℝ) • symToHerm (conjSym k hk (v 0)))
        ((2 : ℝ) • symToHerm (conjSym k hk (v 1))) = _
    rw [hk_sym (v 0), hk_sym (v 1)]
    conv_lhs => rw [← hk_one]
    exact coneTwoForm_act hN μ hsc hγ_cont hγ_coc k hermOne_mem_posDefCone _ _

@[simp]
theorem cartanTwoForm_apply (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ) (v : Fin 2 → SymLie 𝕜 N) :
    (cartanTwoForm hN μ hsc hγ_cont hγ_coc).toAlt v =
      coneTwoForm μ ρ γ hermOne ((2 : ℝ) • symToHerm (v 0)) ((2 : ℝ) • symToHerm (v 1)) := by
  unfold cartanTwoForm; rfl

section ExpCalc
open scoped Matrix.Norms.Operator

/-- Smoothness of `t ↦ matToPi (slExp (t • M) ...).1` into `MatPi 𝕜 N`. -/
theorem contDiff_slExp_smul_val (M : Matrix (Fin N) (Fin N) 𝕜) (hM : M.trace = 0) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ ↦ matToPi (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])).1) := by
  have _ : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) 𝕜) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → 𝕜))
  let toPiL : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] MatPi 𝕜 N :=
    LinearMap.toContinuousLinearMap
      { toFun := matToPi, map_add' := matToPi_add, map_smul' := fun r A ↦ matToPi_smul r A }
  have hrew : (fun t : ℝ ↦ matToPi (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])).1) =
      fun t ↦ toPiL (NormedSpace.exp (t • M)) := funext fun t ↦ by rw [slExp_val]; rfl
  rw [hrew]
  have hexp : ContDiff ℝ (⊤ : ℕ∞)
      (NormedSpace.exp : Matrix (Fin N) (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜) :=
    AnalyticOnNhd.contDiff (fun A _ ↦ NormedSpace.exp_analytic A)
  exact toPiL.contDiff.comp (hexp.comp (contDiff_id.smul contDiff_const))

/-- Derivative at `0` of `t ↦ matToPi (slExp (t • M) ...).1` in `MatPi 𝕜 N`. -/
theorem hasDerivAt_slExp_smul_val (M : Matrix (Fin N) (Fin N) 𝕜) (hM : M.trace = 0) :
    HasDerivAt
      (fun t : ℝ ↦ matToPi (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])).1)
      (matToPi M) 0 := by
  have _ : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) 𝕜) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → 𝕜))
  let toPiL : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] MatPi 𝕜 N :=
    LinearMap.toContinuousLinearMap
      { toFun := matToPi, map_add' := matToPi_add, map_smul' := fun r A ↦ matToPi_smul r A }
  have hop := (hasDerivAt_exp_smul_const M (0 : ℝ)).congr_deriv (by
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul])
  have hrew : (fun t : ℝ ↦ matToPi (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])).1) =
      fun t ↦ toPiL (NormedSpace.exp (t • M)) := funext fun t ↦ by rw [slExp_val]; rfl
  rw [hrew]
  exact toPiL.hasFDerivAt.comp_hasDerivAt 0 hop

end ExpCalc

private def matMulB :
    MatPi 𝕜 N →L[ℝ] MatPi 𝕜 N →L[ℝ] MatPi 𝕜 N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ matToPi (matOfPi A * matOfPi B)
          map_add' := fun B₁ B₂ ↦ by rw [matOfPi_add, Matrix.mul_add, matToPi_add]
          map_smul' := fun r B ↦ by rw [matOfPi_smul, Matrix.mul_smul, matToPi_smul]; rfl }
      map_add' := fun A₁ A₂ ↦ by
        ext B i j
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, Pi.add_apply, matToPi_apply, matOfPi_add, Matrix.add_mul,
          Matrix.add_apply]
      map_smul' := fun r A ↦ by
        ext B i j
        simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, Pi.smul_apply, RingHom.id_apply, matToPi_apply, matOfPi_smul,
          Matrix.smul_mul, Matrix.smul_apply] }

private lemma matMulB_apply (A B : MatPi 𝕜 N) :
    (matMulB (𝕜 := 𝕜) (N := N)) A B = matToPi (matOfPi A * matOfPi B) := rfl

theorem hasDerivAt_hermAct_slExp (M : Matrix (Fin N) (Fin N) 𝕜) (hM : M.trace = 0)
    (V : HermSpace 𝕜 N) :
    HasDerivAt (fun t : ℝ ↦ hermAct (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])) V)
      ⟨M * V.val + V.val * Mᴴ, by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, V.herm.eq, add_comm]⟩
      0 := by
  have hexp : HasDerivAt
      (fun t : ℝ ↦ matToPi (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])).1)
      (matToPi M) 0 :=
    hasDerivAt_slExp_smul_val M hM
  let hconjL : MatPi 𝕜 N →L[ℝ] MatPi 𝕜 N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ matToPi (matOfPi A)ᴴ
        map_add' := fun A B ↦ by rw [matOfPi_add, Matrix.conjTranspose_add, matToPi_add]
        map_smul' := fun r A ↦ by ext i j; simp [RCLike.real_smul_eq_coe_mul] }
  have hexpH : HasDerivAt
      (fun t : ℝ ↦ matToPi (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])).1ᴴ)
      (matToPi Mᴴ) 0 := by
    have h1 := hconjL.hasFDerivAt.comp_hasDerivAt 0 hexp
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [hconjL])).congr_deriv
      (by simp [hconjL])
  let mulV : MatPi 𝕜 N →L[ℝ] MatPi 𝕜 N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ matToPi (matOfPi A * V.val)
        map_add' := fun A B ↦ by rw [matOfPi_add, Matrix.add_mul, matToPi_add]
        map_smul' := fun r A ↦ by rw [matOfPi_smul, Matrix.smul_mul, matToPi_smul]; rfl }
  have hmul := ((matMulB (𝕜 := 𝕜) (N := N)).hasFDerivAt.comp_hasDerivAt 0
    (mulV.hasFDerivAt.comp_hasDerivAt 0 hexp)).clm_apply hexpH
  have hval : HasDerivAt (fun t : ℝ ↦
      matToPi (hermAct (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])) V).val)
      (matToPi (M * V.val + V.val * Mᴴ)) 0 := by
    have h1 : (slExp ((0 : ℝ) • M) (by rw [Matrix.trace_smul, hM, smul_zero])).1 = 1 := by
      simp [slExp_zero]
    have hfn : (fun t : ℝ ↦
        matToPi (hermAct (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])) V).val) =
        fun t ↦ (matMulB (𝕜 := 𝕜) (N := N))
          (mulV (matToPi (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])).1))
          (matToPi (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])).1ᴴ) :=
      funext fun t ↦ by simp [matMulB_apply, mulV, hermAct_val]
    rw [hfn]
    refine hmul.congr_deriv ?_
    ext i j
    simp only [Function.comp_apply, matMulB_apply, mulV, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, matOfPi_matToPi, matToPi_apply, h1]
    rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.add_apply, add_comm]
  let hprojL : MatPi 𝕜 N →L[ℝ] HermSpace 𝕜 N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦
          (⟨(1 / 2 : ℝ) • (matOfPi A + (matOfPi A)ᴴ), by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
              Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]⟩ :
            HermSpace 𝕜 N)
        map_add' := fun _ _ ↦ HermSpace.ext (by
          simp [matOfPi_add, Matrix.conjTranspose_add, smul_add]; abel)
        map_smul' := fun r A ↦ HermSpace.ext (by
          ext i j; simp [matOfPi_smul, RCLike.real_smul_eq_coe_mul]; ring) }
  have hcomp := hprojL.hasFDerivAt.comp_hasDerivAt 0 hval
  have heq : (fun t : ℝ ↦ hprojL (matToPi (hermAct (slExp (t • M)
        (by rw [Matrix.trace_smul, hM, smul_zero])) V).val)) =
      fun t ↦ hermAct (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])) V :=
    funext fun t ↦ HermSpace.ext <| by
      change (1 / 2 : ℝ) • (matOfPi (matToPi (hermAct _ V).val) +
        (matOfPi (matToPi (hermAct _ V).val))ᴴ) = (hermAct _ V).val
      rw [matOfPi_matToPi, (hermAct _ V).herm.eq, ← two_smul ℝ, smul_smul]; norm_num
  have hderiv : hprojL (matToPi (M * V.val + V.val * Mᴴ)) =
      ⟨M * V.val + V.val * Mᴴ, by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, V.herm.eq, add_comm]⟩ :=
    HermSpace.ext <| by
      change (1 / 2 : ℝ) • (matOfPi (matToPi (M * V.val + V.val * Mᴴ)) +
        (matOfPi (matToPi (M * V.val + V.val * Mᴴ)))ᴴ) = M * V.val + V.val * Mᴴ
      rw [matOfPi_matToPi]
      have hH : (M * V.val + V.val * Mᴴ)ᴴ = M * V.val + V.val * Mᴴ := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, V.herm.eq, add_comm]
      rw [hH, ← two_smul ℝ, smul_smul]; norm_num
  exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall (congrFun heq.symm))).congr_deriv hderiv

/-- Exact `C^1` regularity and closedness `cartanDeriv ρ (cartanTwoForm ...) = 0`
(`\label{thm:br-slf-closed}`). -/
theorem cartanTwoForm_isDiff_and_closed (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ) :
    ∃ hdiff : IsDiffCochain ρ (cartanTwoForm hN μ hsc hγ_cont hγ_coc),
      cartanDeriv ρ (cartanTwoForm hN μ hsc hγ_cont hγ_coc) hdiff = 0 := by
  let α := cartanTwoForm hN μ hsc hγ_cont hγ_coc
  let dAct (M : Matrix (Fin N) (Fin N) 𝕜) (V : HermSpace 𝕜 N) : HermSpace 𝕜 N :=
    ⟨M * V.val + V.val * Mᴴ, by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, V.herm.eq, add_comm]⟩
  have hΩ_deriv : ∀ (M : Matrix (Fin N) (Fin N) 𝕜) (hM : M.trace = 0) (u v : HermSpace 𝕜 N),
      HasLieDeriv ρ M hM (coneTwoForm μ ρ γ hermOne u v)
        (fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q u v) hermOne (dAct M hermOne) +
          coneTwoForm μ ρ γ hermOne (dAct M u) v +
          coneTwoForm μ ρ γ hermOne u (dAct M v)) := by
    intro M hM u v
    change HasDerivAt (fun t : ℝ ↦
      ρ (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero]))
        (coneTwoForm μ ρ γ hermOne u v)) _ 0
    have heq : (fun t : ℝ ↦ ρ (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero]))
        (coneTwoForm μ ρ γ hermOne u v)) =
        fun t ↦ coneTwoForm μ ρ γ
          (hermAct (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])) hermOne)
          (hermAct (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])) u)
          (hermAct (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])) v) :=
      funext fun t ↦ (coneTwoForm_act hN μ hsc hγ_cont hγ_coc _ hermOne_mem_posDefCone u v).symm
    rw [heq]
    let g (t : ℝ) := slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])
    have hP0 : HasDerivAt (fun t ↦ hermAct (g t) hermOne) (dAct M hermOne) 0 :=
      hasDerivAt_hermAct_slExp M hM hermOne
    have hu0 : HasDerivAt (fun t ↦ hermAct (g t) u) (dAct M u) 0 :=
      hasDerivAt_hermAct_slExp M hM u
    have hv0 : HasDerivAt (fun t ↦ hermAct (g t) v) (dAct M v) 0 :=
      hasDerivAt_hermAct_slExp M hM v
    have hθ := contDiffOn_coneOneForm hN μ hsc hγ_cont hermOne_mem_posDefCone
    have hdθ : HasFDerivAt (fderiv ℝ (coneOneForm μ ρ γ hermOne))
        (fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) hermOne) hermOne :=
      (((hθ.contDiffAt (isOpen_posDefCone.mem_nhds hermOne_mem_posDefCone)).fderiv_right
        (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have hdθ' : HasFDerivAt (fderiv ℝ (coneOneForm μ ρ γ hermOne))
        (fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) hermOne) (hermAct (g 0) hermOne) := by
      simpa [g, slExp_zero] using hdθ
    have hdθ0 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hdθ' hP0
    have h1 := (hdθ0.clm_apply hu0).clm_apply hv0
    have h2 := (hdθ0.clm_apply hv0).clm_apply hu0
    have hsub := h1.sub h2
    have hfd_uv : fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q u v) hermOne (dAct M hermOne) =
        fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) hermOne (dAct M hermOne) u v -
        fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) hermOne (dAct M hermOne) v u := by
      have ha := (ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp _
        ((ContinuousLinearMap.apply ℝ (HermSpace 𝕜 N →L[ℝ] W) u).hasFDerivAt.comp hermOne hdθ)
      have hb := (ContinuousLinearMap.apply ℝ W u).hasFDerivAt.comp _
        ((ContinuousLinearMap.apply ℝ (HermSpace 𝕜 N →L[ℝ] W) v).hasFDerivAt.comp hermOne hdθ)
      have hfun : (fun Q ↦ coneTwoForm μ ρ γ Q u v) =
          (⇑(ContinuousLinearMap.apply ℝ W v) ∘
            ⇑(ContinuousLinearMap.apply ℝ (HermSpace 𝕜 N →L[ℝ] W) u) ∘
            fderiv ℝ (coneOneForm μ ρ γ hermOne)) -
          (⇑(ContinuousLinearMap.apply ℝ W u) ∘
            ⇑(ContinuousLinearMap.apply ℝ (HermSpace 𝕜 N →L[ℝ] W) v) ∘
            fderiv ℝ (coneOneForm μ ρ γ hermOne)) := rfl
      rw [hfun]
      exact congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L (dAct M hermOne)) (ha.sub hb).fderiv
    refine hsub.congr_deriv ?_
    rw [hfd_uv]
    simp only [g, zero_smul, slExp_zero, hermAct_one, Function.comp_apply, add_apply]
    change _ = _ + (fderiv ℝ (coneOneForm μ ρ γ hermOne) hermOne (dAct M u) v -
        fderiv ℝ (coneOneForm μ ρ γ hermOne) hermOne v (dAct M u)) +
      (fderiv ℝ (coneOneForm μ ρ γ hermOne) hermOne u (dAct M v) -
        fderiv ℝ (coneOneForm μ ρ γ hermOne) hermOne (dAct M v) u)
    abel
  have hdiff : IsDiffCochain ρ α := fun v ↦ by
    let u := (2 : ℝ) • symToHerm (v 0); let w := (2 : ℝ) • symToHerm (v 1)
    let L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] W :=
      { toFun := fun M ↦
          fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q u w) hermOne (dAct M hermOne) +
          coneTwoForm μ ρ γ hermOne (dAct M u) w + coneTwoForm μ ρ γ hermOne u (dAct M w)
        map_add' := fun M₁ M₂ ↦ by
          have hd : ∀ V : HermSpace 𝕜 N, dAct (M₁ + M₂) V = dAct M₁ V + dAct M₂ V := fun V ↦
            HermSpace.ext (by
              simp [dAct, Matrix.add_mul, Matrix.mul_add, Matrix.conjTranspose_add]; abel)
          rw [hd hermOne, hd u, hd w, map_add, coneTwoForm_add_left, coneTwoForm_add_right]
          abel
        map_smul' := fun r M ↦ by
          have hd : ∀ V : HermSpace 𝕜 N, dAct (r • M) V = r • dAct M V := fun V ↦
            HermSpace.ext (by
              ext i j; simp [dAct, RCLike.real_smul_eq_coe_mul])
          rw [hd hermOne, hd u, hd w, map_smul, RingHom.id_apply, coneTwoForm_smul_left,
            coneTwoForm_smul_right (u := u), smul_add, smul_add] }
    exact ⟨L, fun M hM ↦ hΩ_deriv M hM u w⟩
  refine ⟨hdiff, ?_⟩
  ext v
  rw [cartanDeriv_apply, CartanCochain.toAlt_zero, zero_apply, Fin.sum_univ_three]
  let X := v 0; let Y := v 1; let Z := v 2
  have hX : dAct X.val hermOne = (2 : ℝ) • symToHerm X := HermSpace.ext <| by
    change X.val * 1 + 1 * X.valᴴ = (2 : ℝ) • X.val
    rw [Matrix.mul_one, Matrix.one_mul, X.herm.eq, two_smul]
  have hY : dAct Y.val hermOne = (2 : ℝ) • symToHerm Y := HermSpace.ext <| by
    change Y.val * 1 + 1 * Y.valᴴ = (2 : ℝ) • Y.val
    rw [Matrix.mul_one, Matrix.one_mul, Y.herm.eq, two_smul]
  have hZ : dAct Z.val hermOne = (2 : ℝ) • symToHerm Z := HermSpace.ext <| by
    change Z.val * 1 + 1 * Z.valᴴ = (2 : ℝ) • Z.val
    rw [Matrix.mul_one, Matrix.one_mul, Z.herm.eq, two_smul]
  have hsymJ : ∀ A B : SymLie 𝕜 N, dAct A.val ((2 : ℝ) • symToHerm B) =
      dAct B.val ((2 : ℝ) • symToHerm A) := fun A B ↦ HermSpace.ext <| by
    change A.val * ((2 : ℝ) • B.val) + ((2 : ℝ) • B.val) * A.valᴴ =
      B.val * ((2 : ℝ) • A.val) + ((2 : ℝ) • A.val) * B.valᴴ
    rw [A.herm.eq, B.herm.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      add_comm]
  have hskew : ∀ a b : HermSpace 𝕜 N,
      coneTwoForm μ ρ γ hermOne a b = -coneTwoForm μ ρ γ hermOne b a :=
    fun a b ↦ coneTwoForm_skew μ γ hermOne a b
  have hL0 : lieDeriv ρ X.val X.tr (α.toAlt (v ∘ (0 : Fin 3).succAbove)) =
      fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q ((2 : ℝ) • symToHerm Y) ((2 : ℝ) • symToHerm Z))
        hermOne ((2 : ℝ) • symToHerm X) +
      coneTwoForm μ ρ γ hermOne (dAct X.val ((2 : ℝ) • symToHerm Y)) ((2 : ℝ) • symToHerm Z) +
      coneTwoForm μ ρ γ hermOne ((2 : ℝ) • symToHerm Y) (dAct X.val ((2 : ℝ) • symToHerm Z)) := by
    rw [← hX]; exact (hΩ_deriv X.val X.tr _ _).eq_lieDeriv
  have hL1 : lieDeriv ρ Y.val Y.tr (α.toAlt (v ∘ (1 : Fin 3).succAbove)) =
      fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q ((2 : ℝ) • symToHerm X) ((2 : ℝ) • symToHerm Z))
        hermOne ((2 : ℝ) • symToHerm Y) +
      coneTwoForm μ ρ γ hermOne (dAct Y.val ((2 : ℝ) • symToHerm X)) ((2 : ℝ) • symToHerm Z) +
      coneTwoForm μ ρ γ hermOne ((2 : ℝ) • symToHerm X) (dAct Y.val ((2 : ℝ) • symToHerm Z)) := by
    rw [← hY]; exact (hΩ_deriv Y.val Y.tr _ _).eq_lieDeriv
  have hL2 : lieDeriv ρ Z.val Z.tr (α.toAlt (v ∘ (2 : Fin 3).succAbove)) =
      fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q ((2 : ℝ) • symToHerm X) ((2 : ℝ) • symToHerm Y))
        hermOne ((2 : ℝ) • symToHerm Z) +
      coneTwoForm μ ρ γ hermOne (dAct Z.val ((2 : ℝ) • symToHerm X)) ((2 : ℝ) • symToHerm Y) +
      coneTwoForm μ ρ γ hermOne ((2 : ℝ) • symToHerm X) (dAct Z.val ((2 : ℝ) • symToHerm Y)) := by
    rw [← hZ]; exact (hΩ_deriv Z.val Z.tr _ _).eq_lieDeriv
  have hcl := coneTwoForm_closed hN μ hsc hγ_cont hermOne_mem_posDefCone
    ((2 : ℝ) • symToHerm X) ((2 : ℝ) • symToHerm Y) ((2 : ℝ) • symToHerm Z)
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Fin.val_two, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul]
  change lieDeriv ρ X.val X.tr (α.toAlt (v ∘ (0 : Fin 3).succAbove)) +
    -lieDeriv ρ Y.val Y.tr (α.toAlt (v ∘ (1 : Fin 3).succAbove)) +
    lieDeriv ρ Z.val Z.tr (α.toAlt (v ∘ (2 : Fin 3).succAbove)) = 0
  rw [hL0, hL1, hL2, hsymJ Y X, hsymJ Z X, hsymJ Z Y,
    hskew (dAct X.val ((2 : ℝ) • symToHerm Z)) ((2 : ℝ) • symToHerm Y)]
  calc _ = (fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q ((2 : ℝ) • symToHerm Y) ((2 : ℝ) • symToHerm Z))
            hermOne ((2 : ℝ) • symToHerm X) -
          fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q ((2 : ℝ) • symToHerm X) ((2 : ℝ) • symToHerm Z))
            hermOne ((2 : ℝ) • symToHerm Y) +
          fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q ((2 : ℝ) • symToHerm X) ((2 : ℝ) • symToHerm Y))
            hermOne ((2 : ℝ) • symToHerm Z)) := by abel
    _ = 0 := hcl

end CartanPullback

/-! ### 1. Traceless Projection and Equivariant `1`-Form Lift -/

section LiftOneForm

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}

private lemma herm_trace_eq_ofReal (V : HermSpace 𝕜 N) :
    V.val.trace = algebraMap ℝ 𝕜 (RCLike.re V.val.trace) := by
  rw [Matrix.trace, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : star (V.val i i) = V.val i i := by
    have h := congrFun (congrFun V.herm.eq i) i
    simpa [Matrix.conjTranspose_apply] using h
  rw [RCLike.algebraMap_eq_ofReal]
  exact (RCLike.conj_eq_iff_re.mp hdiag).symm

/-- Continuous real-linear traceless Hermitian projection `HermSpace 𝕜 N →L[ℝ] SymLie 𝕜 N`
(`\label{def:br-vet-lift}`). -/
def tracelessPart (hN : 1 ≤ N) : HermSpace 𝕜 N →L[ℝ] SymLie 𝕜 N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦
        { val := V.val - (RCLike.re V.val.trace / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) 𝕜)
          herm := by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
              star_trivial, Matrix.conjTranspose_one, V.herm.eq]
          tr := by
            have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
              herm_trace_eq_ofReal V, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re,
              ← RCLike.algebraMap_eq_ofReal, Algebra.smul_def, ← map_natCast (algebraMap ℝ 𝕜),
              ← map_mul, div_mul_cancel₀ _ hNne, sub_self] }
      map_add' := fun V W ↦ SymLie.ext <| by
        change (V.val + W.val) - (RCLike.re (V.val + W.val).trace / (N : ℝ)) • (1 : Matrix _ _ 𝕜) =
          (V.val - (RCLike.re V.val.trace / (N : ℝ)) • 1) +
            (W.val - (RCLike.re W.val.trace / (N : ℝ)) • 1)
        rw [Matrix.trace_add, map_add, add_div, add_smul]; abel
      map_smul' := fun r V ↦ SymLie.ext <| by
        ext i j
        simp only [RingHom.id_apply, SymLie.val_smul, HermSpace.val_smul, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
          RCLike.re_ofReal_mul (K := 𝕜), mul_div_assoc, RCLike.ofReal_mul]
        ring }

@[simp]
theorem tracelessPart_val (hN : 1 ≤ N) (V : HermSpace 𝕜 N) :
    (tracelessPart hN V).val =
      V.val - (RCLike.re V.val.trace / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) 𝕜) := by
  unfold tracelessPart; rfl

@[simp]
theorem tracelessPart_hermOne (hN : 1 ≤ N) :
    tracelessPart hN (hermOne : HermSpace 𝕜 N) = 0 := SymLie.ext <| by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change (1 : Matrix (Fin N) (Fin N) 𝕜) -
      (RCLike.re (1 : Matrix (Fin N) (Fin N) 𝕜).trace / (N : ℝ)) • 1 = 0
  rw [Matrix.trace_one, Fintype.card_fin, RCLike.natCast_re, div_self hNne, one_smul, sub_self]

@[simp]
theorem tracelessPart_symToHerm (hN : 1 ≤ N) (X : SymLie 𝕜 N) :
    tracelessPart hN (symToHerm X) = X := SymLie.ext <| by
  change X.val - (RCLike.re X.val.trace / (N : ℝ)) • 1 = X.val
  rw [X.tr, map_zero, zero_div, zero_smul, sub_zero]

theorem herm_decomp (hN : 1 ≤ N) (V : HermSpace 𝕜 N) :
    V = symToHerm (tracelessPart hN V) + (RCLike.re V.val.trace / (N : ℝ)) • hermOne :=
  HermSpace.ext <| by
    change V.val = (V.val - (RCLike.re V.val.trace / (N : ℝ)) • 1) +
      (RCLike.re V.val.trace / (N : ℝ)) • 1
    abel

theorem tracelessPart_hermAct_unitary (hN : 1 ≤ N)
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1) (V : HermSpace 𝕜 N) :
    tracelessPart hN (hermAct k V) = conjSym k hk (tracelessPart hN V) := SymLie.ext <| by
  have hk' : k.1 * k.1ᴴ = 1 := mul_eq_one_comm.mp hk
  have htr : (k.1 * V.val * k.1ᴴ).trace = V.val.trace := by
    rw [Matrix.trace_mul_comm (k.1 * V.val) k.1ᴴ, ← Matrix.mul_assoc, hk, Matrix.one_mul]
  rw [tracelessPart_val, hermAct_val]
  change k.1 * V.val * k.1ᴴ - (RCLike.re (k.1 * V.val * k.1ᴴ).trace / (N : ℝ)) • 1 =
    k.1 * (V.val - (RCLike.re V.val.trace / (N : ℝ)) • 1) * k.1ᴴ
  rw [htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hk']

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}

/-- Basepoint `1`-form `etaZero hN η : HermSpace 𝕜 N →L[ℝ] W` at `hermOne`
(`\label{def:br-vet-lift}`). -/
def etaZero (hN : 1 ≤ N) (η : CartanH1 1 ρ) : HermSpace 𝕜 N →L[ℝ] W :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦ (1 / 2 : ℝ) • η.val.toAlt (fun _ ↦ tracelessPart hN V)
      map_add' := fun V₁ V₂ ↦ by
        have h : (fun _ : Fin 1 ↦ tracelessPart hN (V₁ + V₂)) =
            Function.update (fun _ : Fin 1 ↦ tracelessPart hN V₁) 0
              (tracelessPart hN V₁ + tracelessPart hN V₂) := by
          ext i; fin_cases i; simp [map_add]
        rw [h, AlternatingMap.map_update_add, smul_add]
        congr 2 <;> (congr 1; ext i; fin_cases i; simp)
      map_smul' := fun r V ↦ by
        have h : (fun _ : Fin 1 ↦ tracelessPart hN (r • V)) =
            Function.update (fun _ : Fin 1 ↦ tracelessPart hN V) 0
              (r • tracelessPart hN V) := by
          ext i; fin_cases i; simp [map_smul]
        rw [h, AlternatingMap.map_update_smul, RingHom.id_apply, smul_comm]
        congr 2; congr 1; ext i; fin_cases i; simp }

@[simp]
theorem etaZero_apply (hN : 1 ≤ N) (η : CartanH1 1 ρ) (V : HermSpace 𝕜 N) :
    etaZero hN η V = (1 / 2 : ℝ) • η.val.toAlt (fun _ ↦ tracelessPart hN V) := by
  unfold etaZero; rfl

theorem etaZero_hermOne (hN : 1 ≤ N) (η : CartanH1 1 ρ) :
    etaZero hN η hermOne = 0 := by
  rw [etaZero_apply, tracelessPart_hermOne]
  have h0 : (fun _ : Fin 1 ↦ (0 : SymLie 𝕜 N)) =
      Function.update (fun _ : Fin 1 ↦ (0 : SymLie 𝕜 N)) 0 (0 : SymLie 𝕜 N) := by
    ext i; fin_cases i; simp
  rw [h0, AlternatingMap.map_update_zero, smul_zero]

theorem etaZero_two_symToHerm (hN : 1 ≤ N) (η : CartanH1 1 ρ) (X : SymLie 𝕜 N) :
    etaZero hN η ((2 : ℝ) • symToHerm X) = η.val.toAlt (fun _ ↦ X) := by
  rw [map_smul, etaZero_apply, tracelessPart_symToHerm, smul_smul]; norm_num

theorem etaZero_hermAct_unitary (hN : 1 ≤ N) (η : CartanH1 1 ρ)
    {k : Matrix.SpecialLinearGroup (Fin N) 𝕜} (hk : k.1ᴴ * k.1 = 1) (V : HermSpace 𝕜 N) :
    etaZero hN η (hermAct k V) = ρ k (etaZero hN η V) := by
  rw [etaZero_apply, etaZero_apply, map_smul, tracelessPart_hermAct_unitary hN hk V]
  congr 1
  exact η.val.equivariant k hk (fun _ ↦ tracelessPart hN V)

/-- Equivariant, scale-invariant lift `liftOneForm hN η` of `η : CartanH1 1 ρ` to `posDefCone 𝕜 N`
(`\label{def:br-vet-lift}`). -/
def liftOneForm (hN : 1 ≤ N) (η : CartanH1 1 ρ) (P : HermSpace 𝕜 N) : HermSpace 𝕜 N →L[ℝ] W := by
  classical
  exact if hP : P ∈ posDefCone 𝕜 N then
    let c := (posDef_scale_factor hN hP).choose
    let g := (posDef_scale_factor hN hP).choose_spec.2.choose
    (ρ g).comp ((etaZero hN η).comp (c⁻¹ • hermAct g⁻¹))
  else 0

theorem liftOneForm_eq_of_factor (hN : 1 ≤ N) (η : CartanH1 1 ρ) {P : HermSpace 𝕜 N}
    {c : ℝ} (hc : 0 < c) (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    (hP : P = c • hermAct g hermOne) :
    liftOneForm hN η P = (ρ g).comp ((etaZero hN η).comp (c⁻¹ • hermAct g⁻¹)) := by
  have hPmem : P ∈ posDefCone 𝕜 N := by
    rw [hP]; exact posDefCone_smul (hermAct_mem_posDefCone g hermOne_mem_posDefCone) hc
  unfold liftOneForm; simp only [hPmem, ↓reduceDIte]
  set c₁ := (posDef_scale_factor hN hPmem).choose
  have hc₁ : 0 < c₁ := (posDef_scale_factor hN hPmem).choose_spec.1
  set g₁ := (posDef_scale_factor hN hPmem).choose_spec.2.choose
  have hg₁ : c₁ • (g₁.1 * 1 * g₁.1ᴴ) = P.val :=
    (posDef_scale_factor hN hPmem).choose_spec.2.choose_spec
  have hdet_eq : ∀ (a : ℝ) (u : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      RCLike.re (a • (u.1 * 1 * u.1ᴴ)).det = a ^ N := fun a u ↦ by
    have hsm : a • (u.1 * 1 * u.1ᴴ) = algebraMap ℝ 𝕜 a • (u.1 * 1 * u.1ᴴ) := by
      ext i j; simp [Algebra.smul_def]
    rw [hsm, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_conjTranspose, Matrix.det_one, u.2, one_mul, star_one, mul_one, mul_one,
      ← map_pow, RCLike.ofReal_re]
  have hc_pow : c₁ ^ N = c ^ N := by
    rw [← hdet_eq c₁ g₁, ← hdet_eq c g, hg₁, hP, HermSpace.val_smul, hermAct_val]; rfl
  have hc_eq : c₁ = c := (pow_left_inj₀ hc₁.le hc.le (by omega)).mp hc_pow
  have hgram : g₁.1 * g₁.1ᴴ = g.1 * g.1ᴴ := by
    have hP1 : c₁ • (g₁.1 * 1 * g₁.1ᴴ) = c₁ • (g.1 * 1 * g.1ᴴ) := by
      rw [hg₁, hP, hc_eq, HermSpace.val_smul, hermAct_val]; rfl
    have hsm := smul_right_injective _ hc₁.ne' hP1
    simpa [Matrix.mul_one] using hsm
  let k : Matrix.SpecialLinearGroup (Fin N) 𝕜 := g⁻¹ * g₁
  have hk_unit : k.1ᴴ * k.1 = 1 := by
    have hkk : k.1 * k.1ᴴ = 1 := by
      have hgg : g⁻¹.1 * g.1 = 1 := by change (g⁻¹ * g).1 = 1; rw [inv_mul_cancel]; rfl
      change (g⁻¹.1 * g₁.1) * (g⁻¹.1 * g₁.1)ᴴ = 1
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g₁.1, hgram,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgg, Matrix.one_mul, ← Matrix.conjTranspose_mul,
        hgg, Matrix.conjTranspose_one]
    exact mul_eq_one_comm.mp hkk
  ext V
  simp only [ContinuousLinearMap.comp_apply, smul_apply]
  have hgk : g₁ = g * k := by simp [k]
  have hinv : g₁⁻¹ = k⁻¹ * g⁻¹ := by rw [hgk, mul_inv_rev]
  have hk_inv : k⁻¹.1ᴴ * k⁻¹.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (sl_inv_mem_unitary (Matrix.mem_unitaryGroup_iff'.mpr hk_unit))
  change (ρ g₁) ((etaZero hN η) (c₁⁻¹ • (hermAct g₁⁻¹) V)) =
    (ρ g) ((etaZero hN η) (c⁻¹ • (hermAct g⁻¹) V))
  rw [hc_eq, hinv, hgk, hermAct_mul, ← map_smul,
    etaZero_hermAct_unitary hN η hk_inv, ← rep_mul_apply, mul_inv_cancel_right]

theorem liftOneForm_hermOne (hN : 1 ≤ N) (η : CartanH1 1 ρ) :
    liftOneForm hN η hermOne = etaZero hN η := by
  rw [liftOneForm_eq_of_factor hN η zero_lt_one 1 (by simp)]
  ext V; simp

theorem liftOneForm_smul (hN : 1 ≤ N) (η : CartanH1 1 ρ)
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) {c : ℝ} (hc : 0 < c) (V : HermSpace 𝕜 N) :
    liftOneForm hN η (c • P) (c • V) = liftOneForm hN η P V := by
  obtain ⟨c₀, hc₀, g, hg⟩ := posDef_scale_factor hN hP
  have hPeq : P = c₀ • hermAct g hermOne := HermSpace.ext (by
    rw [HermSpace.val_smul, hermAct_val]; exact hg.symm)
  have hcP : c • P = (c * c₀) • hermAct g hermOne := by rw [hPeq, smul_smul]
  rw [liftOneForm_eq_of_factor hN η (mul_pos hc hc₀) g hcP,
    liftOneForm_eq_of_factor hN η hc₀ g hPeq]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul, mul_inv_rev]
  rw [mul_left_comm, mul_inv_cancel₀ hc.ne', mul_one]

theorem liftOneForm_act (hN : 1 ≤ N) (η : CartanH1 1 ρ) (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) (V : HermSpace 𝕜 N) :
    liftOneForm hN η (hermAct g P) (hermAct g V) = ρ g (liftOneForm hN η P V) := by
  obtain ⟨c₀, hc₀, h, hh⟩ := posDef_scale_factor hN hP
  have hPeq : P = c₀ • hermAct h hermOne := HermSpace.ext (by
    rw [HermSpace.val_smul, hermAct_val]; exact hh.symm)
  have hgP : hermAct g P = c₀ • hermAct (g * h) hermOne := by
    rw [hPeq, map_smul, hermAct_mul]
  rw [liftOneForm_eq_of_factor hN η hc₀ (g * h) hgP, liftOneForm_eq_of_factor hN η hc₀ h hPeq]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, rep_mul_apply,
    mul_inv_rev, hermAct_mul, ← hermAct_mul g⁻¹ g V, inv_mul_cancel, hermAct_one]

theorem liftOneForm_radial (hN : 1 ≤ N) (η : CartanH1 1 ρ)
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) :
    liftOneForm hN η P P = 0 := by
  obtain ⟨c₀, hc₀, g, hg⟩ := posDef_scale_factor hN hP
  have hPeq : P = c₀ • hermAct g hermOne := HermSpace.ext (by
    rw [HermSpace.val_smul, hermAct_val]; exact hg.symm)
  rw [hPeq, liftOneForm_smul hN η (hermAct_mem_posDefCone g hermOne_mem_posDefCone) hc₀,
    liftOneForm_act hN η g hermOne_mem_posDefCone, liftOneForm_hermOne, etaZero_hermOne, map_zero]

end LiftOneForm

/-! ### 2. Exponential-Product Coordinates and `C^1` Regularity of `liftOneForm` -/

section LiftRegularity

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}

private def prodExpList (l : List (Fin (Module.finrank ℝ (SymLie 𝕜 N))))
    (x : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ) : Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
  (l.map fun a ↦
    slExp (x a • (symBasis 𝕜 N a).val)
      (by rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero])).prod

private def prodExp (x : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ) :
    Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
  prodExpList (List.finRange (Module.finrank ℝ (SymLie 𝕜 N))) x

private lemma prodExpList_zero (l : List (Fin (Module.finrank ℝ (SymLie 𝕜 N)))) :
    prodExpList (𝕜 := 𝕜) (N := N) l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change slExp ((0 : ℝ) • (symBasis 𝕜 N a).val) _ * prodExpList t 0 = 1
    rw [ih, mul_one]; simp [slExp_zero]

private lemma prodExp_zero : prodExp (𝕜 := 𝕜) (N := N) 0 = 1 := prodExpList_zero _

private lemma prodExpList_append (l₁ l₂ : List (Fin (Module.finrank ℝ (SymLie 𝕜 N))))
    (x : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ) :
    prodExpList (l₁ ++ l₂) x = prodExpList l₁ x * prodExpList l₂ x := by
  unfold prodExpList; rw [List.map_append, List.prod_append]

private lemma contDiff_prodExpList_val (l : List (Fin (Module.finrank ℝ (SymLie 𝕜 N)))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ matToPi (prodExpList (𝕜 := 𝕜) (N := N) l x).1) := by
  induction l with
  | nil => exact contDiff_const (c := matToPi (1 : Matrix (Fin N) (Fin N) 𝕜))
  | cons a t ih =>
    have hmul : (fun x ↦ matToPi (prodExpList (𝕜 := 𝕜) (N := N) (a :: t) x).1) =
        fun x ↦ matToPi
          (matOfPi (matToPi (slExp (x a • (symBasis 𝕜 N a).val)
            (by rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero])).1) *
            matOfPi (matToPi (prodExpList t x).1)) :=
      funext fun x ↦ by
        unfold prodExpList
        simp only [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul,
          matOfPi_matToPi]
    rw [hmul]
    have h1 : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ ↦
          matToPi (slExp (x a • (symBasis 𝕜 N a).val)
            (by rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero])).1) :=
      (contDiff_slExp_smul_val (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin _ ↦ ℝ) a).contDiff
    exact contDiff_matMul.comp (h1.prodMk ih)

private lemma contDiff_prodExp_inv_val :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ matToPi (prodExp (𝕜 := 𝕜) (N := N) x)⁻¹.1) := by
  have hinv : ∀ l : List (Fin (Module.finrank ℝ (SymLie 𝕜 N))),
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ matToPi (prodExpList (𝕜 := 𝕜) (N := N) l x)⁻¹.1) :=
    fun l ↦ by
      induction l with
      | nil =>
        simpa [prodExpList] using contDiff_const (c := matToPi (1 : Matrix (Fin N) (Fin N) 𝕜))
      | cons a t ih =>
        have hrew : (fun x ↦ matToPi (prodExpList (𝕜 := 𝕜) (N := N) (a :: t) x)⁻¹.1) =
            fun x ↦ matToPi (matOfPi (matToPi (prodExpList t x)⁻¹.1) *
              matOfPi (matToPi (slExp ((-x a) • (symBasis 𝕜 N a).val)
                (by rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero])).1)) :=
          funext fun x ↦ by
            have hsl : (slExp (x a • (symBasis 𝕜 N a).val)
                (by rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero]))⁻¹ =
              slExp ((-x a) • (symBasis 𝕜 N a).val)
                (by rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero]) := by
              rw [slExp_neg]
              exact Subtype.ext (by simp [slExp_val, neg_smul])
            unfold prodExpList
            simp only [List.map_cons, List.prod_cons, mul_inv_rev,
              Matrix.SpecialLinearGroup.coe_mul, hsl, matOfPi_matToPi]
        rw [hrew]
        have h1 : ContDiff ℝ (⊤ : ℕ∞)
            (fun x : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ ↦
              matToPi (slExp ((-x a) • (symBasis 𝕜 N a).val)
                (by rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero])).1) :=
          (contDiff_slExp_smul_val (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin _ ↦ ℝ) a).contDiff.neg
        exact contDiff_matMul.comp (ih.prodMk h1)
  exact hinv _

private lemma continuous_prodExpList (l : List (Fin (Module.finrank ℝ (SymLie 𝕜 N)))) :
    Continuous (prodExpList (𝕜 := 𝕜) (N := N) l) := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp (contDiff_prodExpList_val l).continuous x ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have h1 := h y hy
  rw [dist_eq_norm] at h1 ⊢
  let D : MatPi 𝕜 N :=
    matToPi (prodExpList (𝕜 := 𝕜) (N := N) l y).1 - matToPi (prodExpList (𝕜 := 𝕜) (N := N) l x).1
  have hDij : D i j = (prodExpList (𝕜 := 𝕜) (N := N) l y).1 i j -
      (prodExpList (𝕜 := 𝕜) (N := N) l x).1 i j := by
    simp [D, matToPi_apply]
  have hle : ‖(prodExpList (𝕜 := 𝕜) (N := N) l y).1 i j -
      (prodExpList (𝕜 := 𝕜) (N := N) l x).1 i j‖ ≤ ‖D‖ := by
    rw [← hDij]
    exact (norm_le_pi_norm (D i) j).trans (norm_le_pi_norm D i)
  exact hle.trans_lt h1

private lemma slExp_conj_eq (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    (M : Matrix (Fin N) (Fin N) 𝕜) (hM : M.trace = 0) :
    g⁻¹ * slExp M hM * g =
      slExp (g⁻¹.1 * M * g.1) (by
        rw [Matrix.trace_mul_comm (g⁻¹.1 * M) g.1, ← Matrix.mul_assoc,
          show g.1 * g⁻¹.1 = 1 by change (g * g⁻¹).1 = 1; rw [mul_inv_cancel]; rfl,
          Matrix.one_mul, hM]) := by
  have h := slExp_conj g⁻¹ M hM
  simp only [inv_inv] at h
  exact h

private lemma contDiff_one_of_partial_derivs {d : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : (Fin d → ℝ) → V) (part : Fin d → (Fin d → ℝ) → V)
    (hpart_cont : ∀ a : Fin d, Continuous (part a))
    (hpartial : ∀ (x : Fin d → ℝ) (a : Fin d),
      HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single a (1 : ℝ))) (part a x) 0) :
    ContDiff ℝ 1 f := by
  let DF (x : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] V :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ∑ a : Fin d, v a • part a x
        map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hDF_cont : Continuous DF := by
    let pr (a : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a
    have hrew : DF = fun x ↦ ∑ a : Fin d, (pr a).smulRight (part a x) := funext fun x ↦ by
      ext v; simp [DF, pr]
    rw [hrew]
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin d)))
      (motive := fun s ↦ Continuous fun x ↦ ∑ a ∈ s, (pr a).smulRight (part a x))
      (by simp [continuous_const]) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    let sm : V →L[ℝ] ((Fin d → ℝ) →L[ℝ] V) :=
      LinearMap.mkContinuous
        { toFun := fun u ↦ (pr a).smulRight u
          map_add' := fun u₁ u₂ ↦ by ext v; exact smul_add (v a) u₁ u₂
          map_smul' := fun r u ↦ by ext v; exact smul_comm (v a) r u }
        1 (fun u ↦ by
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ ?_
          change ‖v a • u‖ ≤ ‖u‖ * ‖v‖
          rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v a) (norm_nonneg u))
    exact (sm.continuous.comp (hpart_cont a)).add ih
  have hFderiv : ∀ x : Fin d → ℝ, HasFDerivAt f (DF x) x := fun x ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hδ_ex : ∃ δ > 0, ∀ a : Fin d, ∀ y : Fin d → ℝ, ‖y - x‖ < δ →
        ‖part a y - part a x‖ ≤ c / ((d : ℝ) + 1) := by
      have hc' : 0 < c / ((d : ℝ) + 1) := div_pos hc (by positivity)
      have hall : ∀ a : Fin d, ∃ δ > 0, ∀ y : Fin d → ℝ, ‖y - x‖ < δ →
          ‖part a y - part a x‖ < c / ((d : ℝ) + 1) := fun a ↦ by
        obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hpart_cont a).continuousAt _ hc'
        exact ⟨δ, hδ, fun y hy ↦ by simpa [dist_eq_norm] using h (by simpa [dist_eq_norm] using hy)⟩
      choose δ hδ_pos hδ_lt using hall
      by_cases hd0 : d = 0
      · exact ⟨1, zero_lt_one, fun a ↦ absurd a.2 (by omega)⟩
      · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
        let δ₀ := (Finset.univ : Finset (Fin d)).inf' hne δ
        have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun a _ ↦ hδ_pos a
        exact ⟨δ₀, hδ₀, fun a y hy ↦
          (hδ_lt a y (lt_of_lt_of_le hy (Finset.inf'_le δ (Finset.mem_univ a)))).le⟩
    obtain ⟨δ, hδ, hbound⟩ := hδ_ex
    filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℝ) hδ] with h hh
    have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    let step (k : ℕ) : Fin d → ℝ := fun i ↦ if i.1 < k then x i + h i else x i
    have hstep0 : step 0 = x := funext fun i ↦ by simp [step]
    have hstepd : step d = x + h := funext fun i ↦ by simp [step, i.2]
    have hstep_succ : ∀ a : Fin d, step (a.1 + 1) = step a.1 + h a • Pi.single a (1 : ℝ) :=
      fun a ↦ funext fun i ↦ by
        by_cases hia : i = a
        · subst hia; simp [step]
        · have hne : i.1 ≠ a.1 := fun heq ↦ hia (Fin.ext heq)
          have hiff : i.1 < a.1 + 1 ↔ i.1 < a.1 := by omega
          simp [step, hiff, Pi.single_eq_of_ne hia]
    have htele : f (x + h) - f x - DF x h =
        ∑ a : Fin d, (f (step (a.1 + 1)) - f (step a.1) - h a • part a x) := by
      have hsum_tele : ∑ a : Fin d, (f (step (a.1 + 1)) - f (step a.1)) =
          f (step d) - f (step 0) := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (step (k + 1)) - f (step k))]
        exact Finset.sum_range_sub (fun k ↦ f (step k)) d
      rw [Finset.sum_sub_distrib, hsum_tele, hstep0, hstepd]; rfl
    rw [htele]
    have hterm : ∀ a : Fin d,
        ‖f (step (a.1 + 1)) - f (step a.1) - h a • part a x‖ ≤
          (c / ((d : ℝ) + 1)) * ‖h‖ := fun a ↦ by
      have hderiv : ∀ t : ℝ, HasDerivAt
          (fun s : ℝ ↦ f (step a.1 + s • Pi.single a (1 : ℝ)))
          (part a (step a.1 + t • Pi.single a (1 : ℝ))) t := fun t ↦ by
        have h1 := hpartial (step a.1 + t • Pi.single a (1 : ℝ)) a
        let g : ℝ → ℝ := fun s ↦ s - t
        have hgt : g t = 0 := sub_self t
        have hsub : HasDerivAt g 1 t := (hasDerivAt_id t).sub_const t
        have h1' : HasDerivAt
            (fun s : ℝ ↦ f (step a.1 + t • Pi.single a (1 : ℝ) + s • Pi.single a (1 : ℝ)))
            (part a (step a.1 + t • Pi.single a (1 : ℝ))) (g t) := hgt.symm ▸ h1
        have hcomp := h1'.scomp t hsub
        simp only [one_smul] at hcomp
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
        change f (step a.1 + s • Pi.single a (1 : ℝ)) =
          f (step a.1 + t • Pi.single a (1 : ℝ) + g s • Pi.single a (1 : ℝ))
        congr 1; ext i; simp [g, add_assoc]; ring
      have hint : IntervalIntegrable
          (fun y : ℝ ↦ part a (step a.1 + y • Pi.single a (1 : ℝ))) volume 0 (h a) :=
        ((hpart_cont a).comp (continuous_const.add
          (continuous_id.smul continuous_const))).intervalIntegrable 0 (h a)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := h a)
        (fun t _ ↦ hderiv t) hint
      simp only [zero_smul, add_zero, ← hstep_succ a] at hftc
      have hconst : h a • part a x = ∫ _ in (0 : ℝ)..(h a), part a x := by
        rw [intervalIntegral.integral_const, sub_zero]
      have hsub_int := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := h a)
        (f := fun y ↦ part a (step a.1 + y • Pi.single a (1 : ℝ))) (g := fun _ ↦ part a x)
        hint intervalIntegrable_const
      rw [← hftc, hconst, ← hsub_int]
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) (h a),
          ‖part a (step a.1 + t • Pi.single a (1 : ℝ)) - part a x‖ ≤ c / ((d : ℝ) + 1) := by
        intro t ht
        refine hbound a _ ?_
        have hle : ‖step a.1 + t • Pi.single a (1 : ℝ) - x‖ ≤ ‖h‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg h)]
          intro i
          by_cases hia : i = a
          · subst hia
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
              mul_one, step, lt_irrefl, ↓reduceIte, add_sub_cancel_left]
            have habs : |t| ≤ |h i| := by
              rcases le_or_gt 0 (h i) with hpos | hneg
              · rw [Set.uIoc_of_le hpos] at ht
                rw [abs_of_nonneg ht.1.le, abs_of_nonneg hpos]; exact ht.2
              · rw [Set.uIoc_of_ge hneg.le] at ht
                rw [abs_of_nonpos ht.2, abs_of_nonpos hneg.le]; linarith [ht.1]
            exact habs.trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h i)
          · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hia,
              smul_zero, add_zero, step]
            split_ifs
            · rw [add_sub_cancel_left]; exact norm_le_pi_norm h i
            · rw [sub_self, norm_zero]; exact norm_nonneg h
        exact lt_of_le_of_lt hle hh_lt
      calc ‖∫ t in (0 : ℝ)..(h a), (part a (step a.1 + t • Pi.single a (1 : ℝ)) - part a x)‖
          ≤ (c / ((d : ℝ) + 1)) * |h a - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
        _ = (c / ((d : ℝ) + 1)) * ‖h a‖ := by rw [sub_zero, Real.norm_eq_abs]
        _ ≤ (c / ((d : ℝ) + 1)) * ‖h‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm h a) (by positivity)
    calc ‖∑ a : Fin d, (f (step (a.1 + 1)) - f (step a.1) - h a • part a x)‖
        ≤ ∑ a : Fin d, ‖f (step (a.1 + 1)) - f (step a.1) - h a • part a x‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, (c / ((d : ℝ) + 1)) * ‖h‖ := Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (d : ℝ) * ((c / ((d : ℝ) + 1)) * ‖h‖) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ c * ‖h‖ := by
          have hd_le : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          have heq : (d : ℝ) * ((c / ((d : ℝ) + 1)) * ‖h‖) =
              ((d : ℝ) / ((d : ℝ) + 1)) * (c * ‖h‖) := by ring
          rw [heq]; nlinarith [mul_nonneg hc.le (norm_nonneg h)]
  exact contDiff_one_iff_hasFDerivAt.mpr ⟨DF, hDF_cont, hFderiv⟩

private lemma contDiff_rep_prodExp (hsc : ρ.IsJointlyContinuous)
    {w : W} (hw : IsDiffVec ρ w) :
    ContDiff ℝ 1 (fun x : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ ↦ ρ (prodExp x) w) := by
  set d := Module.finrank ℝ (SymLie 𝕜 N)
  let b := symBasis 𝕜 N
  obtain ⟨L, hL⟩ := hw
  let Lc : MatPi 𝕜 N →L[ℝ] W :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ L (matOfPi A)
        map_add' := fun A B ↦ by rw [matOfPi_add, L.map_add]
        map_smul' := fun r A ↦ by rw [matOfPi_smul, L.map_smul]; rfl }
  let pref (a : Fin d) := (List.finRange d).take a.1
  let suff (a : Fin d) := (List.finRange d).drop (a.1 + 1)
  have hsplit_list : ∀ a : Fin d, List.finRange d = pref a ++ [a] ++ suff a := fun a ↦ by
    have hlt : a.1 < (List.finRange d).length := by simp [a.2]
    have hget : (List.finRange d)[a.1]'hlt = a := by simp
    conv_lhs => rw [← List.take_append_drop a.1 (List.finRange d)]
    rw [List.drop_eq_getElem_cons hlt, hget, List.append_assoc]; rfl
  have hnot_pref : ∀ a : Fin d, a ∉ pref a := fun a ha ↦ by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ha
    have hi1 : i < a.1 := by simpa [pref] using hi
    have hget : (pref a)[i]'hi = ⟨i, lt_trans hi1 a.2⟩ := by simp [pref]
    rw [hget] at heq; exact absurd (congrArg Fin.val heq) (ne_of_lt hi1)
  have hnot_suff : ∀ a : Fin d, a ∉ suff a := fun a ha ↦ by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ha
    have hi1 : a.1 + 1 + i < d := by
      have : i < d - (a.1 + 1) := by simpa [suff] using hi
      omega
    have hget : (suff a)[i]'hi = ⟨a.1 + 1 + i, hi1⟩ := by simp [suff]
    rw [hget] at heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega
  have hprod_indep : ∀ (l : List (Fin d)) (x : Fin d → ℝ) (a : Fin d) (t : ℝ), a ∉ l →
      prodExpList l (x + t • Pi.single a (1 : ℝ)) = prodExpList l x := fun l x a t ha ↦ by
    unfold prodExpList; congr 1
    refine List.map_congr_left fun k hk ↦ ?_
    have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
    simp [Pi.single_eq_of_ne hka]
  let part (a : Fin d) (x : Fin d → ℝ) : W :=
    ρ (prodExp x)
      (Lc (matToPi ((prodExpList (suff a) x)⁻¹.1 * (b a).val * (prodExpList (suff a) x).1)))
  have hpart_cont : ∀ a : Fin d, Continuous (part a) := fun a ↦ by
    have h1 : Continuous (fun x ↦ matToPi (prodExpList (suff a) x)⁻¹.1) :=
      continuous_sl_inv_val.comp (continuous_prodExpList (suff a))
    have h2 : Continuous (fun x ↦ matToPi (prodExpList (suff a) x).1) :=
      (contDiff_prodExpList_val (suff a)).continuous
    have hmul1 : Continuous (fun x ↦ matToPi ((prodExpList (suff a) x)⁻¹.1 * (b a).val)) := by
      have hrew : (fun x ↦ matToPi ((prodExpList (suff a) x)⁻¹.1 * (b a).val)) =
          fun x ↦ matToPi (matOfPi (matToPi (prodExpList (suff a) x)⁻¹.1) *
            matOfPi (matToPi (b a).val)) := funext fun x ↦ by simp
      rw [hrew]; exact contDiff_matMul.continuous.comp (h1.prodMk continuous_const)
    have hmul2 : Continuous (fun x ↦
        matToPi ((prodExpList (suff a) x)⁻¹.1 * (b a).val * (prodExpList (suff a) x).1)) := by
      have hrew : (fun x ↦
            matToPi ((prodExpList (suff a) x)⁻¹.1 * (b a).val * (prodExpList (suff a) x).1)) =
          fun x ↦ matToPi (matOfPi (matToPi ((prodExpList (suff a) x)⁻¹.1 * (b a).val)) *
            matOfPi (matToPi (prodExpList (suff a) x).1)) := funext fun x ↦ by simp
      rw [hrew]; exact contDiff_matMul.continuous.comp (hmul1.prodMk h2)
    exact hsc.continuous_comp (continuous_prodExpList _) (Lc.continuous.comp hmul2)
  have hpartial : ∀ (x : Fin d → ℝ) (a : Fin d),
      HasDerivAt (fun t : ℝ ↦ ρ (prodExp (x + t • Pi.single a (1 : ℝ))) w) (part a x) 0 := by
    intro x a
    let S := prodExpList (suff a) x
    have hcurve : (fun t : ℝ ↦ prodExp (x + t • Pi.single a (1 : ℝ))) =
        fun t ↦ prodExp x * slExp (t • (S⁻¹.1 * (b a).val * S.1))
          (by rw [Matrix.trace_smul, Matrix.trace_mul_comm (S⁻¹.1 * (b a).val) S.1,
            ← Matrix.mul_assoc,
            show S.1 * S⁻¹.1 = 1 by change (S * S⁻¹).1 = 1; rw [mul_inv_cancel]; rfl,
            Matrix.one_mul, (b a).tr, smul_zero]) := funext fun t ↦ by
      unfold prodExp
      rw [hsplit_list a, prodExpList_append, prodExpList_append, prodExpList_append,
        prodExpList_append, hprod_indep (pref a) x a t (hnot_pref a),
        hprod_indep (suff a) x a t (hnot_suff a)]
      have hmid : prodExpList [a] (x + t • Pi.single a (1 : ℝ)) =
          prodExpList [a] x * slExp (t • (b a).val)
            (by rw [Matrix.trace_smul, (b a).tr, smul_zero]) := by
        unfold prodExpList
        simp only [List.map_singleton, List.prod_singleton, Pi.add_apply, Pi.smul_apply,
          Pi.single_eq_same, smul_eq_mul, mul_one]
        exact slExp_add (b a).val (b a).tr (x a) t
      rw [hmid]
      have hconj := slExp_conj_eq S (t • (b a).val)
        (by rw [Matrix.trace_smul, (b a).tr, smul_zero])
      have hconj' : S⁻¹ * slExp (t • (b a).val) (by rw [Matrix.trace_smul, (b a).tr, smul_zero]) *
          S = slExp (t • (S⁻¹.1 * (b a).val * S.1))
            (by rw [Matrix.trace_smul, Matrix.trace_mul_comm (S⁻¹.1 * (b a).val) S.1,
              ← Matrix.mul_assoc,
              show S.1 * S⁻¹.1 = 1 by change (S * S⁻¹).1 = 1; rw [mul_inv_cancel]; rfl,
              Matrix.one_mul, (b a).tr, smul_zero]) := by
        rw [hconj]; exact Subtype.ext (by simp [slExp_val])
      rw [← hconj']
      dsimp only [S]; group
    have hfn : (fun t : ℝ ↦ ρ (prodExp (x + t • Pi.single a (1 : ℝ))) w) =
        fun t ↦ ρ (prodExp x) (ρ (slExp (t • (S⁻¹.1 * (b a).val * S.1))
          (by rw [Matrix.trace_smul, Matrix.trace_mul_comm (S⁻¹.1 * (b a).val) S.1,
            ← Matrix.mul_assoc,
            show S.1 * S⁻¹.1 = 1 by change (S * S⁻¹).1 = 1; rw [mul_inv_cancel]; rfl,
            Matrix.one_mul, (b a).tr, smul_zero])) w) := funext fun t ↦ by
      rw [congrFun hcurve t, rep_mul_apply]
    rw [hfn]
    have htrS : (S⁻¹.1 * (b a).val * S.1).trace = 0 := by
      rw [Matrix.trace_mul_comm (S⁻¹.1 * (b a).val) S.1, ← Matrix.mul_assoc,
        show S.1 * S⁻¹.1 = 1 by change (S * S⁻¹).1 = 1; rw [mul_inv_cancel]; rfl,
        Matrix.one_mul, (b a).tr]
    have hLc : Lc (matToPi (S⁻¹.1 * (b a).val * S.1)) = L (S⁻¹.1 * (b a).val * S.1) := by simp [Lc]
    exact (ρ (prodExp x)).hasFDerivAt.comp_hasDerivAt 0
      (HasDerivAt.congr_deriv (hL _ htrS) hLc.symm)
  exact contDiff_one_of_partial_derivs _ part hpart_cont hpartial

private lemma prodExpList_hasFDerivAt_zero
    (l : List (Fin (Module.finrank ℝ (SymLie 𝕜 N)))) :
    HasFDerivAt (fun x ↦ matToPi (prodExpList (𝕜 := 𝕜) (N := N) l x).1)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ ↦
             matToPi (l.map fun a ↦ v a • (symBasis 𝕜 N a).val).sum
           map_add' := fun u v ↦ by
             induction l with
             | nil => ext i j; simp
             | cons a t ih =>
               ext i j
               have h := congrFun (congrFun ih i) j
               simp only [List.map_cons, List.sum_cons, Pi.add_apply, add_smul,
                 matToPi_apply, Matrix.add_apply] at h ⊢
               rw [h]; ring
           map_smul' := fun (r : ℝ) v ↦ by
             induction l with
             | nil => ext i j; simp [matToPi_apply]
             | cons a t ih =>
               ext i j
               have h := congrFun (congrFun ih i) j
               simp only [List.map_cons, List.sum_cons, Pi.smul_apply, smul_eq_mul, mul_smul,
                 RingHom.id_apply, matToPi_apply, Matrix.add_apply] at h ⊢
               rw [h]; simp [RCLike.real_smul_eq_coe_mul] } :
          (Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ) →ₗ[ℝ] MatPi 𝕜 N)) 0 := by
  induction l with
  | nil =>
    have hzero : (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ ↦
             matToPi (([] : List _).map fun a ↦ v a • (symBasis 𝕜 N a).val).sum
           map_add' := fun _ _ ↦ by ext i j; simp
           map_smul' := fun (_ : ℝ) _ ↦ by ext i j; simp } :
          (Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ) →ₗ[ℝ] MatPi 𝕜 N)) = 0 := by
      ext v i j; simp
    rw [hzero]
    simpa [prodExpList] using hasFDerivAt_const (𝕜 := ℝ) (matToPi (1 : Matrix (Fin N) (Fin N) 𝕜))
      (0 : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ)
  | cons a t ih =>
    let pra : (Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin _ ↦ ℝ) a
    have hexp : HasFDerivAt
        (fun x : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ ↦
          matToPi (slExp (x a • (symBasis 𝕜 N a).val)
            (by rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero])).1)
        (pra.smulRight (matToPi (symBasis 𝕜 N a).val)) 0 := by
      have h1 := (hasDerivAt_slExp_smul_val (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr).hasFDerivAt
      have hcomp := (show HasFDerivAt _ _ (pra 0) from h1).comp
        (0 : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ) pra.hasFDerivAt
      refine hcomp.congr_fderiv ?_
      ext v; simp [pra]
    have hmul := ((matMulB (𝕜 := 𝕜) (N := N)).hasFDerivAt.comp 0 hexp).clm_apply ih
    have hfn : (fun x ↦ matToPi (prodExpList (𝕜 := 𝕜) (N := N) (a :: t) x).1) =
        fun x ↦ (matMulB (𝕜 := 𝕜) (N := N)) (matToPi (slExp (x a • (symBasis 𝕜 N a).val)
          (by rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero])).1)
          (matToPi (prodExpList t x).1) :=
      funext fun x ↦ by
        unfold prodExpList
        simp only [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, matMulB_apply,
          matOfPi_matToPi]
    rw [hfn]
    refine hmul.congr_fderiv ?_
    ext v i j
    have h1 : (slExp ((0 : ℝ) • (symBasis 𝕜 N a).val)
        (by rw [Matrix.trace_smul, (symBasis 𝕜 N a).tr, smul_zero])).1 = 1 := by
      simp [slExp_zero]
    simp only [add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply, pra,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, prodExpList_zero, Matrix.SpecialLinearGroup.coe_one, Pi.zero_apply, h1,
      matMulB_apply, List.map_cons, List.sum_cons, Pi.add_apply, matOfPi_matToPi, matToPi_apply,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply]
    rw [matOfPi_smul, matOfPi_matToPi]; exact add_comm _ _

/-- `liftOneForm hN η` is `C^1` on `posDefCone 𝕜 N` (`\label{thm:br-vet-c1}`). -/
theorem contDiffOn_liftOneForm (hN : 1 ≤ N) (hsc : ρ.IsJointlyContinuous)
    (η : CartanH1 1 ρ) :
    ContDiffOn ℝ 1 (liftOneForm hN η) (posDefCone 𝕜 N) := by
  set d := Module.finrank ℝ (SymLie 𝕜 N)
  let b := symBasis 𝕜 N
  let hproj : MatPi 𝕜 N →L[ℝ] HermSpace 𝕜 N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ ⟨(1 / 2 : ℝ) • (matOfPi A + (matOfPi A)ᴴ), by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
            Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]⟩
        map_add' := fun _ _ ↦ HermSpace.ext (by
          simp [matOfPi_add, Matrix.conjTranspose_add, smul_add]; abel)
        map_smul' := fun r A ↦ HermSpace.ext (by
          ext i j; simp [matOfPi_smul, RCLike.real_smul_eq_coe_mul]; ring) }
  have hproj_herm : ∀ V : HermSpace 𝕜 N, hproj (matToPi V.val) = V := fun V ↦ HermSpace.ext <| by
    change (1 / 2 : ℝ) • (matOfPi (matToPi V.val) + (matOfPi (matToPi V.val))ᴴ) = V.val
    rw [matOfPi_matToPi, V.herm.eq, ← two_smul ℝ, smul_smul]; norm_num
  let hconjL : MatPi 𝕜 N →L[ℝ] MatPi 𝕜 N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ matToPi (matOfPi A)ᴴ
        map_add' := fun A B ↦ by rw [matOfPi_add, Matrix.conjTranspose_add, matToPi_add]
        map_smul' := fun r A ↦ by ext i j; simp [RCLike.real_smul_eq_coe_mul] }
  let Φ : (Fin d → ℝ) × ℝ → HermSpace 𝕜 N :=
    fun p ↦ Real.exp p.2 • hermAct (prodExp p.1) hermOne
  have hΦ_zero : Φ (0, 0) = hermOne := by
    simp [Φ, prodExp_zero, Real.exp_zero, hermAct_one]
  have hΦ_eq : Φ = fun p ↦
      Real.exp p.2 • hproj (matToPi (matOfPi (matToPi (prodExp p.1).1) *
        matOfPi (hconjL (matToPi (prodExp p.1).1)))) :=
    funext fun p ↦ by
      dsimp only [Φ]; congr 1
      have h1 : (hermAct (prodExp p.1) hermOne).val = (prodExp p.1).1 * (prodExp p.1).1ᴴ := by
        simp [hermAct_val, hermOne_val]
      simp only [hconjL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        matOfPi_matToPi]
      rw [← h1, hproj_herm]
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    rw [hΦ_eq]
    have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin d → ℝ) × ℝ ↦ Real.exp p.2) :=
      Real.contDiff_exp.comp contDiff_snd
    have hg : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (Fin d → ℝ) × ℝ ↦ matToPi (prodExp (𝕜 := 𝕜) (N := N) p.1).1) :=
      (contDiff_prodExpList_val _).comp contDiff_fst
    exact hexp.smul (hproj.contDiff.comp
      (contDiff_matMul.comp (hg.prodMk (hconjL.contDiff.comp hg))))
  let L_lin : ((Fin d → ℝ) × ℝ) ≃ₗ[ℝ] HermSpace 𝕜 N :=
    { toFun := fun p ↦ p.2 • hermOne + ∑ a : Fin d, (2 * p.1 a) • symToHerm (b a)
      invFun := fun V ↦
        (fun a ↦ (1 / 2 : ℝ) * inner ℝ (b a) (tracelessPart hN V),
          RCLike.re V.val.trace / (N : ℝ))
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_smul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, smul_smul, Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1; ring
      left_inv := fun p ↦ by
        refine Prod.ext (funext fun a ↦ ?_) ?_
        · simp only [map_add, map_smul, tracelessPart_hermOne, smul_zero, zero_add, map_sum,
            tracelessPart_symToHerm, inner_sum, real_inner_smul_right]
          have horth : ∀ i : Fin d, inner ℝ (b a) (b i) = if a = i then 1 else 0 := fun i ↦ by
            by_cases h : a = i
            · subst h; simp [b.orthonormal.1 a]
            · simp [h, b.orthonormal.2 h]
          simp [horth]
        · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [HermSpace.val_add, HermSpace.val_smul, HermSpace.val_sum, Matrix.trace_add,
            Matrix.trace_sum, Matrix.trace_smul, hermOne_val, Matrix.trace_one, Fintype.card_fin,
            symToHerm, (b _).tr, smul_zero, Finset.sum_const_zero, add_zero,
            RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul (K := 𝕜), RCLike.natCast_re,
            mul_div_cancel_right₀ _ hNne]
      right_inv := fun V ↦ by
        have hsum : ∑ a : Fin d, (2 * ((1 / 2 : ℝ) * inner ℝ (b a) (tracelessPart hN V))) •
            symToHerm (b a) = symToHerm (tracelessPart hN V) := by
          have h1 : ∀ a : Fin d, 2 * ((1 / 2 : ℝ) * inner ℝ (b a) (tracelessPart hN V)) =
              inner ℝ (b a) (tracelessPart hN V) := fun _ ↦ by ring
          simp_rw [h1]
          let valLM : SymLie 𝕜 N →ₗ[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
            { toFun := SymLie.val
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun r X ↦ by
                ext i j; simp [SymLie.val_smul, RCLike.real_smul_eq_coe_mul] }
          apply HermSpace.ext
          rw [HermSpace.val_sum]
          have hrep := congrArg valLM (b.sum_repr' (tracelessPart hN V))
          rw [map_sum] at hrep
          simpa [valLM, symToHerm] using hrep
        change (RCLike.re V.val.trace / (N : ℝ)) • hermOne +
          ∑ a : Fin d, (2 * ((1 / 2 : ℝ) * inner ℝ (b a) (tracelessPart hN V))) •
            symToHerm (b a) = V
        rw [hsum, add_comm, ← herm_decomp hN V] }
  let L : ((Fin d → ℝ) × ℝ) ≃L[ℝ] HermSpace 𝕜 N :=
    { L_lin with
      continuous_toFun := L_lin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := L_lin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hΦ_deriv : HasFDerivAt Φ (L : ((Fin d → ℝ) × ℝ) →L[ℝ] HermSpace 𝕜 N) (0, 0) := by
    rw [hΦ_eq]
    have hg0 := prodExpList_hasFDerivAt_zero (𝕜 := 𝕜) (N := N) (List.finRange d)
    have hmul0 := ((matMulB (𝕜 := 𝕜) (N := N)).hasFDerivAt.comp 0 hg0).clm_apply
      (hconjL.hasFDerivAt.comp 0 hg0)
    have hproj0 := hproj.hasFDerivAt.comp (0 : Fin d → ℝ) hmul0
    have hfst := hproj0.comp ((0, 0) : (Fin d → ℝ) × ℝ)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, 0) : (Fin d → ℝ) × ℝ)))
    have hexp0 : HasFDerivAt (fun p : (Fin d → ℝ) × ℝ ↦ Real.exp p.2)
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ) (0, 0) := by
      have h1 := (Real.hasDerivAt_exp (0 : ℝ)).hasFDerivAt.comp
        ((0, 0) : (Fin d → ℝ) × ℝ)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0, 0) : (Fin d → ℝ) × ℝ)))
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp [Real.exp_zero])
    have hsm := hexp0.smul hfst
    refine hsm.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    have hsum_eq : ((List.finRange d).map fun a ↦ p.1 a • (symBasis 𝕜 N a).val).sum =
        ∑ a : Fin d, p.1 a • (b a).val :=
      (Fin.sum_univ_def fun a : Fin d ↦ p.1 a • (b a).val).symm
    have hsumH : (∑ a : Fin d, p.1 a • (b a).val)ᴴ = ∑ a : Fin d, p.1 a • (b a).val := by
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.conjTranspose_smul, star_trivial, (b a).herm.eq]
    have h1 : (prodExpList (𝕜 := 𝕜) (N := N) (List.finRange d) 0).1 = 1 := by
      rw [prodExpList_zero]; rfl
    let SH : HermSpace 𝕜 N := ⟨∑ a : Fin d, p.1 a • (b a).val, hsumH⟩
    have hproj1 : hproj (matToPi (1 : Matrix (Fin N) (Fin N) 𝕜)) = hermOne := hproj_herm hermOne
    have hprojS : hproj (matToPi (∑ a : Fin d, p.1 a • (b a).val)) = SH := hproj_herm SH
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      Function.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', Real.exp_zero, one_smul, h1, hconjL, matMulB_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, matOfPi_matToPi,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, map_add, hproj1,
      L, L_lin, ContinuousLinearEquiv.coe_coe]
    apply HermSpace.ext
    rw [add_comm]
    simp only [HermSpace.val_add, HermSpace.val_smul]
    congr 1
    change (hproj (matToPi (((List.finRange d).map fun a ↦ p.1 a • (b a).val).sumᴴ))).val +
        (hproj (matToPi (((List.finRange d).map fun a ↦ p.1 a • (b a).val).sum))).val =
      (∑ a : Fin d, (2 * p.1 a) • symToHerm (b a)).val
    rw [hsum_eq, hsumH, hprojS, HermSpace.val_sum, ← two_smul ℝ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [HermSpace.val_smul, smul_smul]; rfl
  let ψ := (hΦ_cd.contDiffAt (x := (0, 0))).localInverse hΦ_deriv (by simp)
  have hψ_cd : ContDiffAt ℝ 1 ψ hermOne := by
    rw [← hΦ_zero]
    exact ((hΦ_cd.contDiffAt (x := (0, 0))).to_localInverse hΦ_deriv (by simp)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hψ_inv : ∀ᶠ P in 𝓝 hermOne, Φ (ψ P) = P := by
    rw [← hΦ_zero]
    exact ((hΦ_cd.contDiffAt (x := (0, 0))).hasStrictFDerivAt hΦ_deriv
      (by simp)).eventually_right_inverse
  have hcomp_cd : ContDiff ℝ 1 (fun p : (Fin d → ℝ) × ℝ ↦ liftOneForm hN η (Φ p)) := by
    let e := Module.finBasis ℝ (HermSpace 𝕜 N)
    let coord (j : Fin (Module.finrank ℝ (HermSpace 𝕜 N))) : HermSpace 𝕜 N →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (e.coord j)
    have hform : (fun p : (Fin d → ℝ) × ℝ ↦ liftOneForm hN η (Φ p)) =
        fun p ↦ Real.exp (-p.2) • ∑ j,
          ((coord j).comp (hermAct (prodExp p.1)⁻¹)).smulRight
            (ρ (prodExp p.1) (etaZero hN η (e j))) := funext fun p ↦ by
      rw [liftOneForm_eq_of_factor hN η (Real.exp_pos p.2) (prodExp p.1) rfl]
      ext V
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        sum_apply, ContinuousLinearMap.smulRight_apply, Real.exp_neg]
      rw [map_smul, map_smul]; congr 1
      conv_lhs => rw [← e.sum_repr (hermAct (prodExp p.1)⁻¹ V)]
      simp only [map_sum, map_smul]; rfl
    rw [hform]
    have hexp_neg : ContDiff ℝ 1 (fun p : (Fin d → ℝ) × ℝ ↦ Real.exp (-p.2)) :=
      (Real.contDiff_exp.comp contDiff_snd.neg).of_le (WithTop.coe_le_coe.mpr le_top)
    have hsum_cd : ContDiff ℝ 1 (fun p : (Fin d → ℝ) × ℝ ↦ ∑ j,
        ((coord j).comp (hermAct (prodExp p.1)⁻¹)).smulRight
          (ρ (prodExp p.1) (etaZero hN η (e j)))) := by
      refine Finset.induction_on
        (s := (Finset.univ : Finset (Fin (Module.finrank ℝ (HermSpace 𝕜 N)))))
        (motive := fun s ↦ ContDiff ℝ 1 (fun p : (Fin d → ℝ) × ℝ ↦ ∑ j ∈ s,
          ((coord j).comp (hermAct (prodExp p.1)⁻¹)).smulRight
            (ρ (prodExp p.1) (etaZero hN η (e j)))))
        (by simp [contDiff_const]) fun j s hj ih ↦ ?_
      simp_rw [Finset.sum_insert hj]
      have hvec : ContDiff ℝ 1 (fun p : (Fin d → ℝ) × ℝ ↦
          ρ (prodExp p.1) (etaZero hN η (e j))) := by
        have hdiff_j : IsDiffVec ρ (etaZero hN η (e j)) :=
          isDiffVec_smul (1 / 2 : ℝ) (η.isDiff (fun _ ↦ tracelessPart hN (e j)))
        exact (contDiff_rep_prodExp hsc hdiff_j).comp contDiff_fst
      have hlin : ContDiff ℝ 1 (fun p : (Fin d → ℝ) × ℝ ↦
          (coord j).comp (hermAct (prodExp p.1)⁻¹)) := by
        let invAct (A : MatPi 𝕜 N) : HermSpace 𝕜 N →L[ℝ] ℝ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun V ↦ coord j (hproj (matToPi (matOfPi A * V.val * (matOfPi A)ᴴ)))
              map_add' := fun V₁ V₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul, map_add]
              map_smul' := fun r V ↦ by simp [map_smul] }
        have hrew : (fun p : (Fin d → ℝ) × ℝ ↦ (coord j).comp (hermAct (prodExp p.1)⁻¹)) =
            fun p ↦ invAct (matToPi (prodExp p.1)⁻¹.1) := funext fun p ↦ by
          ext V
          simp only [invAct, ContinuousLinearMap.comp_apply,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, matOfPi_matToPi]
          have h1 : (hermAct (prodExp p.1)⁻¹ V).val =
              (prodExp p.1)⁻¹.1 * V.val * (prodExp p.1)⁻¹.1ᴴ := hermAct_val _ _
          rw [← h1, hproj_herm]
        rw [hrew]
        have hcd_inv : ContDiff ℝ (⊤ : ℕ∞) invAct := by
          have hsum_inv : invAct = fun A ↦ ∑ k,
              (coord k).smulRight
                (coord j (hproj (matToPi (matOfPi A * (e k).val * (matOfPi A)ᴴ)))) :=
            funext fun A ↦ by
              ext V
              simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
              conv_lhs => rw [← e.sum_repr V]
              simp only [map_sum, map_smul]; rfl
          rw [hsum_inv]
          refine Finset.induction_on
            (s := (Finset.univ : Finset (Fin (Module.finrank ℝ (HermSpace 𝕜 N)))))
            (motive := fun s ↦ ContDiff ℝ (⊤ : ℕ∞) (fun A : MatPi 𝕜 N ↦
              ∑ k ∈ s, (coord k).smulRight
                (coord j (hproj (matToPi (matOfPi A * (e k).val * (matOfPi A)ᴴ))))))
            (by simp [contDiff_const]) fun k s hk ih' ↦ ?_
          simp_rw [Finset.sum_insert hk]
          let smR : ℝ →L[ℝ] (HermSpace 𝕜 N →L[ℝ] ℝ) :=
            LinearMap.toContinuousLinearMap
              { toFun := fun r ↦ (coord k).smulRight r
                map_add' := fun r₁ r₂ ↦ by ext V; exact smul_add (coord k V) r₁ r₂
                map_smul' := fun r r₀ ↦ by ext V; exact smul_comm (coord k V) r r₀ }
          have hentry : ContDiff ℝ (⊤ : ℕ∞)
              (fun A : MatPi 𝕜 N ↦
                coord j (hproj (matToPi (matOfPi A * (e k).val * (matOfPi A)ᴴ)))) := by
            have hre : (fun A : MatPi 𝕜 N ↦
                  coord j (hproj (matToPi (matOfPi A * (e k).val * (matOfPi A)ᴴ)))) =
                fun A ↦ coord j (hproj (matToPi
                  (matOfPi (matToPi (matOfPi A * matOfPi (matToPi (e k).val))) *
                    matOfPi (hconjL A)))) := funext fun A ↦ by
              simp [hconjL]
            rw [hre]
            exact (coord j).contDiff.comp (hproj.contDiff.comp
              (contDiff_matMul.comp
                ((contDiff_matMul.comp (contDiff_id.prodMk contDiff_const)).prodMk
                  hconjL.contDiff)))
          exact (smR.contDiff.comp hentry).add ih'
        exact (hcd_inv.comp (contDiff_prodExp_inv_val.comp contDiff_fst)).of_le
          (WithTop.coe_le_coe.mpr le_top)
      let Bsm : (HermSpace 𝕜 N →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] (HermSpace 𝕜 N →L[ℝ] W) :=
        LinearMap.mkContinuous₂
          { toFun := fun f ↦
              { toFun := fun w ↦ f.smulRight w
                map_add' := fun w₁ w₂ ↦ by ext V; exact smul_add (f V) w₁ w₂
                map_smul' := fun r w ↦ by ext V; exact smul_comm (f V) r w }
            map_add' := fun f₁ f₂ ↦ LinearMap.ext fun w ↦ by ext V; exact add_smul (f₁ V) (f₂ V) w
            map_smul' := fun r f ↦ LinearMap.ext fun w ↦ by ext V; exact mul_smul r (f V) w }
          1 (fun f w ↦ by
            rw [one_mul]
            refine ContinuousLinearMap.opNorm_le_bound _
              (mul_nonneg (norm_nonneg f) (norm_nonneg w)) fun V ↦ ?_
            change ‖f V • w‖ ≤ ‖f‖ * ‖w‖ * ‖V‖
            rw [norm_smul, mul_right_comm]
            exact mul_le_mul_of_nonneg_right (f.le_opNorm V) (norm_nonneg w))
      exact (Bsm.isBoundedBilinearMap.contDiff (n := 1) |>.comp (hlin.prodMk hvec)).add ih
    exact hexp_neg.smul hsum_cd
  have hAt_one : ContDiffAt ℝ 1 (liftOneForm hN η) hermOne := by
    have hcomp_at : ContDiffAt ℝ 1 (fun P ↦ liftOneForm hN η (Φ (ψ P))) hermOne :=
      (hcomp_cd.contDiffAt).comp hermOne hψ_cd
    refine hcomp_at.congr_of_eventuallyEq ?_
    filter_upwards [hψ_inv] with P hP; rw [hP]
  intro P hP
  obtain ⟨c, hc, g, hg⟩ := posDef_scale_factor hN hP
  have hPeq : P = c • hermAct g hermOne := HermSpace.ext (by
    rw [HermSpace.val_smul, hermAct_val]; exact hg.symm)
  let T : HermSpace 𝕜 N →L[ℝ] HermSpace 𝕜 N := c⁻¹ • hermAct g⁻¹
  have hTP : T P = hermOne := by
    change (c⁻¹ • hermAct g⁻¹) P = hermOne
    rw [hPeq, smul_apply, map_smul, ← hermAct_mul, inv_mul_cancel, hermAct_one, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  let post : (HermSpace 𝕜 N →L[ℝ] W) →L[ℝ] (HermSpace 𝕜 N →L[ℝ] W) :=
    (ContinuousLinearMap.compL ℝ (HermSpace 𝕜 N) W W (ρ g)).comp
      ((ContinuousLinearMap.compL ℝ (HermSpace 𝕜 N) (HermSpace 𝕜 N) W).flip T)
  have hev : liftOneForm hN η =ᶠ[𝓝 P] fun Q ↦ post (liftOneForm hN η (T Q)) := by
    filter_upwards [isOpen_posDefCone.mem_nhds hP] with Q hQ
    ext V
    have hQeq : Q = c • hermAct g (T Q) := by
      change Q = c • hermAct g ((c⁻¹ • hermAct g⁻¹) Q)
      rw [smul_apply, map_smul, ← hermAct_mul, mul_inv_cancel, hermAct_one, smul_smul,
        mul_inv_cancel₀ hc.ne', one_smul]
    have hVeq : V = c • hermAct g (T V) := by
      change V = c • hermAct g ((c⁻¹ • hermAct g⁻¹) V)
      rw [smul_apply, map_smul, ← hermAct_mul, mul_inv_cancel, hermAct_one, smul_smul,
        mul_inv_cancel₀ hc.ne', one_smul]
    conv_lhs => rw [hQeq, hVeq]
    have hTQ : T Q ∈ posDefCone 𝕜 N :=
      posDefCone_smul (hermAct_mem_posDefCone g⁻¹ hQ) (inv_pos.mpr hc)
    rw [liftOneForm_smul hN η (hermAct_mem_posDefCone g hTQ) hc, liftOneForm_act hN η g hTQ]
    rfl
  have hAt_TP : ContDiffAt ℝ 1 (liftOneForm hN η) (T P) := by rwa [hTP]
  have hcd_P : ContDiffAt ℝ 1 (fun Q ↦ post (liftOneForm hN η (T Q))) P :=
    (post.contDiff (n := 1)).contDiffAt.comp P
      (hAt_TP.comp P (T.contDiff (n := 1)).contDiffAt)
  exact (hcd_P.congr_of_eventuallyEq hev).contDiffWithinAt

end LiftRegularity

end PaperLib.Algebra.KTheory.BorelRegulator.ConeFormLift

end
