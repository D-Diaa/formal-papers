/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.ConeFormLift
public import PaperLib.Algebra.KTheory.GarlandSiegel.KazhdanFactorGap
public import PaperLib.Algebra.KTheory.GarlandSiegel.MautnerBlockRoot

import PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
import PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
import PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convex-Cone Van Est Trivialization and Unconditional `HasFactorVanish`

Completes the convex-cone Van Est trivialization under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`), building on `ConeFormLift`, `SiegelL2Forms`,
`CartanH1Inversion`, `CartanCurvatureBound`, `KazhdanFactorGap`, and `MautnerBlockRoot`:

1. **Exterior Derivative and Straight-Line Poincaré Lemma**: proves `d (liftOneForm hN η) =
   coneTwoForm` whenever `cartanDeriv ρ η = cartanTwoForm`, integrates `coneOneForm - liftOneForm`
   along segments in convex `posDefCone 𝕜 N`, and trivializes every continuous unitary Hilbert
   `2`-cocycle `γ` (`vanEst_second_vanish`).
2. **Orthogonal Split and Unconditional `HasFactorVanish`**: splits `W = ρ.invariants ⊕
   ρ.invariantsᗮ`, kills the invariant projection by `CartanCurvatureBound.inv_alt_zero`, inverts
   the orthogonal projection by `CartanH1Inversion.exists_cartanDeriv_eq_of_closed_{real,complex}`,
   and proves unconditional `factorVanish_sl_real` (`7 ≤ N`) and `factorVanish_sl_complex`
   (`5 ≤ N`), together with ground witnesses (`N = 7` real, `N = 5` complex, `N = 12`).
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex
open PaperLib.Algebra.KTheory.BorelRegulator.CartanH1Inversion
open PaperLib.Algebra.KTheory.BorelRegulator.ConeFormLift
open PaperLib.Algebra.KTheory.BorelRegulator.ConeKernel
open PaperLib.Algebra.KTheory.BorelRegulator.MatsushimaCasimirGap
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.SiegelL2Forms
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.KazhdanFactorGap
open PaperLib.Algebra.KTheory.GarlandSiegel.MautnerBlockRoot
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped BigOperators ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Matrix
  NNReal
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex.CartanCochain
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CartanH1Inversion.CartanH1
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie

namespace PaperLib.Algebra.KTheory.BorelRegulator.VanEstTrivialization

/-! ### 3. Exterior Derivative, Straight-Line Poincaré Lemma, and Van Est Trivialization -/

private lemma hasFDerivAt_eval_self {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {θ : E → (E →L[ℝ] F)}
    {L : E →L[ℝ] (E →L[ℝ] F)} {x : E} (hθ : HasFDerivAt θ L x) :
    HasFDerivAt (fun Q : E ↦ θ Q Q) (L.flip x + θ x) x :=
  (hθ.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [add_comm])

section VanEst

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}

/-- If `cartanDeriv ρ η = cartanTwoForm`, then `d (liftOneForm hN η) = coneTwoForm` on
`posDefCone 𝕜 N` (`\label{thm:br-vet-extderiv}`). -/
theorem extDeriv_liftOneForm_eq_coneTwoForm (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (η : CartanH1 1 ρ)
    (hprim : cartanDeriv ρ η.val η.isDiff = cartanTwoForm hN μ hsc hγ_cont hγ_coc)
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) (u v : HermSpace 𝕜 N) :
    fderiv ℝ (liftOneForm hN η) P u v - fderiv ℝ (liftOneForm hN η) P v u =
      coneTwoForm μ ρ γ P u v := by
  have hcd := contDiffOn_liftOneForm hN hsc η
  have hdiff : ∀ Q ∈ posDefCone 𝕜 N,
      HasFDerivAt (liftOneForm hN η) (fderiv ℝ (liftOneForm hN η) Q) Q := fun Q hQ ↦
    ((hcd.differentiableOn (by simp) Q hQ).differentiableAt
      (isOpen_posDefCone.mem_nhds hQ)).hasFDerivAt
  have hatOne_sym : ∀ X Y : SymLie 𝕜 N,
      fderiv ℝ (liftOneForm hN η) hermOne ((2 : ℝ) • symToHerm X) ((2 : ℝ) • symToHerm Y) -
        fderiv ℝ (liftOneForm hN η) hermOne ((2 : ℝ) • symToHerm Y) ((2 : ℝ) • symToHerm X) =
      coneTwoForm μ ρ γ hermOne ((2 : ℝ) • symToHerm X) ((2 : ℝ) • symToHerm Y) := by
    intro X Y
    let dAct (M : Matrix (Fin N) (Fin N) 𝕜) (V : HermSpace 𝕜 N) : HermSpace 𝕜 N :=
      ⟨M * V.val + V.val * Mᴴ, by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          V.herm.eq, add_comm]⟩
    have hstep : ∀ A B : SymLie 𝕜 N,
        fderiv ℝ (liftOneForm hN η) hermOne ((2 : ℝ) • symToHerm A) ((2 : ℝ) • symToHerm B) +
          liftOneForm hN η hermOne (dAct A.val ((2 : ℝ) • symToHerm B)) =
        lieDeriv ρ A.val A.tr (η.val.toAlt (fun _ ↦ B)) := fun A B ↦ by
      let g (t : ℝ) := slExp (t • A.val) (by rw [Matrix.trace_smul, A.tr, smul_zero])
      have hP0 : HasDerivAt (fun t ↦ hermAct (g t) hermOne) ((2 : ℝ) • symToHerm A) 0 := by
        have h := hasDerivAt_hermAct_slExp A.val A.tr hermOne
        refine h.congr_deriv (HermSpace.ext ?_)
        change A.val * 1 + 1 * A.valᴴ = (2 : ℝ) • A.val
        rw [Matrix.mul_one, Matrix.one_mul, A.herm.eq, two_smul]
      have hV0 : HasDerivAt (fun t ↦ hermAct (g t) ((2 : ℝ) • symToHerm B))
          (dAct A.val ((2 : ℝ) • symToHerm B)) 0 :=
        hasDerivAt_hermAct_slExp A.val A.tr ((2 : ℝ) • symToHerm B)
      have hd0 : HasFDerivAt (liftOneForm hN η)
          (fderiv ℝ (liftOneForm hN η) hermOne) (hermAct (g 0) hermOne) := by
        simpa [g, slExp_zero] using hdiff hermOne hermOne_mem_posDefCone
      have hclm := (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd0 hP0).clm_apply hV0
      have heq : (fun t : ℝ ↦ liftOneForm hN η (hermAct (g t) hermOne)
            (hermAct (g t) ((2 : ℝ) • symToHerm B))) =
          fun t ↦ ρ (g t) (η.val.toAlt (fun _ ↦ B)) := funext fun t ↦ by
        rw [liftOneForm_act hN η (g t) hermOne_mem_posDefCone, liftOneForm_hermOne,
          etaZero_two_symToHerm]
      have hL := isDiffVec_hasDeriv (η.isDiff (fun _ ↦ B)) A.val A.tr
      have huniq := (hclm.congr_of_eventuallyEq
        (Eventually.of_forall (congrFun heq.symm))).unique hL
      simpa [g, zero_smul, slExp_zero, hermAct_one] using huniq
    have hsymJ : dAct X.val ((2 : ℝ) • symToHerm Y) = dAct Y.val ((2 : ℝ) • symToHerm X) :=
      HermSpace.ext <| by
        change X.val * ((2 : ℝ) • Y.val) + ((2 : ℝ) • Y.val) * X.valᴴ =
          Y.val * ((2 : ℝ) • X.val) + ((2 : ℝ) • X.val) * Y.valᴴ
        rw [X.herm.eq, Y.herm.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, add_comm]
    have hXY := hstep X Y
    have hYX := hstep Y X
    rw [hsymJ] at hXY
    have hdiff_eq : fderiv ℝ (liftOneForm hN η) hermOne
          ((2 : ℝ) • symToHerm X) ((2 : ℝ) • symToHerm Y) -
        fderiv ℝ (liftOneForm hN η) hermOne ((2 : ℝ) • symToHerm Y) ((2 : ℝ) • symToHerm X) =
        lieDeriv ρ X.val X.tr (η.val.toAlt (fun _ ↦ Y)) -
        lieDeriv ρ Y.val Y.tr (η.val.toAlt (fun _ ↦ X)) := by
      rw [← hXY, ← hYX]; abel
    rw [hdiff_eq]
    have hprim_ev := congrArg (fun β : CartanCochain 2 ρ ↦ β.toAlt ![X, Y]) hprim
    rw [cartanDeriv_apply, Fin.sum_univ_two] at hprim_ev
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hprim_ev
    have hs0 : (![X, Y] ∘ (0 : Fin 2).succAbove) = fun _ : Fin 1 ↦ Y := by
      ext i; fin_cases i; rfl
    have hs1 : (![X, Y] ∘ (1 : Fin 2).succAbove) = fun _ : Fin 1 ↦ X := by
      ext i; fin_cases i; rfl
    rw [hs0, hs1, cartanTwoForm_apply] at hprim_ev
    simpa [sub_eq_add_neg] using hprim_ev
  have hatOne_rad : ∀ w : HermSpace 𝕜 N,
      fderiv ℝ (liftOneForm hN η) hermOne hermOne w -
        fderiv ℝ (liftOneForm hN η) hermOne w hermOne = 0 := fun w ↦ by
    have hd1 := hdiff hermOne hermOne_mem_posDefCone
    have heq1 : fderiv ℝ (liftOneForm hN η) hermOne hermOne w + liftOneForm hN η hermOne w = 0 := by
      have hlineP : HasDerivAt (fun t : ℝ ↦ (1 + t) • (hermOne : HermSpace 𝕜 N))
          hermOne (0 : ℝ) := by
        simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).smul_const
          (hermOne : HermSpace 𝕜 N)
      have hd1' : HasFDerivAt (liftOneForm hN η)
          (fderiv ℝ (liftOneForm hN η) hermOne) ((1 + (0 : ℝ)) • (hermOne : HermSpace 𝕜 N)) := by
        simpa [one_smul] using hd1
      have hd1w : HasDerivAt (fun t : ℝ ↦ liftOneForm hN η ((1 + t) • hermOne) w)
          (fderiv ℝ (liftOneForm hN η) hermOne hermOne w) 0 := by
        have ha := ((ContinuousLinearMap.apply ℝ W w).hasFDerivAt
          (x := liftOneForm hN η ((1 + (0 : ℝ)) • hermOne))).comp
            ((1 + (0 : ℝ)) • (hermOne : HermSpace 𝕜 N)) hd1'
        simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.comp_apply] using ha.comp_hasDerivAt 0 hlineP
      have hsm := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).smul hd1w
      have hev : (fun t : ℝ ↦ (1 + t) • liftOneForm hN η ((1 + t) • hermOne) w) =ᶠ[𝓝 (0 : ℝ)]
          fun _ ↦ liftOneForm hN η hermOne w := by
        filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
        rw [← map_smul]
        exact liftOneForm_smul hN η hermOne_mem_posDefCone (by linarith [Set.mem_Ioi.mp ht]) w
      have h0 := (hsm.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) _)
      simpa [one_smul, add_comm] using h0
    have heq2 : fderiv ℝ (liftOneForm hN η) hermOne w hermOne + liftOneForm hN η hermOne w = 0 := by
      have hclm := hasFDerivAt_eval_self hd1
      have hev : (fun Q ↦ liftOneForm hN η Q Q) =ᶠ[𝓝 (hermOne : HermSpace 𝕜 N)]
          fun _ ↦ (0 : W) := by
        filter_upwards [isOpen_posDefCone.mem_nhds hermOne_mem_posDefCone] with Q hQ
        exact liftOneForm_radial hN η hQ
      have h0 := (hclm.congr_of_eventuallyEq hev.symm).unique
        (hasFDerivAt_const (𝕜 := ℝ) (0 : W) hermOne)
      simpa [add_apply] using congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L w) h0
    calc fderiv ℝ (liftOneForm hN η) hermOne hermOne w -
          fderiv ℝ (liftOneForm hN η) hermOne w hermOne
        = (fderiv ℝ (liftOneForm hN η) hermOne hermOne w + liftOneForm hN η hermOne w) -
          (fderiv ℝ (liftOneForm hN η) hermOne w hermOne + liftOneForm hN η hermOne w) := by abel
      _ = 0 := by rw [heq1, heq2, sub_self]
  have hatOne : ∀ a b : HermSpace 𝕜 N,
      fderiv ℝ (liftOneForm hN η) hermOne a b - fderiv ℝ (liftOneForm hN η) hermOne b a =
        coneTwoForm μ ρ γ hermOne a b := fun a b ↦ by
    let X : SymLie 𝕜 N := (1 / 2 : ℝ) • tracelessPart hN a
    let Y : SymLie 𝕜 N := (1 / 2 : ℝ) • tracelessPart hN b
    let ra : ℝ := RCLike.re a.val.trace / (N : ℝ)
    let rb : ℝ := RCLike.re b.val.trace / (N : ℝ)
    have ha : a = (2 : ℝ) • symToHerm X + ra • hermOne := by
      have h2 : (2 : ℝ) • symToHerm X = symToHerm (tracelessPart hN a) := HermSpace.ext <| by
        rw [HermSpace.val_smul]
        change (2 : ℝ) • X.val = (tracelessPart hN a).val
        dsimp only [X]; rw [SymLie.val_smul]; ext i j; simp [RCLike.real_smul_eq_coe_mul]
      rw [h2]; exact herm_decomp hN a
    have hb : b = (2 : ℝ) • symToHerm Y + rb • hermOne := by
      have h2 : (2 : ℝ) • symToHerm Y = symToHerm (tracelessPart hN b) := HermSpace.ext <| by
        rw [HermSpace.val_smul]
        change (2 : ℝ) • Y.val = (tracelessPart hN b).val
        dsimp only [Y]; rw [SymLie.val_smul]; ext i j; simp [RCLike.real_smul_eq_coe_mul]
      rw [h2]; exact herm_decomp hN b
    let D (p q : HermSpace 𝕜 N) : W :=
      fderiv ℝ (liftOneForm hN η) hermOne p q - fderiv ℝ (liftOneForm hN η) hermOne q p -
        coneTwoForm μ ρ γ hermOne p q
    have hD_addL : ∀ p₁ p₂ q, D (p₁ + p₂) q = D p₁ q + D p₂ q := fun p₁ p₂ q ↦ by
      dsimp only [D]; rw [coneTwoForm_add_left]; simp [map_add]; abel
    have hD_addR : ∀ p q₁ q₂, D p (q₁ + q₂) = D p q₁ + D p q₂ := fun p q₁ q₂ ↦ by
      dsimp only [D]; rw [coneTwoForm_add_right]; simp [map_add]; abel
    have hD_smulL : ∀ (r : ℝ) p q, D (r • p) q = r • D p q := fun r p q ↦ by
      dsimp only [D]; rw [coneTwoForm_smul_left]; simp [map_smul, smul_sub]
    have hD_smulR : ∀ (r : ℝ) p q, D p (r • q) = r • D p q := fun r p q ↦ by
      dsimp only [D]; rw [coneTwoForm_smul_right]; simp [map_smul, smul_sub]
    have hD_radL : ∀ q, D hermOne q = 0 := fun q ↦ by
      dsimp only [D]
      rw [hatOne_rad q, coneTwoForm_radial_zero hN μ hsc hγ_cont hermOne_mem_posDefCone q,
        sub_self]
    have hD_radR : ∀ p, D p hermOne = 0 := fun p ↦ by
      have hskew : D p hermOne = -D hermOne p := by
        dsimp only [D]; rw [coneTwoForm_skew μ γ hermOne p hermOne]; abel
      rw [hskew, hD_radL p, neg_zero]
    have hD_sym : D ((2 : ℝ) • symToHerm X) ((2 : ℝ) • symToHerm Y) = 0 :=
      sub_eq_zero.mpr (hatOne_sym X Y)
    have hDab : D a b = 0 := by
      simp only [ha, hb, hD_addL, hD_addR, hD_sym, hD_smulL, hD_smulR, hD_radL, hD_radR,
        smul_zero, add_zero]
    exact sub_eq_zero.mp hDab
  obtain ⟨c, hc, g, hg⟩ := posDef_scale_factor hN hP
  have hPeq : P = c • hermAct g hermOne := HermSpace.ext (by
    rw [HermSpace.val_smul, hermAct_val]; exact hg.symm)
  let T : HermSpace 𝕜 N →L[ℝ] HermSpace 𝕜 N := c⁻¹ • hermAct g⁻¹
  have hTP : T P = hermOne := by
    change (c⁻¹ • hermAct g⁻¹) P = hermOne
    rw [hPeq, smul_apply, map_smul, ← hermAct_mul, inv_mul_cancel, hermAct_one, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  have hterm : ∀ x y : HermSpace 𝕜 N,
      fderiv ℝ (liftOneForm hN η) P x y =
        ρ g (fderiv ℝ (liftOneForm hN η) hermOne (T x) (T y)) := fun x y ↦ by
    have hev : (fun Q ↦ liftOneForm hN η Q y) =ᶠ[𝓝 P]
        fun Q ↦ ρ g (liftOneForm hN η (T Q) (T y)) := by
      filter_upwards [isOpen_posDefCone.mem_nhds hP] with Q hQ
      have hQeq : Q = c • hermAct g (T Q) := by
        change Q = c • hermAct g ((c⁻¹ • hermAct g⁻¹) Q)
        rw [smul_apply, map_smul, ← hermAct_mul, mul_inv_cancel, hermAct_one, smul_smul,
          mul_inv_cancel₀ hc.ne', one_smul]
      have hyeq : y = c • hermAct g (T y) := by
        change y = c • hermAct g ((c⁻¹ • hermAct g⁻¹) y)
        rw [smul_apply, map_smul, ← hermAct_mul, mul_inv_cancel, hermAct_one, smul_smul,
          mul_inv_cancel₀ hc.ne', one_smul]
      conv_lhs => rw [hQeq, hyeq]
      have hTQ : T Q ∈ posDefCone 𝕜 N :=
        posDefCone_smul (hermAct_mem_posDefCone g⁻¹ hQ) (inv_pos.mpr hc)
      rw [liftOneForm_smul hN η (hermAct_mem_posDefCone g hTQ) hc, liftOneForm_act hN η g hTQ]
    have hL := (ContinuousLinearMap.apply ℝ W y).hasFDerivAt.comp P (hdiff P hP)
    have hR := (((ρ g).hasFDerivAt.comp _ (ContinuousLinearMap.apply ℝ W (T y)).hasFDerivAt).comp
      (T P) (hTP ▸ hdiff hermOne hermOne_mem_posDefCone)).comp P T.hasFDerivAt
    have huniq := (hL.congr_of_eventuallyEq hev.symm).unique hR
    simpa [hTP] using congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L x) huniq
  rw [hterm u v, hterm v u, ← map_sub, hatOne (T u) (T v)]
  have hu_eq : u = c • hermAct g (T u) := by
    change u = c • hermAct g ((c⁻¹ • hermAct g⁻¹) u)
    rw [smul_apply, map_smul, ← hermAct_mul, mul_inv_cancel, hermAct_one, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  have hv_eq : v = c • hermAct g (T v) := by
    change v = c • hermAct g ((c⁻¹ • hermAct g⁻¹) v)
    rw [smul_apply, map_smul, ← hermAct_mul, mul_inv_cancel, hermAct_one, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  conv_rhs => rw [hPeq, hu_eq, hv_eq]
  rw [coneTwoForm_smul hN μ hsc hγ_cont (hermAct_mem_posDefCone g hermOne_mem_posDefCone) hc,
    coneTwoForm_act hN μ hsc hγ_cont hγ_coc g hermOne_mem_posDefCone]

/-- Straight-line Poincaré primitive `poincarePrim α P₀ P = ∫₀¹ α((1 - t) P₀ + t P)(P - P₀) dt`
(`\label{def:br-vet-poincare}`). -/
def poincarePrim (α : HermSpace 𝕜 N → (HermSpace 𝕜 N →L[ℝ] W))
    (P₀ P : HermSpace 𝕜 N) : W :=
  ∫ t in (0 : ℝ)..1, α ((1 - t) • P₀ + t • P) (P - P₀)

/-- **Straight-Line Poincaré Lemma on `posDefCone 𝕜 N`**: every closed `C^1` `1`-form `α` on the
convex open cone `posDefCone 𝕜 N` satisfies `d (poincarePrim α P₀) = α`
(`\label{thm:br-vet-poincare}`). -/
theorem hasFDerivAt_poincarePrim {α : HermSpace 𝕜 N → (HermSpace 𝕜 N →L[ℝ] W)}
    (hα_cd : ContDiffOn ℝ 1 α (posDefCone 𝕜 N))
    (hα_cl : ∀ Q ∈ posDefCone 𝕜 N, ∀ u v : HermSpace 𝕜 N,
      fderiv ℝ α Q u v = fderiv ℝ α Q v u)
    {P₀ P : HermSpace 𝕜 N} (hP₀ : P₀ ∈ posDefCone 𝕜 N) (hP : P ∈ posDefCone 𝕜 N) :
    HasFDerivAt (poincarePrim α P₀) (α P) P := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_posDefCone P hP
  have hseg : ∀ Q ∈ Metric.ball P r, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (1 - t) • P₀ + t • Q ∈ posDefCone 𝕜 N := fun Q hQ t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact convex_posDefCone hP₀ (hball hQ) (by linarith [ht.2]) ht.1 (by ring)
  let f (Q : HermSpace 𝕜 N) (t : ℝ) : W := α ((1 - t) • P₀ + t • Q) (Q - P₀)
  have hf_diff : ∀ Q ∈ Metric.ball P r, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasFDerivAt (fun R ↦ f R t)
        (t • (fderiv ℝ α ((1 - t) • P₀ + t • Q)).flip (Q - P₀) +
          α ((1 - t) • P₀ + t • Q)) Q := fun Q hQ t ht ↦ by
    have hγ := hseg Q hQ t ht
    have hdα : HasFDerivAt α (fderiv ℝ α ((1 - t) • P₀ + t • Q)) ((1 - t) • P₀ + t • Q) :=
      ((hα_cd.differentiableOn (by simp) _ hγ).differentiableAt
        (isOpen_posDefCone.mem_nhds hγ)).hasFDerivAt
    have hd1 : HasFDerivAt (fun R ↦ α ((1 - t) • P₀ + t • R))
        ((fderiv ℝ α ((1 - t) • P₀ + t • Q)).comp
          (t • ContinuousLinearMap.id ℝ (HermSpace 𝕜 N))) Q := by
      have hlin : HasFDerivAt (fun R : HermSpace 𝕜 N ↦ (1 - t) • P₀ + t • R)
          (t • ContinuousLinearMap.id ℝ (HermSpace 𝕜 N)) Q :=
        ((t • ContinuousLinearMap.id ℝ (HermSpace 𝕜 N)).hasFDerivAt).const_add ((1 - t) • P₀)
      exact hdα.comp Q hlin
    have hd2 : HasFDerivAt (fun R : HermSpace 𝕜 N ↦ R - P₀)
        (ContinuousLinearMap.id ℝ (HermSpace 𝕜 N)) Q :=
      (hasFDerivAt_id (𝕜 := ℝ) Q).sub_const P₀
    have hclm := hd1.clm_apply hd2
    refine hclm.congr_fderiv ?_
    ext v
    change (α ((1 - t) • P₀ + t • Q) v) +
        (fderiv ℝ α ((1 - t) • P₀ + t • Q) (t • v)) (Q - P₀) =
      t • (fderiv ℝ α ((1 - t) • P₀ + t • Q) v (Q - P₀)) + α ((1 - t) • P₀ + t • Q) v
    rw [map_smul, smul_apply, add_comm]
  have hseg_cont : ContinuousOn (fun p : HermSpace 𝕜 N × ℝ ↦ (1 - p.2) • P₀ + p.2 • p.1)
      (Metric.ball P r ×ˢ Set.uIcc (0 : ℝ) 1) :=
    (((continuous_const.sub continuous_snd).smul continuous_const).add
      (continuous_snd.smul continuous_fst)).continuousOn
  have hF1 : ContinuousOn f.uncurry (Metric.ball P r ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun p : HermSpace 𝕜 N × ℝ ↦ α ((1 - p.2) • P₀ + p.2 • p.1))
        (Metric.ball P r ×ˢ Set.uIcc (0 : ℝ) 1) :=
      hα_cd.continuousOn.comp hseg_cont fun p hp ↦ hseg p.1 hp.1 p.2 hp.2
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (h1.prodMk (continuous_fst.sub continuous_const).continuousOn)
  have hF2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableOn ℝ (fun Q ↦ f Q t) (Metric.ball P r) :=
    fun t ht Q hQ ↦ (hf_diff Q hQ t ht).differentiableAt.differentiableWithinAt
  have hF3 : ContinuousOn (fun p : HermSpace 𝕜 N × ℝ ↦ fderiv ℝ (fun R ↦ f R p.2) p.1)
      (Metric.ball P r ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have hdα_cont : ContinuousOn (fderiv ℝ α) (posDefCone 𝕜 N) := by
      have h' := (hα_cd.fderivWithin isOpen_posDefCone.uniqueDiffOn (m := 0) (by simp)).continuousOn
      exact h'.congr fun Q hQ ↦ (fderivWithin_of_isOpen isOpen_posDefCone hQ).symm
    have h1 : ContinuousOn (fun p : HermSpace 𝕜 N × ℝ ↦
          fderiv ℝ α ((1 - p.2) • P₀ + p.2 • p.1)) (Metric.ball P r ×ˢ Set.uIcc (0 : ℝ) 1) :=
      hdα_cont.comp hseg_cont fun p hp ↦ hseg p.1 hp.1 p.2 hp.2
    have h2 : ContinuousOn (fun p : HermSpace 𝕜 N × ℝ ↦ α ((1 - p.2) • P₀ + p.2 • p.1))
        (Metric.ball P r ×ˢ Set.uIcc (0 : ℝ) 1) :=
      hα_cd.continuousOn.comp hseg_cont fun p hp ↦ hseg p.1 hp.1 p.2 hp.2
    have h1_flip : ContinuousOn (fun p : HermSpace 𝕜 N × ℝ ↦
          (fderiv ℝ α ((1 - p.2) • P₀ + p.2 • p.1)).flip)
        (Metric.ball P r ×ˢ Set.uIcc (0 : ℝ) 1) :=
      (ContinuousLinearMap.flipₗᵢ' (HermSpace 𝕜 N) (HermSpace 𝕜 N) W
        (RingHom.id ℝ) (RingHom.id ℝ)).continuous.comp_continuousOn h1
    have hterm1 : ContinuousOn (fun p : HermSpace 𝕜 N × ℝ ↦
          p.2 • (fderiv ℝ α ((1 - p.2) • P₀ + p.2 • p.1)).flip (p.1 - P₀))
        (Metric.ball P r ×ˢ Set.uIcc (0 : ℝ) 1) :=
      continuous_snd.continuousOn.smul
        (isBoundedBilinearMap_apply.continuous.comp_continuousOn
          (h1_flip.prodMk (continuous_fst.sub continuous_const).continuousOn))
    refine (hterm1.add h2).congr fun p hp ↦ ?_
    exact (hf_diff p.1 hp.1 p.2 hp.2).fderiv
  have hint_deriv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)) hF1 hF2 hF3
  refine hint_deriv.congr_fderiv ?_
  ext v
  have hint_fn : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fun R ↦ f R t) P) volume 0 1 :=
    (hF3.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨Metric.mem_ball_self hr, ht⟩).intervalIntegrable
  rw [ContinuousLinearMap.intervalIntegral_apply hint_fn v]
  have hftc : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s • α ((1 - s) • P₀ + s • P) v)
        (fderiv ℝ (fun R ↦ f R t) P v) t := fun t ht ↦ by
    have hγ := hseg P (Metric.mem_ball_self hr) t ht
    have hdα : HasFDerivAt α (fderiv ℝ α ((1 - t) • P₀ + t • P)) ((1 - t) • P₀ + t • P) :=
      ((hα_cd.differentiableOn (by simp) _ hγ).differentiableAt
        (isOpen_posDefCone.mem_nhds hγ)).hasFDerivAt
    have hd_seg : HasDerivAt (fun s : ℝ ↦ (1 - s) • P₀ + s • P) (P - P₀) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const P₀
      have h2 := (hasDerivAt_id t).smul_const P
      exact (h1.add h2).congr_deriv (by rw [zero_sub, neg_one_smul, one_smul]; abel)
    have hαv := ((ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp _ hdα).comp_hasDerivAt t hd_seg
    have hprod := (hasDerivAt_id t).smul hαv
    refine hprod.congr_deriv ?_
    rw [(hf_diff P (Metric.mem_ball_self hr) t ht).fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.flip_apply, Function.comp_apply, id_eq, one_smul]
    rw [hα_cl _ hγ (P - P₀) v]
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    (((ContinuousLinearMap.apply ℝ W v).continuous.comp_continuousOn
      (hF3.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨Metric.mem_ball_self hr, ht⟩)).intervalIntegrable)
  simpa [one_smul, zero_smul] using hval

/-- **Convex-Cone Van Est Trivialization (`vanEst_second_vanish`)**: if `cartanTwoForm` admits a
`C^1` primitive `η : CartanH1 1 ρ`, then `γ` is the coboundary of a continuous `1`-cochain `Φ`
(`\label{thm:br-vet-vanest}`). -/
theorem vanEst_second_vanish (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (η : CartanH1 1 ρ)
    (hprim : cartanDeriv ρ η.val η.isDiff = cartanTwoForm hN μ hsc hγ_cont hγ_coc) :
    ∃ Φ : Matrix.SpecialLinearGroup (Fin N) 𝕜 → W,
      Continuous Φ ∧ ∀ g h : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        γ (g, h) = repCobdry ρ Φ (g, h) := by
  let α (P₀ P : HermSpace 𝕜 N) : HermSpace 𝕜 N →L[ℝ] W :=
    coneOneForm μ ρ γ P₀ P - liftOneForm hN η P
  have hα_cd : ∀ {P₀ : HermSpace 𝕜 N}, P₀ ∈ posDefCone 𝕜 N →
      ContDiffOn ℝ 1 (α P₀) (posDefCone 𝕜 N) := fun {P₀} hP₀ ↦
    ((contDiffOn_coneOneForm hN μ hsc hγ_cont hP₀).of_le (WithTop.coe_le_coe.mpr le_top)).sub
      (contDiffOn_liftOneForm hN hsc η)
  have hα_cl : ∀ {P₀ Q : HermSpace 𝕜 N}, P₀ ∈ posDefCone 𝕜 N → Q ∈ posDefCone 𝕜 N →
      ∀ u v : HermSpace 𝕜 N, fderiv ℝ (α P₀) Q u v = fderiv ℝ (α P₀) Q v u := by
    intro P₀ Q hP₀ hQ u v
    have hd1 := ((contDiffOn_coneOneForm hN μ hsc hγ_cont hP₀).differentiableOn
      (by simp) Q hQ).differentiableAt (isOpen_posDefCone.mem_nhds hQ)
    have hd2 := ((contDiffOn_liftOneForm hN hsc η).differentiableOn
      (by simp) Q hQ).differentiableAt (isOpen_posDefCone.mem_nhds hQ)
    have hfd : fderiv ℝ (α P₀) Q =
        fderiv ℝ (coneOneForm μ ρ γ P₀) Q - fderiv ℝ (liftOneForm hN η) Q :=
      fderiv_sub hd1 hd2
    have hsub : fderiv ℝ (α P₀) Q u v - fderiv ℝ (α P₀) Q v u = 0 := by
      rw [hfd]; simp only [sub_apply]
      calc (fderiv ℝ (coneOneForm μ ρ γ P₀) Q u v - fderiv ℝ (liftOneForm hN η) Q u v) -
            (fderiv ℝ (coneOneForm μ ρ γ P₀) Q v u - fderiv ℝ (liftOneForm hN η) Q v u)
          = (fderiv ℝ (coneOneForm μ ρ γ P₀) Q u v - fderiv ℝ (coneOneForm μ ρ γ P₀) Q v u) -
            (fderiv ℝ (liftOneForm hN η) Q u v - fderiv ℝ (liftOneForm hN η) Q v u) := by abel
        _ = 0 := by
            rw [coneTwoForm_eq_of_base hN μ hsc hγ_cont hγ_coc hP₀ hQ u v,
              extDeriv_liftOneForm_eq_coneTwoForm hN μ hsc hγ_cont hγ_coc η hprim hQ u v,
              sub_self]
    exact sub_eq_zero.mp hsub
  let F (P₀ P₁ : HermSpace 𝕜 N) : W := poincarePrim (α P₀) P₀ P₁
  have hF_self : ∀ P₀ : HermSpace 𝕜 N, F P₀ P₀ = 0 := fun P₀ ↦ by
    simp [F, poincarePrim]
  have hF_cob : ∀ {P₀ P₁ P₂ : HermSpace 𝕜 N}, P₀ ∈ posDefCone 𝕜 N → P₁ ∈ posDefCone 𝕜 N →
      P₂ ∈ posDefCone 𝕜 N → F P₁ P₂ - F P₀ P₂ + F P₀ P₁ = -smoothCNorm μ ρ γ P₀ P₁ P₂ := by
    intro P₀ P₁ P₂ hP₀ hP₁ hP₂
    let G (P : HermSpace 𝕜 N) : W := F P₁ P - F P₀ P + smoothCNorm μ ρ γ P₀ P₁ P
    have hG_deriv : ∀ P ∈ posDefCone 𝕜 N, HasFDerivAt G 0 P := fun P hP ↦ by
      have hd1 := hasFDerivAt_poincarePrim (hα_cd hP₁) (fun Q hQ ↦ hα_cl hP₁ hQ) hP₁ hP
      have hd0 := hasFDerivAt_poincarePrim (hα_cd hP₀) (fun Q hQ ↦ hα_cl hP₀ hQ) hP₀ hP
      have hdC : HasFDerivAt (fun Q ↦ smoothCNorm μ ρ γ P₀ P₁ Q)
          (fderiv ℝ (fun Q ↦ smoothCNorm μ ρ γ P₀ P₁ Q) P) P :=
        (((contDiffOn_smoothCNorm hN μ hsc hγ_cont).comp
          (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
          fun Q hQ ↦ ⟨hP₀, hP₁, hQ⟩).differentiableOn (by simp) P hP).differentiableAt
          (isOpen_posDefCone.mem_nhds hP) |>.hasFDerivAt
      have hsum := (hd1.sub hd0).add hdC
      refine hsum.congr_fderiv ?_
      have hα_sub : α P₁ P - α P₀ P = coneOneForm μ ρ γ P₁ P - coneOneForm μ ρ γ P₀ P := by
        dsimp only [α]; abel
      rw [hα_sub, coneOneForm_sub hN μ hsc hγ_cont hγ_coc hP₀ hP₁ hP, neg_add_cancel]
    have hG_const := convex_posDefCone.is_const_of_fderivWithin_eq_zero
      (fun P hP ↦ (hG_deriv P hP).differentiableAt.differentiableWithinAt)
      (fun P hP ↦ by rw [fderivWithin_of_isOpen isOpen_posDefCone hP, (hG_deriv P hP).fderiv])
      hP₂ hP₁
    dsimp only [G] at hG_const
    rw [hF_self P₁, zero_sub, smoothCNorm_diag_right hN μ hsc hγ_cont hγ_coc hP₀ hP₁,
      add_zero] at hG_const
    rw [← sub_eq_zero]
    calc (F P₁ P₂ - F P₀ P₂ + F P₀ P₁) - -smoothCNorm μ ρ γ P₀ P₁ P₂
        = (F P₁ P₂ - F P₀ P₂ + smoothCNorm μ ρ γ P₀ P₁ P₂) - -F P₀ P₁ := by abel
      _ = 0 := sub_eq_zero.mpr hG_const
  have hF_act : ∀ (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) {P₀ P₁ : HermSpace 𝕜 N},
      P₀ ∈ posDefCone 𝕜 N → P₁ ∈ posDefCone 𝕜 N →
      F (hermAct g P₀) (hermAct g P₁) = ρ g (F P₀ P₁) := fun g {P₀ P₁} hP₀ hP₁ ↦ by
    unfold F poincarePrim
    have hcont : ContinuousOn (fun t : ℝ ↦ α P₀ ((1 - t) • P₀ + t • P₁) (P₁ - P₀))
        (Set.uIcc (0 : ℝ) 1) := by
      have hseg : ContinuousOn (fun t : ℝ ↦ (1 - t) • P₀ + t • P₁) (Set.uIcc (0 : ℝ) 1) :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).continuousOn
      have h1 := (hα_cd hP₀).continuousOn.comp hseg fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact convex_posDefCone hP₀ hP₁ (by linarith [ht.2]) ht.1 (by ring)
      exact (ContinuousLinearMap.apply ℝ W (P₁ - P₀)).continuous.comp_continuousOn h1
    rw [← (ρ g).intervalIntegral_comp_comm hcont.intervalIntegrable]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hγt : (1 - t) • P₀ + t • P₁ ∈ posDefCone 𝕜 N :=
      convex_posDefCone hP₀ hP₁ (by linarith [ht.2]) ht.1 (by ring)
    have h1 : (1 - t) • hermAct g P₀ + t • hermAct g P₁ = hermAct g ((1 - t) • P₀ + t • P₁) := by
      simp [map_add, map_smul]
    have h2 : hermAct g P₁ - hermAct g P₀ = hermAct g (P₁ - P₀) := (map_sub (hermAct g) P₁ P₀).symm
    rw [h1, h2]
    dsimp only [α]
    rw [sub_apply, sub_apply, map_sub (ρ g),
      coneOneForm_act hN μ hsc hγ_cont g hP₀ hγt (P₁ - P₀),
      liftOneForm_act hN η g hγt (P₁ - P₀)]
  let f (g₀ g₁ : Matrix.SpecialLinearGroup (Fin N) 𝕜) : W :=
    simplicialPrism μ ρ γ g₀ g₁ - F (projCone g₀) (projCone g₁)
  let Φ (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) : W := f 1 g
  have hΦ_cont : Continuous Φ := by
    have hF_proj : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        F (projCone 1) (projCone g)) := by
      have h1 : ContinuousOn (F (projCone (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜)))
          (posDefCone 𝕜 N) := fun P hP ↦
        (hasFDerivAt_poincarePrim (hα_cd (projCone_mem 1))
          (fun Q hQ ↦ hα_cl (projCone_mem 1) hQ) (projCone_mem 1)
          hP).continuousAt.continuousWithinAt
      exact h1.comp_continuous continuous_projCone projCone_mem
    exact (continuous_simplicialPrism_one hN μ hsc hγ_cont).sub hF_proj
  refine ⟨Φ, hΦ_cont, fun g h ↦ ?_⟩
  have hf_eq : ∀ u a b : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      f (u * a) (u * b) = ρ u (f a b) := fun u a b ↦ by
    dsimp only [f]
    rw [simplicialPrism_equiv hN μ hsc hγ_cont u a b, projCone_mul, projCone_mul,
      hF_act u (projCone_mem a) (projCone_mem b), map_sub]
  have hcob : f g (g * h) - f 1 (g * h) + f 1 g = homCoc ρ γ 1 g (g * h) := by
    dsimp only [f]
    have hsp := simplicialPrism_cobdry hN μ hsc hγ_cont hγ_coc 1 g (g * h)
    have hfc := hF_cob (projCone_mem (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜))
      (projCone_mem g) (projCone_mem (g * h))
    calc (simplicialPrism μ ρ γ g (g * h) - F (projCone g) (projCone (g * h))) -
          (simplicialPrism μ ρ γ 1 (g * h) - F (projCone 1) (projCone (g * h))) +
          (simplicialPrism μ ρ γ 1 g - F (projCone 1) (projCone g))
        = (simplicialPrism μ ρ γ g (g * h) - simplicialPrism μ ρ γ 1 (g * h) +
            simplicialPrism μ ρ γ 1 g) -
          (F (projCone g) (projCone (g * h)) - F (projCone 1) (projCone (g * h)) +
            F (projCone 1) (projCone g)) := by abel
      _ = homCoc ρ γ 1 g (g * h) := by rw [hsp, hfc]; abel
  rw [repCobdry_apply]
  have hfg : ρ g (Φ h) = f g (g * h) := by
    dsimp only [Φ]; rw [← hf_eq g 1 h, mul_one]
  rw [hfg]
  change γ (g, h) = f g (g * h) - f 1 (g * h) + f 1 g
  rw [hcob, homCoc_one_left, inv_mul_cancel_left]

end VanEst

/-! ### 4. Orthogonal Invariant Split and Unconditional `HasFactorVanish` -/

section FactorVanish

private lemma exists_primitive_of_orth_inversion {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (hInvOrth : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (σ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) V),
      σ.IsUnitary → σ.IsJointlyContinuous → σ.invariants = ⊥ →
      ∀ (β : CartanH1 2 σ), cartanDeriv σ β.val β.isDiff = 0 →
      ∃ η : CartanH1 1 σ, cartanDeriv σ η.val η.isDiff = β.val)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ) :
    ∃ η : CartanH1 1 ρ,
      cartanDeriv ρ η.val η.isDiff = cartanTwoForm (by omega) μ hsc hγ_cont hγ_coc := by
  let S : Submodule ℝ W := ρ.invariants
  have hS_closed : IsClosed (S : Set W) := by
    have heq : (S : Set W) = ⋂ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        { w : W | ρ g w = w } := by
      ext w; simp [S, ContRepresentation.mem_invariants]
    rw [heq]
    exact isClosed_iInter fun g ↦ isClosed_eq (ρ g).continuous continuous_id
  have _ : CompleteSpace S := hS_closed.completeSpace_coe
  have _ : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  have hS_orth_closed : IsClosed (Sᗮ : Set W) := S.isClosed_orthogonal
  have _ : CompleteSpace Sᗮ := hS_orth_closed.completeSpace_coe
  have _ : Sᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Sᗮ
  have hmem_orth : ∀ (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) (w : W), w ∈ Sᗮ → ρ g w ∈ Sᗮ := by
    intro g w hw u hu
    have hgu : ρ g⁻¹ u = u := hu g⁻¹
    have h1 := hunit.inner_map_map g⁻¹ (ρ g w) u
    rw [← rep_mul_apply, inv_mul_cancel, rep_one_apply, hgu] at h1
    rw [real_inner_comm, ← h1, real_inner_comm]; exact hw u hu
  let ρ_ort : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) Sᗮ :=
    ρ.subrepresentation Sᗮ hmem_orth
  have hunit_ort : ρ_ort.IsUnitary := hunit.subrepresentation hmem_orth
  have hsc_ort : ρ_ort.IsJointlyContinuous := hsc.subrepresentation Sᗮ hmem_orth
  have hinv_ort : ρ_ort.invariants = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    have hwS : w.1 ∈ S := fun g ↦ by
      rw [← ContRepresentation.coe_subrepresentation_apply (hW := hmem_orth)]
      exact congrArg Subtype.val (hw g)
    have h0 : inner ℝ w.1 w.1 = 0 := w.2 w.1 hwS
    exact Subtype.ext (inner_self_eq_zero.mp h0)
  let P_inv : W →L[ℝ] S := S.orthogonalProjectionOnto
  let P_ort : W →L[ℝ] Sᗮ := Sᗮ.orthogonalProjectionOnto
  have hproj_inner : ∀ (K : Submodule ℝ W) [K.HasOrthogonalProjection] (v : W) (u : K),
      inner ℝ (K.orthogonalProjectionOnto v).1 u.1 = inner ℝ v u.1 := fun K _ v u ↦ by
    have h := Submodule.starProjection_inner_eq_zero (K := K) v u.1 u.2
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  have hP_ort_comm : ∀ (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) (w : W),
      P_ort (ρ g w) = ρ_ort g (P_ort w) := fun g w ↦ by
    refine ext_inner_right ℝ fun u ↦ ?_
    change inner ℝ (P_ort (ρ g w)).1 u.1 = inner ℝ (ρ_ort g (P_ort w)).1 u.1
    rw [ContRepresentation.coe_subrepresentation_apply (hW := hmem_orth), hproj_inner Sᗮ]
    have h1 := hunit.inner_map_map g⁻¹ (ρ g w) u.1
    rw [← rep_mul_apply, inv_mul_cancel, rep_one_apply] at h1
    have h2 := hunit.inner_map_map g⁻¹ (ρ g (P_ort w).1) u.1
    rw [← rep_mul_apply, inv_mul_cancel, rep_one_apply] at h2
    rw [← h1, ← h2]
    exact (hproj_inner Sᗮ w ⟨ρ g⁻¹ u.1, hmem_orth g⁻¹ u.1 u.2⟩).symm
  have hP_inv_comm : ∀ (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) (w : W),
      P_inv (ρ g w) = P_inv w := fun g w ↦ by
    refine ext_inner_right ℝ fun u ↦ ?_
    change inner ℝ (P_inv (ρ g w)).1 u.1 = inner ℝ (P_inv w).1 u.1
    rw [hproj_inner S, hproj_inner S]
    have h1 := hunit.inner_map_map g⁻¹ (ρ g w) u.1
    rw [← rep_mul_apply, inv_mul_cancel, rep_one_apply, u.2 g⁻¹] at h1
    exact h1.symm
  have hdecomp : ∀ w : W, w = (P_inv w).1 + (P_ort w).1 := fun w ↦ by
    have h1 : w - (P_inv w).1 ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have h2 : (P_ort w).1 = w - (P_inv w).1 := by
      have hsum : w = (P_inv w).1 + (w - (P_inv w).1) := by abel
      conv_lhs => rw [hsum]
      rw [map_add, Submodule.coe_add]
      have h0 : P_ort (P_inv w).1 = 0 := by
        refine ext_inner_right ℝ fun u ↦ ?_
        change inner ℝ (P_ort (P_inv w).1).1 u.1 = inner ℝ (0 : W) u.1
        rw [inner_zero_left, hproj_inner Sᗮ]
        exact u.2 (P_inv w).1 (P_inv w).2
      rw [h0, Submodule.coe_zero, zero_add]
      exact congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w - (P_inv w).1, h1⟩)
    rw [h2]; abel
  let α := cartanTwoForm (by omega : 1 ≤ N) μ hsc hγ_cont hγ_coc
  obtain ⟨hα_diff, hα_cl⟩ := cartanTwoForm_isDiff_and_closed (by omega : 1 ≤ N) μ hsc hγ_cont hγ_coc
  -- 1. Invariant projection vanishes by `CartanCurvatureBound.inv_alt_zero`:
  have hα_inv_zero : ∀ X Y : SymLie 𝕜 N, P_inv (α.toAlt ![X, Y]) = 0 := by
    let B : SymLie 𝕜 N →ₗ[ℝ] SymLie 𝕜 N →ₗ[ℝ] S :=
      { toFun := fun X ↦
          { toFun := fun Y ↦ P_inv (α.toAlt ![X, Y])
            map_add' := fun Y₁ Y₂ ↦ by
              have h : ![X, Y₁ + Y₂] = Function.update ![X, Y₁] 1 (Y₁ + Y₂) := by
                ext i; fin_cases i <;> simp
              rw [h, AlternatingMap.map_update_add, map_add]
              congr 2 <;> (congr 1; ext i; fin_cases i <;> simp)
            map_smul' := fun r Y ↦ by
              have h : ![X, r • Y] = Function.update ![X, Y] 1 (r • Y) := by
                ext i; fin_cases i <;> simp
              rw [h, AlternatingMap.map_update_smul, map_smul, RingHom.id_apply]
              congr 3; ext i; fin_cases i <;> simp }
        map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ by
          change P_inv (α.toAlt ![X₁ + X₂, Y]) = P_inv (α.toAlt ![X₁, Y]) + P_inv (α.toAlt ![X₂, Y])
          have h : ![X₁ + X₂, Y] = Function.update ![X₁, Y] 0 (X₁ + X₂) := by
            ext i; fin_cases i <;> simp
          rw [h, AlternatingMap.map_update_add, map_add]
          congr 2 <;> (congr 1; ext i; fin_cases i <;> simp)
        map_smul' := fun r X ↦ LinearMap.ext fun Y ↦ by
          change P_inv (α.toAlt ![r • X, Y]) = r • P_inv (α.toAlt ![X, Y])
          have h : ![r • X, Y] = Function.update ![X, Y] 0 (r • X) := by
            ext i; fin_cases i <;> simp
          rw [h, AlternatingMap.map_update_smul, map_smul]
          congr 3; ext i; fin_cases i <;> simp }
    exact inv_alt_zero hN B
      (fun X ↦ by
        change P_inv (α.toAlt ![X, X]) = 0
        rw [α.toAlt.map_eq_zero_of_eq ![X, X] (i := 0) (j := 1) rfl (by decide), map_zero])
      (fun k hk X Y ↦ by
        change P_inv (α.toAlt ![conjSym k hk X, conjSym k hk Y]) = P_inv (α.toAlt ![X, Y])
        have hcomp : ![conjSym k hk X, conjSym k hk Y] = fun i ↦ conjSym k hk (![X, Y] i) := by
          ext i; fin_cases i <;> rfl
        rw [hcomp, α.equivariant k hk, hP_inv_comm])
  -- 2. Orthogonal projection is a closed `C^1` `2`-cochain for `ρ_ort`:
  let α_ort : CartanCochain 2 ρ_ort :=
    { toAlt := P_ort.toLinearMap.compAlternatingMap α.toAlt
      equivariant := fun k hk v ↦ by
        change P_ort (α.toAlt (fun i ↦ conjSym k hk (v i))) = ρ_ort k (P_ort (α.toAlt v))
        rw [α.equivariant k hk v, hP_ort_comm] }
  have hα_ort_diff : IsDiffCochain ρ_ort α_ort := fun v ↦ by
    obtain ⟨L, hL⟩ := hα_diff v
    refine ⟨P_ort.toLinearMap.comp L, fun M hM ↦ ?_⟩
    change HasDerivAt (fun t : ℝ ↦
        ρ_ort (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])) (α_ort.toAlt v)) _ 0
    have heq : (fun t : ℝ ↦ ρ_ort (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero]))
        (α_ort.toAlt v)) =
        fun t ↦ P_ort (ρ (slExp (t • M) (by rw [Matrix.trace_smul, hM, smul_zero])) (α.toAlt v)) :=
      funext fun t ↦ (hP_ort_comm _ _).symm
    rw [heq]
    exact P_ort.hasFDerivAt.comp_hasDerivAt 0 (hL M hM)
  have hα_ort_cl : cartanDeriv ρ_ort α_ort hα_ort_diff = 0 := by
    ext v
    rw [cartanDeriv_apply, CartanCochain.toAlt_zero, zero_apply]
    have hterm : ∀ i : Fin 3,
        lieDeriv ρ_ort (v i).val (v i).tr (α_ort.toAlt (v ∘ i.succAbove)) =
          P_ort (lieDeriv ρ (v i).val (v i).tr (α.toAlt (v ∘ i.succAbove))) := fun i ↦ by
      have h1 := isDiffVec_hasDeriv (hα_diff (v ∘ i.succAbove)) (v i).val (v i).tr
      have h2 : HasLieDeriv ρ_ort (v i).val (v i).tr (α_ort.toAlt (v ∘ i.succAbove))
          (P_ort (lieDeriv ρ (v i).val (v i).tr (α.toAlt (v ∘ i.succAbove)))) := by
        change HasDerivAt (fun t : ℝ ↦
            ρ_ort (slExp (t • (v i).val) (by rw [Matrix.trace_smul, (v i).tr, smul_zero]))
              (α_ort.toAlt (v ∘ i.succAbove))) _ 0
        have heq : (fun t : ℝ ↦
              ρ_ort (slExp (t • (v i).val) (by rw [Matrix.trace_smul, (v i).tr, smul_zero]))
                (α_ort.toAlt (v ∘ i.succAbove))) =
            fun t ↦ P_ort (ρ (slExp (t • (v i).val)
              (by rw [Matrix.trace_smul, (v i).tr, smul_zero])) (α.toAlt (v ∘ i.succAbove))) :=
          funext fun t ↦ (hP_ort_comm _ _).symm
        rw [heq]; exact P_ort.hasFDerivAt.comp_hasDerivAt 0 h1
      exact h2.eq_lieDeriv
    simp_rw [hterm, ← map_smul, ← map_sum]
    have h0 := congrArg (fun β : CartanCochain 3 ρ ↦ β.toAlt v) hα_cl
    rw [cartanDeriv_apply, CartanCochain.toAlt_zero, zero_apply] at h0
    rw [h0, map_zero]
  obtain ⟨η_ort, hη_ort⟩ := hInvOrth Sᗮ ρ_ort hunit_ort hsc_ort hinv_ort
    ⟨α_ort, hα_ort_diff⟩ hα_ort_cl
  -- 3. Lift `η_ort` back to `W` via `Sᗮ.subtypeL`:
  let inc : Sᗮ →L[ℝ] W := Sᗮ.subtypeL
  let η_val : CartanCochain 1 ρ :=
    { toAlt := inc.toLinearMap.compAlternatingMap η_ort.val.toAlt
      equivariant := fun k hk v ↦ by
        change (η_ort.val.toAlt (fun i ↦ conjSym k hk (v i))).1 = ρ k (η_ort.val.toAlt v).1
        rw [η_ort.val.equivariant k hk v, ContRepresentation.coe_subrepresentation_apply] }
  have hη_diff : IsDiffCochain ρ η_val := fun v ↦ by
    obtain ⟨L, hL⟩ := η_ort.isDiff v
    refine ⟨inc.toLinearMap.comp L, fun M hM ↦ ?_⟩
    have hcomp := inc.hasFDerivAt.comp_hasDerivAt 0 (hL M hM)
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (ContRepresentation.coe_subrepresentation_apply _ _).symm)
  refine ⟨⟨η_val, hη_diff⟩, ?_⟩
  ext v
  rw [cartanDeriv_apply]
  have hterm : ∀ i : Fin 2,
      lieDeriv ρ (v i).val (v i).tr (η_val.toAlt (v ∘ i.succAbove)) =
        (lieDeriv ρ_ort (v i).val (v i).tr (η_ort.val.toAlt (v ∘ i.succAbove))).1 := fun i ↦ by
    have h1 := isDiffVec_hasDeriv (η_ort.isDiff (v ∘ i.succAbove)) (v i).val (v i).tr
    have h2 : HasLieDeriv ρ (v i).val (v i).tr (η_val.toAlt (v ∘ i.succAbove))
        (lieDeriv ρ_ort (v i).val (v i).tr (η_ort.val.toAlt (v ∘ i.succAbove))).1 :=
      (inc.hasFDerivAt.comp_hasDerivAt 0 h1).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (ContRepresentation.coe_subrepresentation_apply _ _).symm)
    exact h2.eq_lieDeriv
  simp_rw [hterm]
  have hsum_eq : ∑ i : Fin 2, ((-1 : ℝ) ^ i.val) •
        (lieDeriv ρ_ort (v i).val (v i).tr (η_ort.val.toAlt (v ∘ i.succAbove))).1 =
      ((cartanDeriv ρ_ort η_ort.val η_ort.isDiff).toAlt v).1 := by
    rw [cartanDeriv_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hsum_eq, hη_ort]
  change (P_ort (α.toAlt v)).1 = α.toAlt v
  have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have hinv0 : P_inv (α.toAlt v) = 0 := by rw [hv_eq]; exact hα_inv_zero (v 0) (v 1)
  have hdec := hdecomp (α.toAlt v)
  rw [hinv0, Submodule.coe_zero, zero_add] at hdec
  exact hdec.symm

/-- **Unconditional Real Factor Vanishing (`7 ≤ N`)**: every `SL(N, ℝ)` (`7 ≤ N`) satisfies
`BochnerProductCohomology.HasFactorVanish` (`\label{thm:br-vet-real}`). -/
theorem factorVanish_sl_real {N : ℕ} (hN : 7 ≤ N) :
    HasFactorVanish (Matrix.SpecialLinearGroup (Fin N) ℝ) where
  homTrivial := fun φ g ↦ hom_trivial_sl (by omega : 3 ≤ N) φ g
  firstVanish := fun ρ hunit hsc hinv ↦ first_vanish_sl (by omega : 5 ≤ N) ρ hunit hsc hinv
  secondVanish := by
    intro W _ _ _ _ ρ hunit hsc γ hγ_cont hγ_coc _
    let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) :=
      borel (Matrix.SpecialLinearGroup (Fin N) ℝ)
    have _ : BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := ⟨rfl⟩
    have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
    let μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ) := Measure.haar
    obtain ⟨η, hη⟩ := exists_primitive_of_orth_inversion (by omega : 3 ≤ N) μ ρ hunit hsc
      (fun V _ _ _ σ hu hs hi β hcl ↦
        exists_cartanDeriv_eq_of_closed_real (by omega : 3 ≤ N) (by omega : 4 * (1 + 1) < N + 2)
          μ hu hs hi β hcl) hγ_cont hγ_coc
    exact vanEst_second_vanish (by omega : 1 ≤ N) μ hsc hγ_cont hγ_coc η hη

/-- **Unconditional Complex Factor Vanishing (`5 ≤ N`)**: every `SL(N, ℂ)` (`5 ≤ N`) satisfies
`BochnerProductCohomology.HasFactorVanish` (`\label{thm:br-vet-complex}`). -/
theorem factorVanish_sl_complex {N : ℕ} (hN : 5 ≤ N) :
    HasFactorVanish (Matrix.SpecialLinearGroup (Fin N) ℂ) where
  homTrivial := fun φ g ↦ hom_trivial_sl (by omega : 3 ≤ N) φ g
  firstVanish := fun ρ hunit hsc hinv ↦ first_vanish_sl (by omega : 5 ≤ N) ρ hunit hsc hinv
  secondVanish := by
    intro W _ _ _ _ ρ hunit hsc γ hγ_cont hγ_coc _
    let _ : MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) :=
      borel (Matrix.SpecialLinearGroup (Fin N) ℂ)
    have _ : BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := ⟨rfl⟩
    have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
    let μ : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ) := Measure.haar
    obtain ⟨η, hη⟩ := exists_primitive_of_orth_inversion (by omega : 3 ≤ N) μ ρ hunit hsc
      (fun V _ _ _ σ hu hs hi β hcl ↦
        exists_cartanDeriv_eq_of_closed_complex (by omega : 3 ≤ N) (by omega : 2 * (1 + 1) < N)
          μ hu hs hi β hcl) hγ_cont hγ_coc
    exact vanEst_second_vanish (by omega : 1 ≤ N) μ hsc hγ_cont hγ_coc η hη

/-! ### 5. Concrete Ground Witnesses -/

/-- Ground witness: unconditional `HasFactorVanish` at the sharp rank thresholds `N = 7` over `ℝ`,
`N = 5` over `ℂ`, and the Garland–Borel rank `N = 12` over both `ℝ` and `ℂ`
(`\label{prop:br-vet-ground}`). -/
theorem ground_factorVanish_thresholds :
    HasFactorVanish (Matrix.SpecialLinearGroup (Fin 7) ℝ) ∧
    HasFactorVanish (Matrix.SpecialLinearGroup (Fin 5) ℂ) ∧
    HasFactorVanish (Matrix.SpecialLinearGroup (Fin 12) ℝ) ∧
    HasFactorVanish (Matrix.SpecialLinearGroup (Fin 12) ℂ) :=
  ⟨factorVanish_sl_real (by omega), factorVanish_sl_complex (by omega),
    factorVanish_sl_real (by omega), factorVanish_sl_complex (by omega)⟩

end FactorVanish


end PaperLib.Algebra.KTheory.BorelRegulator.VanEstTrivialization

end
