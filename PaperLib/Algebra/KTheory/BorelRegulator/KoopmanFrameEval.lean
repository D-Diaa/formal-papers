/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth
public import PaperLib.Algebra.KTheory.BorelRegulator.HigherSiegelMoment
public import PaperLib.Algebra.KTheory.BorelRegulator.ProdFormLift
public import PaperLib.Algebra.KTheory.GarlandSiegel.SiegelKoopmanShapiro

import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Koopman Frame Evaluation, Bochner–FTC Criterion, and Ergodicity

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`HigherSiegelMoment`, `ProdFormLift`, and `SiegelKoopmanShapiro`, the frame-evaluation embedding and
ergodicity core of the Koopman product form complex:

1. **Frame Evaluation (`frameEvalProdFun`, `frameEvalProd`, `liftProdFormAmb_frameEvalProd_ae`)**:
   maps every `congElem F₀ N`-invariant `d`-form `ωAmb` with polynomial Cartan-frame growth
   `2 * k + 2 ≤ N` into `prodFormSub (fundKoopman hN' μ C) d` and identifies its `liftProdFormAmb`
   with the pullback along `piNorm`.
2. **Bochner–FTC Criterion and Alternating Cancellation (`hasDerivAt_fundKoopman_of_curve_deriv`,
   `alt_sym_variation_sum_eq_zero`)**:
   proves strong `L²` curve differentiation from pointwise smooth curve derivatives via Fubini and
   the pairwise cancellation of symmetric frame-variation sums in alternating forms.
3. **Ergodicity and Invariant-Form Identification (`haar_cong_fund_pos`,
   `fundKoopman_invariants_const`, `frameEvalProdFun_invSmoothForm`,
   `exists_invCartanForm_of_invariants`, `invCartanForm_eq_zero_of_frameEval_zero`)**:
   proves via Fubini that `fundKoopman`-invariant `L²` functions are a.e. constant and identifies
   invariant `d`-forms in `prodFormSub` with `InvCartanForm F₀ N d`.
-/

public noncomputable section

open Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth
open PaperLib.Algebra.KTheory.BorelRegulator.GardingOrbit
open PaperLib.Algebra.KTheory.BorelRegulator.HigherSiegelMoment
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.ProdFormLift
open PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
open PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspCocycleModerate
open PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelKoopmanShapiro
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open TauCeti
open scoped BigOperators ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix
  MatrixGroups MatrixOrder NNReal NumberField
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFrameEval

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-! ### 1. Frame Evaluation into `ProdFormSpace` and Pullback Lift Identity -/

section FrameEval

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Pointwise Cartan-frame evaluation of an ambient `d`-form `ωAmb` on `ArchPosCone F₀ N`
normalized by the factor `2` so `liftProdFormAmb ∘ frameEvalProd` pulls back via `piNorm` with
constant `+1` (`\label{def:br-kfb-frame}`). -/
@[expose]
def frameEvalProdFun {d : ℕ}
    (ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (I : Fin d → ProdSymIdx F₀ N) (q : ArchProd F₀ N) : ℝ :=
  ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
    (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i)))

/-- Left `congElem F₀ N`-invariance of `frameEvalProdFun` for `congElem`-invariant forms
(`\label{prop:br-kfb-frame}`). -/
theorem frameEvalProdFun_cong_inv {d : ℕ}
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hinv : ∀ (γ : congElem F₀ N) (P : ArchPosCone F₀ N),
      (ωAmb (archConeAct (archEmbed F₀ N γ.1.1) P).1).compContinuousLinearMap
          (archHermAct (archEmbed F₀ N γ.1.1)) = ωAmb P.1)
    (I : Fin d → ProdSymIdx F₀ N) (γ : congElem F₀ N) (q : ArchProd F₀ N) :
    frameEvalProdFun ωAmb I (congEmbed F₀ N γ * q) = frameEvalProdFun ωAmb I q := by
  unfold frameEvalProdFun
  have h1 : archConeAct (congEmbed F₀ N γ * q) (archConeBasepoint F₀ N) =
      archConeAct (archEmbed F₀ N γ.1.1) (archConeAct q (archConeBasepoint F₀ N)) :=
    archConeAct_mul (archEmbed F₀ N γ.1.1) q (archConeBasepoint F₀ N)
  have h2 : (fun i ↦ (2 : ℝ) • archHermAct (congEmbed F₀ N γ * q) (prodSymElem (I i))) =
      fun i ↦ archHermAct (archEmbed F₀ N γ.1.1)
        ((2 : ℝ) • archHermAct q (prodSymElem (I i))) := funext fun i ↦ by
    change (2 : ℝ) • archHermAct (archEmbed F₀ N γ.1.1 * q) (prodSymElem (I i)) = _
    rw [archHermAct_mul, map_smul]
  rw [h1, h2]
  exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ ↦
      α (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))))
    (hinv γ (archConeAct q (archConeBasepoint F₀ N)))

theorem frameEvalProdFun_actDom {d : ℕ}
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hinv : ∀ (γ : congElem F₀ N) (P : ArchPosCone F₀ N),
      (ωAmb (archConeAct (archEmbed F₀ N γ.1.1) P).1).compContinuousLinearMap
          (archHermAct (archEmbed F₀ N γ.1.1)) = ωAmb P.1)
    (C : CongCover F₀ N) (I : Fin d → ProdSymIdx F₀ N) (q g : ArchProd F₀ N) :
    frameEvalProdFun ωAmb I (actDom C q g) = frameEvalProdFun ωAmb I (q * g) :=
  frameEvalProdFun_cong_inv hinv I (retElem C q g) (q * g)

/-- Continuity of `q ↦ archHermAct q V` on `ArchProd F₀ N` (`\label{prop:br-kfb-frame}`). -/
theorem continuous_archHermAct_apply (V : ArchHermSpace F₀ N) :
    Continuous (fun q : ArchProd F₀ N ↦ archHermAct q V) := by
  refine Continuous.prodMk (continuous_pi fun w : RealPlace F₀ ↦ ?_)
    (continuous_pi fun w : ComplexPlace F₀ ↦ ?_)
  · refine Continuous.subtype_mk ?_ _
    have hg : Continuous (fun q : ArchProd F₀ N ↦ (q.1 w).1) :=
      continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)
    exact (hg.mul continuous_const).mul hg.star
  · refine Continuous.subtype_mk ?_ _
    have hg : Continuous (fun q : ArchProd F₀ N ↦ (q.2 w).1) :=
      continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd)
    exact (hg.mul continuous_const).mul hg.star

/-- Continuity of `frameEvalProdFun ωAmb I` whenever `ωAmb` is continuous on `archPosConeOpens`
(`\label{prop:br-kfb-frame}`). -/
theorem continuous_frameEvalProdFun {d : ℕ}
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcont : ContinuousOn ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (I : Fin d → ProdSymIdx F₀ N) :
    Continuous (frameEvalProdFun ωAmb I) := by
  have hbase : Continuous (fun q : ArchProd F₀ N ↦
      (archConeAct q (archConeBasepoint F₀ N)).1) :=
    continuous_archHermAct_apply (archConeBasepoint F₀ N).1
  have hω : Continuous (fun q : ArchProd F₀ N ↦
      ωAmb (archConeAct q (archConeBasepoint F₀ N)).1) :=
    hcont.comp_continuous hbase fun q ↦ (archConeAct q (archConeBasepoint F₀ N)).2
  have hv : Continuous (fun q : ArchProd F₀ N ↦
      fun i : Fin d ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) :=
    continuous_pi fun i ↦ (continuous_archHermAct_apply (prodSymElem (I i))).const_smul (2 : ℝ)
  have heval : Continuous (fun p : (ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ) ×
      (Fin d → ArchHermSpace F₀ N) ↦ p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro ⟨α₀, v₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp α₀.cont.continuousAt (ε / 2)
      (half_pos hε)
    have hprod_c : Continuous (fun v : Fin d → ArchHermSpace F₀ N ↦ ∏ i : Fin d, ‖v i‖) := by
      have : ∀ s : Finset (Fin d),
          Continuous (fun v : Fin d → ArchHermSpace F₀ N ↦ ∏ i ∈ s, ‖v i‖) := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty]; exact continuous_const
        | insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (continuous_norm.comp (continuous_apply a)).mul ih
      exact this Finset.univ
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hprod_c.continuousAt 1 zero_lt_one
    let M : ℝ := (∏ i : Fin d, ‖v₀ i‖) + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ∏ i : Fin d, ‖v₀ i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    refine ⟨min (min δ₁ δ₂) (ε / (2 * M)), by positivity, fun ⟨α, v⟩ hp ↦ ?_⟩
    have hα_lt : dist α α₀ < ε / (2 * M) :=
      (le_max_left _ _).trans_lt (hp.trans_le (min_le_right _ _))
    have hv_lt1 : dist v v₀ < δ₁ :=
      (le_max_right _ _).trans_lt (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hv_lt2 : dist v v₀ < δ₂ :=
      (le_max_right _ _).trans_lt (hp.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hprod_le : ∏ i : Fin d, ‖v i‖ ≤ M := by
      have h := hδ₂ hv_lt2
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have h1 : |α v - α₀ v| < ε / 2 := by
      have hsub : α v - α₀ v = (α - α₀) v := rfl
      rw [hsub]
      calc |(α - α₀) v| ≤ ‖α - α₀‖ * ∏ i : Fin d, ‖v i‖ := (α - α₀).le_opNorm v
        _ ≤ ‖α - α₀‖ * M := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
        _ < (ε / (2 * M)) * M := by
            rw [← dist_eq_norm]; exact mul_lt_mul_of_pos_right hα_lt hM_pos
        _ = ε / 2 := by field_simp
    have h2 : |α₀ v - α₀ v₀| < ε / 2 := by
      have h := hδ₁ hv_lt1
      rw [Real.dist_eq] at h; exact h
    rw [Real.dist_eq]
    calc |α v - α₀ v₀| = |(α v - α₀ v) + (α₀ v - α₀ v₀)| := by ring_nf
      _ ≤ |α v - α₀ v| + |α₀ v - α₀ v₀| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  exact heval.comp (hω.prodMk hv)

/-- `L²` membership on `μ.restrict C.fundDom` for any continuous function with polynomial
`archEnv` growth `2 * k + 2 ≤ N` (`\label{lem:br-kfb-memlp}`). -/
theorem memLp_of_poly_bound {k : ℕ} (hkN : 2 * k + 2 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    {f : ArchProd F₀ N → ℝ} (hf_cont : Continuous f)
    {M : ℝ} (_hM : 0 ≤ M) (hbd : ∀ q ∈ C.fundDom, |f q| ≤ M * (1 + archEnv q) ^ k) :
    MemLp f 2 (μ.restrict C.fundDom) := by
  have hfund : MeasurableSet C.fundDom :=
    (BorelSpace.measurable_eq (α := ArchProd F₀ N)) ▸ C.measFund
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2eq : eLpNorm f (2 : ℝ≥0) (μ.restrict C.fundDom) ^ ((2 : ℝ≥0) : ℝ) =
      ∫⁻ q in C.fundDom, (‖f q‖ₑ) ^ ((2 : ℝ≥0) : ℝ) ∂μ :=
    eLpNorm_nnreal_pow_eq_lintegral (by norm_num) hf_cont.aestronglyMeasurable
  change eLpNorm f (2 : ℝ≥0) (μ.restrict C.fundDom) ^ ((2 : ℝ≥0) : ℝ) < ⊤
  rw [h2eq]
  change ∫⁻ q in C.fundDom, (‖f q‖ₑ) ^ (2 : ℝ) ∂μ < ⊤
  have hpt : ∀ q ∈ C.fundDom, (‖f q‖ₑ) ^ (2 : ℝ) ≤ ENNReal.ofReal (M ^ 2) * powArch (2 * k) q :=
    fun q hq ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _),
        powArch_apply, ← ENNReal.ofReal_mul (sq_nonneg M)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |f q| ^ 2 ≤ (M * (1 + archEnv q) ^ k) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hbd q hq) 2
        _ = M ^ 2 * (1 + archEnv q) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  have hmeas_pow : Measurable (powArch (2 * k) : ArchProd F₀ N → ℝ≥0∞) := by
    have hcont_env : Continuous (archEnv : ArchProd F₀ N → ℝ) := by
      have hEq : (archEnv : ArchProd F₀ N → ℝ) = fun x ↦
          (∑ w : RealPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.1 w).1 i j‖ *
            ∑ i' : Fin N, ∑ j' : Fin N, ‖((x.1 w)⁻¹).1 i' j'‖) +
          (∑ w : ComplexPlace F₀, ∑ i : Fin N, ∑ j : Fin N, ‖(x.2 w).1 i j‖ *
            ∑ i' : Fin N, ∑ j' : Fin N, ‖((x.2 w)⁻¹).1 i' j'‖) := funext fun x ↦ by
        rw [archEnv_apply]; congr 1
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [slEnv_def, matNorm_def, matNorm_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [slEnv_def, matNorm_def, matNorm_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
      rw [hEq]; fun_prop
    exact ENNReal.measurable_ofReal.comp
      (((continuous_pow (2 * k)).comp (continuous_const.add hcont_env)).measurable)
  calc ∫⁻ q in C.fundDom, (‖f q‖ₑ) ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ q in C.fundDom, ENNReal.ofReal (M ^ 2) * powArch (2 * k) q ∂μ :=
        setLIntegral_mono' hfund hpt
    _ = ENNReal.ofReal (M ^ 2) * ∫⁻ q in C.fundDom, powArch (2 * k) q ∂μ :=
        lintegral_const_mul _ hmeas_pow
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (moment_cong_fund_pow hkN μ C)

/-- `L²` membership of `frameEvalProdFun ωAmb I` on `μ.restrict C.fundDom` under polynomial
Cartan-frame growth `2 * k + 2 ≤ N` (`\label{prop:br-kfb-frame}`). -/
theorem memLp_frameEvalProdFun {d k : ℕ} (hkN : 2 * k + 2 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hcont : ContinuousOn ωAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ q ∈ C.fundDom,
      ‖(ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap (archHermAct q)‖ ≤
        M * (1 + archEnv q) ^ k)
    (I : Fin d → ProdSymIdx F₀ N) :
    MemLp (frameEvalProdFun ωAmb I) 2 (μ.restrict C.fundDom) := by
  let B : ℝ := ∏ i : Fin d, ‖(2 : ℝ) • prodSymElem (I i)‖
  have hB : 0 ≤ B := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  refine memLp_of_poly_bound hkN μ C (continuous_frameEvalProdFun hcont I) (mul_nonneg hM hB)
    fun q hq ↦ ?_
  have heq : frameEvalProdFun ωAmb I q =
      (ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap (archHermAct q)
        (fun i ↦ (2 : ℝ) • prodSymElem (I i)) := by
    change ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
        (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) =
      ωAmb (archConeAct q (archConeBasepoint F₀ N)).1
        (fun i ↦ archHermAct q ((2 : ℝ) • prodSymElem (I i)))
    congr 1; funext i; exact (map_smul (archHermAct q) (2 : ℝ) (prodSymElem (I i))).symm
  rw [heq]
  have h1 := ((ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap
    (archHermAct q)).le_opNorm (fun i ↦ (2 : ℝ) • prodSymElem (I i))
  calc |(ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap (archHermAct q)
          (fun i ↦ (2 : ℝ) • prodSymElem (I i))|
      ≤ ‖(ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap
            (archHermAct q)‖ * B := h1
    _ ≤ (M * (1 + archEnv q) ^ k) * B := mul_le_mul_of_nonneg_right (hbd q hq) hB
    _ = M * B * (1 + archEnv q) ^ k := by ring

/-- `L²` product form `frameEvalProd` associated to a continuous `d`-form with polynomial frame
growth (`\label{def:br-kfb-frame}`). -/
@[expose]
def frameEvalProd {d : ℕ}
    [MeasurableSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) (C : CongCover F₀ N)
    (ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (hmem : ∀ I : Fin d → ProdSymIdx F₀ N,
      MemLp (frameEvalProdFun ωAmb I) 2 (μ.restrict C.fundDom)) :
    ProdFormSpace F₀ N (Lp ℝ 2 (μ.restrict C.fundDom)) d :=
  WithLp.toLp 2 fun I ↦ (hmem I).toLp (frameEvalProdFun ωAmb I)

private theorem archHermAct_unitary_prodSymElem (k : ArchProd F₀ N) (hk : IsUnitaryArch k)
    (α : ProdSymIdx F₀ N) :
    archHermAct k (prodSymElem α) =
      ∑ β : ProdSymIdx F₀ N, conjMatProd k hk α β • prodSymElem β := by
  classical
  have hmat : ∀ {𝕜 : Type} [RCLike 𝕜] (kw : Matrix.SpecialLinearGroup (Fin N) 𝕜)
      (hkw : kw.1ᴴ * kw.1 = 1) (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
      kw.1 * (symBasis 𝕜 N a).val * kw.1ᴴ =
        ∑ b : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          conjMat kw hkw a b • (symBasis 𝕜 N b).val := fun {𝕜} _ kw hkw a ↦ by
    have hrepr : conjSym kw hkw (symBasis 𝕜 N a) =
        ∑ b, inner ℝ (symBasis 𝕜 N b) (conjSym kw hkw (symBasis 𝕜 N a)) • symBasis 𝕜 N b :=
      ((symBasis 𝕜 N).sum_repr' (conjSym kw hkw (symBasis 𝕜 N a))).symm
    have hsum_val : ∀ (s : Finset (Fin (Module.finrank ℝ (SymLie 𝕜 N))))
        (F : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → SymLie 𝕜 N),
        (∑ b ∈ s, F b).val = ∑ b ∈ s, (F b).val := fun s F ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, SymLie.val_add, ih]
    have hval := congrArg SymLie.val hrepr
    rw [conjSym_val, hsum_val] at hval
    rw [hval]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [SymLie.val_smul, real_inner_comm, ← conj_mat_def,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hact1 : ∀ (X : ArchHermSpace F₀ N) (v : RealPlace F₀),
      ((archHermAct k X).1 v).1 = (k.1 v).1 * (X.1 v).1 * (k.1 v).1ᴴ := fun _ _ ↦ rfl
  have hact2 : ∀ (X : ArchHermSpace F₀ N) (v : ComplexPlace F₀),
      ((archHermAct k X).2 v).1 = (k.2 v).1 * (X.2 v).1 * (k.2 v).1ᴴ := fun _ _ ↦ rfl
  have hpe11 : ∀ (w v : RealPlace F₀) (a : Fin (Module.finrank ℝ (SymLie ℝ N))),
      (prodSymElem (F₀ := F₀) (N := N) (Sum.inl (w, a))).1 v =
        @ite _ (v = w) (Classical.propDecidable _) ⟨(symBasis ℝ N a).val, (symBasis ℝ N a).herm⟩
          0 := fun _ _ _ ↦ rfl
  have hpe12 : ∀ (w : RealPlace F₀) (v : ComplexPlace F₀) (a : Fin (Module.finrank ℝ (SymLie ℝ N))),
      (prodSymElem (F₀ := F₀) (N := N) (Sum.inl (w, a))).2 v = 0 := fun _ _ _ ↦ rfl
  have hpe21 : ∀ (w : ComplexPlace F₀) (v : RealPlace F₀) (a : Fin (Module.finrank ℝ (SymLie ℂ N))),
      (prodSymElem (F₀ := F₀) (N := N) (Sum.inr (w, a))).1 v = 0 := fun _ _ _ ↦ rfl
  have hpe22 : ∀ (w v : ComplexPlace F₀) (a : Fin (Module.finrank ℝ (SymLie ℂ N))),
      (prodSymElem (F₀ := F₀) (N := N) (Sum.inr (w, a))).2 v =
        @ite _ (v = w) (Classical.propDecidable _) ⟨(symBasis ℂ N a).val, (symBasis ℂ N a).herm⟩
          0 := fun _ _ _ ↦ rfl
  rcases α with ⟨w, a⟩ | ⟨w, a⟩
  · refine Prod.ext (funext fun v ↦ Subtype.ext ?_) (funext fun v ↦ Subtype.ext ?_)
    · rw [Prod.fst_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hC0 : ∑ w' : ComplexPlace F₀, ∑ b,
          ((conjMatProd k hk (Sum.inl (w, a)) (Sum.inr (w', b)) •
            prodSymElem (Sum.inr (w', b))).1 v).1 = 0 := by simp
      rw [hC0, add_zero]
      by_cases hvw : v = w
      · subst hvw
        rw [Finset.sum_eq_single v]
        · have hL : ((archHermAct k (prodSymElem (Sum.inl (v, a)))).1 v).1 =
              (k.1 v).1 * (symBasis ℝ N a).val * (k.1 v).1ᴴ := by simp [hact1, hpe11]
          rw [hL]
          simp only [conjMatProd_inl_inl, Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul, hpe11,
            ↓reduceIte]
          exact hmat (k.1 v) (hk.1 v) a
        · intro w' _ hne; refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hL : ((archHermAct k (prodSymElem (Sum.inl (w, a)))).1 v).1 = 0 := by
          simp [hact1, hpe11, hvw]
        rw [hL]; symm
        refine Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases h1 : v = w'
        · subst h1; simp [Ne.symm hvw]
        · simp only [Prod.smul_fst, Pi.smul_apply, hpe11, h1, ↓reduceIte, smul_zero,
            ZeroMemClass.coe_zero]
    · rw [Prod.snd_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL : ((archHermAct k (prodSymElem (Sum.inl (w, a)))).2 v).1 = 0 := by
        simp [hact2, hpe12]
      rw [hL]; symm
      rw [Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun b _ ↦ by
            simp only [Prod.smul_snd, Pi.smul_apply, hpe12, smul_zero, ZeroMemClass.coe_zero],
          Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp, add_zero]
  · refine Prod.ext (funext fun v ↦ Subtype.ext ?_) (funext fun v ↦ Subtype.ext ?_)
    · rw [Prod.fst_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hL : ((archHermAct k (prodSymElem (Sum.inr (w, a)))).1 v).1 = 0 := by
        simp [hact1, hpe21]
      rw [hL]; symm
      rw [Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp,
          Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun b _ ↦ by
            simp only [Prod.smul_fst, Pi.smul_apply, hpe21, smul_zero, ZeroMemClass.coe_zero],
          add_zero]
    · rw [Prod.snd_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hR0 : ∑ w' : RealPlace F₀, ∑ b,
          ((conjMatProd k hk (Sum.inr (w, a)) (Sum.inl (w', b)) •
            prodSymElem (Sum.inl (w', b))).2 v).1 = 0 := by simp
      rw [hR0, zero_add]
      by_cases hvw : v = w
      · subst hvw
        rw [Finset.sum_eq_single v]
        · have hL : ((archHermAct k (prodSymElem (Sum.inr (v, a)))).2 v).1 =
              (k.2 v).1 * (symBasis ℂ N a).val * (k.2 v).1ᴴ := by simp [hact2, hpe22]
          rw [hL]
          simp only [conjMatProd_inr_inr, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, hpe22,
            ↓reduceIte]
          exact hmat (k.2 v) (hk.2 v) a
        · intro w' _ hne; refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hL : ((archHermAct k (prodSymElem (Sum.inr (w, a)))).2 v).1 = 0 := by
          simp [hact2, hpe22, hvw]
        rw [hL]; symm
        refine Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases h1 : v = w'
        · subst h1; simp [Ne.symm hvw]
        · simp only [Prod.smul_snd, Pi.smul_apply, hpe22, h1, ↓reduceIte, smul_zero,
            ZeroMemClass.coe_zero]

/-- `frameEvalProd` lands inside the alternating `K_∞`-equivariant submodule `prodFormSub`
(`\label{prop:br-kfb-frame}`). -/
theorem frameEvalProd_mem (hN : 5 ≤ N) {d : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hinv : ∀ (γ : congElem F₀ N) (P : ArchPosCone F₀ N),
      (ωAmb (archConeAct (archEmbed F₀ N γ.1.1) P).1).compContinuousLinearMap
          (archHermAct (archEmbed F₀ N γ.1.1)) = ωAmb P.1)
    (hmem : ∀ I : Fin d → ProdSymIdx F₀ N,
      MemLp (frameEvalProdFun ωAmb I) 2 (μ.restrict C.fundDom)) :
    frameEvalProd μ C ωAmb hmem ∈ prodFormSub (fundKoopman hN μ C) d := by
  let ν := μ.restrict C.fundDom
  refine ⟨fun σ I ↦ ?_, fun k hk I ↦ ?_⟩
  · refine Lp.ext_iff.mpr ?_
    filter_upwards [(hmem (I ∘ σ)).coeFn_toLp, (hmem I).coeFn_toLp,
      Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℝ) ((hmem I).toLp (frameEvalProdFun ωAmb I))]
      with q h1 h2 hsm
    change ((hmem (I ∘ σ)).toLp (frameEvalProdFun ωAmb (I ∘ σ))) q =
      ((((Equiv.Perm.sign σ : ℤ) : ℝ) • (hmem I).toLp (frameEvalProdFun ωAmb I)) : Lp ℝ 2 ν) q
    rw [h1, hsm, Pi.smul_apply, h2, smul_eq_mul]
    unfold frameEvalProdFun
    have hperm := (ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).map_perm
      (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) σ
    simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, Function.comp_def, Units.smul_def,
      zsmul_eq_mul] using hperm
  · refine Lp.ext_iff.mpr ?_
    have hcomp : ((fundKoopman hN μ C k ((hmem I).toLp (frameEvalProdFun ωAmb I)) :
        ArchProd F₀ N → ℝ)) =ᵐ[ν] fun q ↦ frameEvalProdFun ωAmb I (actDom C q k) := by
      refine (Lp.coeFn_compMeasurePreserving _ (pres_actDom hN μ C k)).trans ?_
      exact (pres_actDom hN μ C k).quasiMeasurePreserving.ae_eq_comp (hmem I).coeFn_toLp
    have hsum_ae : ∀ (s : Finset (Fin d → ProdSymIdx F₀ N)),
        ((∑ J ∈ s, (∏ r : Fin d, conjMatProd k hk (I r) (J r)) •
            (hmem J).toLp (frameEvalProdFun ωAmb J) : Lp ℝ 2 ν) : ArchProd F₀ N → ℝ) =ᵐ[ν]
          fun q ↦ ∑ J ∈ s, (∏ r : Fin d, conjMatProd k hk (I r) (J r)) *
            frameEvalProdFun ωAmb J q := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero ℝ 2 ν
      | insert J s hJ ih =>
          simp only [Finset.sum_insert hJ]
          filter_upwards [Lp.coeFn_add
              ((∏ r : Fin d, conjMatProd k hk (I r) (J r)) •
                (hmem J).toLp (frameEvalProdFun ωAmb J))
              (∑ J' ∈ s, (∏ r : Fin d, conjMatProd k hk (I r) (J' r)) •
                (hmem J').toLp (frameEvalProdFun ωAmb J')),
            Lp.coeFn_smul (∏ r : Fin d, conjMatProd k hk (I r) (J r))
              ((hmem J).toLp (frameEvalProdFun ωAmb J)),
            (hmem J).coeFn_toLp, ih]
            with q ha hs hJq hih
          rw [ha, Pi.add_apply, hs, Pi.smul_apply, hJq, hih, smul_eq_mul]
    filter_upwards [hcomp, hsum_ae Finset.univ] with q hq1 hq2
    change (fundKoopman hN μ C k ((hmem I).toLp (frameEvalProdFun ωAmb I))) q =
      ((∑ J : Fin d → ProdSymIdx F₀ N,
        (∏ r : Fin d, conjMatProd k hk (I r) (J r)) •
          (hmem J).toLp (frameEvalProdFun ωAmb J) : Lp ℝ 2 ν) : ArchProd F₀ N → ℝ) q
    rw [hq1, hq2, frameEvalProdFun_actDom hinv C I q k]
    unfold frameEvalProdFun
    have hk_stab : archConeAct k (archConeBasepoint F₀ N) = archConeBasepoint F₀ N :=
      (archConeAct_basepoint_eq_iff k).mpr
        ⟨fun w ↦ Matrix.mem_unitaryGroup_iff'.mpr (hk.1 w),
         fun w ↦ Matrix.mem_unitaryGroup_iff'.mpr (hk.2 w)⟩
    rw [archConeAct_mul, hk_stab]
    have hvec : (fun i : Fin d ↦ (2 : ℝ) • archHermAct (q * k) (prodSymElem (I i))) =
        fun i : Fin d ↦ ∑ β : ProdSymIdx F₀ N,
          conjMatProd k hk (I i) β • ((2 : ℝ) • archHermAct q (prodSymElem β)) := funext fun i ↦ by
      rw [archHermAct_mul, archHermAct_unitary_prodSymElem k hk (I i), map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [map_smul, smul_comm]
    rw [hvec]
    have hml := (ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).toMultilinearMap.map_sum_finset
      (fun i β ↦ conjMatProd k hk (I i) β • ((2 : ℝ) • archHermAct q (prodSymElem β)))
      (fun _ ↦ Finset.univ)
    change (ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).toMultilinearMap
        (fun i ↦ ∑ β ∈ Finset.univ, _) = _
    rw [hml]
    have hpi : Fintype.piFinset (fun _ : Fin d ↦ (Finset.univ : Finset (ProdSymIdx F₀ N))) =
        Finset.univ := by ext J; simp
    rw [hpi]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    exact (ωAmb (archConeAct q (archConeBasepoint F₀ N)).1).map_smul_univ _ _

/-- **Equivariant Lift–Pullback Identity**: for `congElem`-invariant `ωAmb`, evaluating
`liftProdFormAmb hN (fundKoopman) d (frameEvalProd ωAmb) P.1 v` at a.e. `q ∈ C.fundDom` equals
`ωAmb (archConeAct q (piNorm hN P)).1 (fun i ↦ archHermAct q (fderiv ℝ piNormAmb P.1 (v i)))`
(`\label{thm:br-kfb-lift}`). -/
theorem liftProdFormAmb_frameEvalProd_ae (hN : 5 ≤ N) {d : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    {ωAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ}
    (hinv : ∀ (γ : congElem F₀ N) (P : ArchPosCone F₀ N),
      (ωAmb (archConeAct (archEmbed F₀ N γ.1.1) P).1).compContinuousLinearMap
          (archHermAct (archEmbed F₀ N γ.1.1)) = ωAmb P.1)
    (hmem : ∀ I : Fin d → ProdSymIdx F₀ N, MemLp (frameEvalProdFun ωAmb I) 2 (μ.restrict C.fundDom))
    (P : ArchPosCone F₀ N) (v : Fin d → ArchHermSpace F₀ N) :
    ((liftProdFormAmb (by omega) (fundKoopman hN μ C) d (frameEvalProd μ C ωAmb hmem) P.1 v :
        Lp ℝ 2 (μ.restrict C.fundDom)) : ArchProd F₀ N → ℝ) =ᵐ[μ.restrict C.fundDom]
      fun q ↦ ωAmb (archConeAct q (piNorm (by omega) P)).1
        (fun i ↦ archHermAct q (fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 (v i))) := by
  let ν := μ.restrict C.fundDom
  let ρK := fundKoopman hN μ C
  let gP := projSL (by omega : 1 ≤ N) P
  rw [liftProdFormAmb_apply (by omega) (frameEvalProd_mem hN μ C hinv hmem) P v, map_sum]
  have hsum_ae : ∀ (s : Finset (Fin d → ProdSymIdx F₀ N)),
      ((∑ I ∈ s, ρK gP ((∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) •
          (hmem I).toLp (frameEvalProdFun ωAmb I)) : Lp ℝ 2 ν) : ArchProd F₀ N → ℝ) =ᵐ[ν]
        fun q ↦ ∑ I ∈ s, (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) *
          frameEvalProdFun ωAmb I (q * gP) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℝ 2 ν
    | insert I s hI ih =>
        rw [Finset.sum_insert hI, map_smul]
        simp_rw [Finset.sum_insert hI]
        have hcomp : ((ρK gP ((hmem I).toLp (frameEvalProdFun ωAmb I)) :
            ArchProd F₀ N → ℝ)) =ᵐ[ν] fun q ↦ frameEvalProdFun ωAmb I (q * gP) := by
          refine (Lp.coeFn_compMeasurePreserving _ (pres_actDom hN μ C gP)).trans ?_
          filter_upwards [(pres_actDom hN μ C gP).quasiMeasurePreserving.ae_eq_comp
            (hmem I).coeFn_toLp] with q hq
          rw [hq]; simp only [Function.comp_apply]
          exact frameEvalProdFun_actDom hinv C I q gP
        filter_upwards [Lp.coeFn_add
            ((∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) •
              ρK gP ((hmem I).toLp (frameEvalProdFun ωAmb I)))
            (∑ I' ∈ s, ρK gP ((∏ i : Fin d, cartanCoordCLM (I' i) P.1 (v i)) •
              (hmem I').toLp (frameEvalProdFun ωAmb I'))),
          Lp.coeFn_smul (∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i))
            (ρK gP ((hmem I).toLp (frameEvalProdFun ωAmb I))),
          hcomp, ih] with q ha hs hc hih
        rw [ha, Pi.add_apply, hs, Pi.smul_apply, hc, hih, smul_eq_mul]
  filter_upwards [hsum_ae Finset.univ] with q hq
  change ((∑ I : Fin d → ProdSymIdx F₀ N,
    ρK gP ((∏ i : Fin d, cartanCoordCLM (I i) P.1 (v i)) •
      (hmem I).toLp (frameEvalProdFun ωAmb I)) : Lp ℝ 2 ν) : ArchProd F₀ N → ℝ) q = _
  rw [hq]
  have hbase : archConeAct (q * gP) (archConeBasepoint F₀ N) =
      archConeAct q (piNorm (by omega) P) := by
    rw [archConeAct_mul, archConeAct_projSL_basepoint]
  have hml := (ωAmb (archConeAct q (piNorm (by omega) P)).1).toMultilinearMap.map_sum_finset
    (fun i α ↦ cartanCoordCLM α P.1 (v i) •
      ((2 : ℝ) • archHermAct (q * gP) (prodSymElem α))) (fun _ ↦ Finset.univ)
  have hpi : Fintype.piFinset (fun _ : Fin d ↦ (Finset.univ : Finset (ProdSymIdx F₀ N))) =
      Finset.univ := by ext I; simp
  rw [hpi] at hml
  have harg : (fun i : Fin d ↦ archHermAct q (fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 (v i))) =
      fun i : Fin d ↦ ∑ α : ProdSymIdx F₀ N,
        cartanCoordCLM α P.1 (v i) • ((2 : ℝ) • archHermAct (q * gP) (prodSymElem α)) :=
    funext fun i ↦ by
      rw [fderiv_piNormAmb_eq_sum (by omega) P (v i), map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_smul, map_smul, archHermAct_mul]
  rw [harg]
  change _ = (ωAmb (archConeAct q (piNorm (by omega) P)).1).toMultilinearMap _
  rw [hml]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsm := (ωAmb (archConeAct q (piNorm (by omega) P)).1).map_smul_univ
    (fun i ↦ cartanCoordCLM (I i) P.1 (v i))
    (fun i ↦ (2 : ℝ) • archHermAct (q * gP) (prodSymElem (I i)))
  unfold frameEvalProdFun
  rw [hbase]
  exact hsm.symm

end FrameEval

/-! ### 2. Bochner–FTC Criterion and Alternating Cancellation -/

section BochnerCriterion

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- **Bochner–FTC Infinitesimal Differentiation Criterion**: for a continuous 1-parameter subgroup
`γ : ℝ → ArchProd F₀ N` and `congElem`-invariant `L²` representatives `uFun, vFun` (`vFun`
continuous) satisfying pointwise `d/ds uFun(q * γ(s)) = vFun(q * γ(t))`, the Koopman curve
`t ↦ fundKoopman (γ t) u` is differentiable at `0` with derivative `v`
(`\label{lem:br-kfb-ftc}`). -/
theorem hasDerivAt_fundKoopman_of_curve_deriv (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    {γ : ℝ → ArchProd F₀ N} (hγ_cont : Continuous γ) (hγ0 : γ 0 = 1)
    (_hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    {uFun vFun : ArchProd F₀ N → ℝ}
    (hu_inv : ∀ (δ : congElem F₀ N) (x : ArchProd F₀ N), uFun (congEmbed F₀ N δ * x) = uFun x)
    (hv_inv : ∀ (δ : congElem F₀ N) (x : ArchProd F₀ N), vFun (congEmbed F₀ N δ * x) = vFun x)
    (hv_cont : Continuous vFun)
    (hu : MemLp uFun 2 (μ.restrict C.fundDom)) (hv : MemLp vFun 2 (μ.restrict C.fundDom))
    (hpt : ∀ (q : ArchProd F₀ N) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ uFun (q * γ s)) (vFun (q * γ t)) t) :
    HasDerivAt (fun t : ℝ ↦
        fundKoopman (by omega) μ C (γ t) (hu.toLp uFun))
      (hv.toLp vFun) 0 := by
  let hN5 : 5 ≤ N := by omega
  let ν := μ.restrict C.fundDom
  let ρK := fundKoopman hN5 μ C
  let u : Lp ℝ 2 ν := hu.toLp uFun
  let v : Lp ℝ 2 ν := hv.toLp vFun
  have hsc := cont_fundKoopman hN μ C
  have hF_cont : Continuous (fun s : ℝ ↦ ρK (γ s) v) :=
    hsc.continuous_comp hγ_cont continuous_const
  have _ : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact haar_cong_fund hN μ C⟩
  have h_ftc : ∀ t : ℝ, ρK (γ t) u - u = ∫ s in (0 : ℝ)..t, ρK (γ s) v := fun t ↦ by
    refine ext_inner_left ℝ fun ψ ↦ ?_
    have hcomm := (innerSL ℝ ψ).intervalIntegral_comp_comm
      (hF_cont.intervalIntegrable (μ := volume) 0 t)
    change inner ℝ ψ (ρK (γ t) u - u) = (innerSL ℝ ψ) (∫ s in (0 : ℝ)..t, ρK (γ s) v)
    rw [← hcomm]
    have hinner_s : ∀ s : ℝ,
        inner ℝ ψ (ρK (γ s) v) = ∫ q, ψ q * vFun (q * γ s) ∂ν := fun s ↦ by
      rw [L2.inner_def]
      have hcomp : ((ρK (γ s) v : ArchProd F₀ N → ℝ)) =ᵐ[ν] fun q ↦ vFun (q * γ s) := by
        refine (Lp.coeFn_compMeasurePreserving v (pres_actDom hN5 μ C (γ s))).trans ?_
        filter_upwards [(pres_actDom hN5 μ C (γ s)).quasiMeasurePreserving.ae_eq_comp
          hv.coeFn_toLp] with q hq
        rw [hq]
        exact hv_inv (retElem C q (γ s)) (q * γ s)
      refine integral_congr_ae ?_
      filter_upwards [hcomp] with q hq
      rw [hq, RCLike.inner_apply, conj_trivial, mul_comm]
    have hinner_lhs : inner ℝ ψ (ρK (γ t) u - u) =
        ∫ q, ψ q * (uFun (q * γ t) - uFun (q * γ 0)) ∂ν := by
      rw [L2.inner_def]
      have hcomp : ((ρK (γ t) u : ArchProd F₀ N → ℝ)) =ᵐ[ν] fun q ↦ uFun (q * γ t) := by
        refine (Lp.coeFn_compMeasurePreserving u (pres_actDom hN5 μ C (γ t))).trans ?_
        filter_upwards [(pres_actDom hN5 μ C (γ t)).quasiMeasurePreserving.ae_eq_comp
          hu.coeFn_toLp] with q hq
        rw [hq]
        exact hu_inv (retElem C q (γ t)) (q * γ t)
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ρK (γ t) u) u, hcomp, hu.coeFn_toLp] with q hsub hqt hq0
      rw [hsub, Pi.sub_apply, hqt, hq0, hγ0, mul_one, RCLike.inner_apply, conj_trivial, mul_comm]
    have hswap_Ioc : ∀ a b : ℝ, a ≤ b →
        ∫ s in Set.Ioc a b, (∫ q, ψ q * vFun (q * γ s) ∂ν) =
          ∫ q, (∫ s in Set.Ioc a b, ψ q * vFun (q * γ s)) ∂ν := fun a b hab ↦ by
      let μI : Measure ℝ := volume.restrict (Set.Ioc a b)
      have _ : IsFiniteMeasure μI := ⟨by simp [μI]⟩
      have hψ_sq : Integrable (fun q ↦ (ψ q) ^ 2) ν := (Lp.memLp ψ).integrable_sq
      have hv_sq : Integrable (fun q ↦ (vFun q) ^ 2) ν := hv.integrable_sq
      have hprod_int : Integrable
          (Function.uncurry fun s q ↦ ψ q * vFun (q * γ s)) (μI.prod ν) := by
        rw [MeasureTheory.integrable_prod_iff]
        · refine ⟨.of_forall fun s ↦ ?_, ?_⟩
          · have hv_s : MemLp (fun q ↦ vFun (q * γ s)) 2 ν := by
              have hfeq : (fun q ↦ vFun (q * γ s)) = vFun ∘ fun q ↦ actDom C q (γ s) :=
                funext fun q ↦ (hv_inv (retElem C q (γ s)) (q * γ s)).symm
              rw [hfeq]
              exact hv.comp_measurePreserving (pres_actDom hN5 μ C (γ s))
            exact (Lp.memLp ψ).integrable_mul hv_s
          · have hbd_s : ∀ s : ℝ, ∫ q, ‖ψ q * vFun (q * γ s)‖ ∂ν ≤
                (∫ q, (ψ q) ^ 2 ∂ν) + (∫ q, (vFun q) ^ 2 ∂ν) := fun s ↦ by
              have hv_s : MemLp (fun q ↦ vFun (q * γ s)) 2 ν := by
                have hfeq : (fun q ↦ vFun (q * γ s)) = vFun ∘ fun q ↦ actDom C q (γ s) :=
                  funext fun q ↦ (hv_inv (retElem C q (γ s)) (q * γ s)).symm
                rw [hfeq]
                exact hv.comp_measurePreserving (pres_actDom hN5 μ C (γ s))
              have hv_sq_int : Integrable (fun q ↦ (vFun (q * γ s)) ^ 2) ν := hv_s.integrable_sq
              have hv_sq_eq : ∫ q, (vFun (q * γ s)) ^ 2 ∂ν = ∫ q, (vFun q) ^ 2 ∂ν := by
                have hmp := pres_actDom hN5 μ C (γ s)
                have hfeq : (fun q ↦ (vFun (q * γ s)) ^ 2) =
                    (fun y ↦ (vFun y) ^ 2) ∘ (fun q ↦ actDom C q (γ s)) := funext fun q ↦ by
                  change (vFun (q * γ s)) ^ 2 =
                    (vFun (congEmbed F₀ N (retElem C q (γ s)) * (q * γ s))) ^ 2
                  rw [hv_inv]
                rw [hfeq]
                have hv_sq' : AEStronglyMeasurable (fun y ↦ (vFun y) ^ 2)
                    (Measure.map (fun q ↦ actDom C q (γ s)) (μ.restrict C.fundDom)) := by
                  rw [hmp.map_eq]; exact hv_sq.aestronglyMeasurable
                have hmap := integral_map hmp.measurable.aemeasurable hv_sq'
                rw [hmp.map_eq] at hmap
                exact hmap.symm
              calc ∫ q, ‖ψ q * vFun (q * γ s)‖ ∂ν
                  ≤ ∫ q, ((ψ q) ^ 2 + (vFun (q * γ s)) ^ 2) ∂ν := by
                    refine integral_mono (((Lp.memLp ψ).integrable_mul hv_s).norm)
                      (hψ_sq.add hv_sq_int) fun q ↦ ?_
                    rw [Real.norm_eq_abs, abs_mul]
                    nlinarith [sq_nonneg (|ψ q| - |vFun (q * γ s)|), sq_abs (ψ q),
                      sq_abs (vFun (q * γ s))]
                _ = (∫ q, (ψ q) ^ 2 ∂ν) + (∫ q, (vFun q) ^ 2 ∂ν) := by
                    rw [integral_add hψ_sq hv_sq_int, hv_sq_eq]
            have hmeas_int : AEStronglyMeasurable
                (fun s ↦ ∫ q, ‖ψ q * vFun (q * γ s)‖ ∂ν) μI := by
              have hm : Measurable (fun p : ℝ × ArchProd F₀ N ↦ ‖ψ p.2 * vFun (p.2 * γ p.1)‖) :=
                (((Lp.stronglyMeasurable ψ).measurable.comp measurable_snd).mul
                  (hv_cont.comp (continuous_snd.mul (hγ_cont.comp continuous_fst))).measurable).norm
              exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
            exact (integrable_const ((∫ q, (ψ q) ^ 2 ∂ν) + (∫ q, (vFun q) ^ 2 ∂ν))).mono'
              hmeas_int (.of_forall fun s ↦ by
                rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
                exact hbd_s s)
        · have hm : Measurable (fun p : ℝ × ArchProd F₀ N ↦ ψ p.2 * vFun (p.2 * γ p.1)) :=
            ((Lp.stronglyMeasurable ψ).measurable.comp measurable_snd).mul
              (hv_cont.comp (continuous_snd.mul (hγ_cont.comp continuous_fst))).measurable
          exact hm.aestronglyMeasurable
      exact MeasureTheory.integral_integral_swap hprod_int
    have hswap : ∫ s in (0 : ℝ)..t, (∫ q, ψ q * vFun (q * γ s) ∂ν) =
        ∫ q, (∫ s in (0 : ℝ)..t, ψ q * vFun (q * γ s)) ∂ν := by
      rcases le_total 0 t with ht | ht
      · simp_rw [intervalIntegral.integral_of_le ht]
        exact hswap_Ioc 0 t ht
      · simp_rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_of_le ht,
          integral_neg]
        rw [hswap_Ioc t 0 ht]
    rw [hinner_lhs]
    change _ = ∫ s in (0 : ℝ)..t, inner ℝ ψ (ρK (γ s) v)
    simp_rw [hinner_s]
    rw [hswap]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hcont_q : Continuous (fun s : ℝ ↦ vFun (q * γ s)) :=
      hv_cont.comp (continuous_const.mul hγ_cont)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hpt q s)
      (hcont_q.intervalIntegrable 0 t)).symm
  have hfun : (fun t : ℝ ↦ ρK (γ t) u) =
      fun t ↦ u + ∫ s in (0 : ℝ)..t, ρK (γ s) v := funext fun t ↦ by
    rw [← h_ftc t]; abel
  rw [hfun]
  have hder := intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 0)
    (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt
  have hres := (hasDerivAt_const (0 : ℝ) u).add hder
  rw [zero_add, hγ0, rep_one_apply] at hres
  exact hres

/-- Pairwise cancellation of symmetric frame-variation terms in an alternating `d`-form
(`\label{lem:br-kfb-cancel}`). -/
theorem alt_sym_variation_sum_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (α : E [⋀^Fin d]→L[ℝ] ℝ) (u : Fin (d + 1) → E)
    (W : Fin (d + 1) → Fin (d + 1) → E) (hW : ∀ a b, W a b = W b a) :
    ∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) *
      ∑ j : Fin d, α (Function.update (u ∘ r.succAbove) j (W r (r.succAbove j))) = 0 := by
  classical
  rcases d with _ | d'
  · simp
  let d := d' + 1
  have hd_pos : 0 < d := Nat.succ_pos d'
  have hadj : ∀ (w : Fin d → E) (k : ℕ) (hk : k + 1 < d),
      α (Function.update (Function.update w ⟨k, by omega⟩ (w ⟨k + 1, hk⟩))
          ⟨k + 1, hk⟩ (w ⟨k, by omega⟩)) = -α w := fun w k hk ↦ by
    let i₁ : Fin d := ⟨k, by omega⟩
    let i₂ : Fin d := ⟨k + 1, hk⟩
    have hne : i₁ ≠ i₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i₁, i₂] at this; omega
    have hcomp : Function.update (Function.update w i₁ (w i₂)) i₂ (w i₁) =
        w ∘ Equiv.swap i₁ i₂ := by
      ext m
      by_cases h1 : m = i₂
      · subst h1; simp
      · rw [Function.update_of_ne h1]
        by_cases h2 : m = i₁
        · subst h2; simp
        · rw [Function.update_of_ne h2]; simp [Equiv.swap_apply_of_ne_of_ne h2 h1]
    rw [hcomp]
    have hp := α.map_perm w (Equiv.swap i₁ i₂)
    rw [Equiv.Perm.sign_swap hne] at hp
    change α (w ∘ Equiv.swap i₁ i₂) = (-1 : ℤ) • α w at hp
    rw [neg_one_zsmul] at hp
    exact hp
  have hmove_nat : ∀ (n : ℕ) (hn : n < d) (v : Fin d → E) (z : E),
      α (Function.update v ⟨n, hn⟩ z) =
        ((-1 : ℝ) ^ n) * α (fun k : Fin d ↦
          if k.1 = 0 then z
          else if k.1 ≤ n then v ⟨k.1 - 1, by omega⟩
          else v k) := by
    intro n
    induction n with
    | zero =>
        intro hn v z
        rw [pow_zero, one_mul]
        congr 1; ext k
        by_cases hk0 : k.1 = 0
        · have hk : k = ⟨0, hn⟩ := Fin.ext hk0
          subst hk; simp
        · have hk : k ≠ ⟨0, hn⟩ := fun h ↦ hk0 (congrArg Fin.val h)
          rw [Function.update_of_ne hk]; simp [hk0]
    | succ n ih =>
        intro hn v z
        let w : Fin d → E := Function.update v ⟨n + 1, hn⟩ z
        have hstep := hadj w n hn
        have hw1 : w ⟨n + 1, hn⟩ = z := Function.update_self _ _ _
        have hw0 : w ⟨n, by omega⟩ = v ⟨n, by omega⟩ :=
          Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _ _
        let v' : Fin d → E := Function.update v ⟨n + 1, hn⟩ (v ⟨n, by omega⟩)
        have hsw : Function.update (Function.update w ⟨n, by omega⟩ (w ⟨n + 1, hn⟩))
            ⟨n + 1, hn⟩ (w ⟨n, by omega⟩) = Function.update v' ⟨n, by omega⟩ z := by
          ext k
          rw [hw1, hw0]
          by_cases hk1 : k = ⟨n + 1, hn⟩
          · subst hk1
            have hne : (⟨n + 1, hn⟩ : Fin d) ≠ ⟨n, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_self, Function.update_of_ne hne]; simp [v']
          · rw [Function.update_of_ne hk1]
            by_cases hk0 : k = ⟨n, by omega⟩
            · subst hk0; simp
            · rw [Function.update_of_ne hk0, Function.update_of_ne hk0]
              simp [w, v', hk1]
        rw [hsw] at hstep
        have hih := ih (by omega) v' z
        have heq : (fun k : Fin d ↦ if k.1 = 0 then z
              else if k.1 ≤ n then v' ⟨k.1 - 1, by omega⟩ else v' k) =
            fun k : Fin d ↦ if k.1 = 0 then z
              else if k.1 ≤ n + 1 then v ⟨k.1 - 1, by omega⟩ else v k := by
          ext k
          by_cases hk0 : k.1 = 0
          · simp [hk0]
          · simp only [hk0, ↓reduceIte]
            by_cases hkn : k.1 ≤ n
            · have hkn1 : k.1 ≤ n + 1 := by omega
              have hne : (⟨k.1 - 1, by omega⟩ : Fin d) ≠ ⟨n + 1, hn⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [hkn, hkn1, v', hne]
            · by_cases hkn1 : k.1 ≤ n + 1
              · have hk_eq : k = ⟨n + 1, hn⟩ := Fin.ext (by dsimp; omega)
                subst hk_eq; simp [v']
              · have hne : k ≠ ⟨n + 1, hn⟩ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [hkn, hkn1, v', hne]
        rw [heq] at hih
        have hαw : α w = -α (Function.update v' ⟨n, by omega⟩ z) := by linarith
        rw [show Function.update v ⟨n + 1, hn⟩ z = w from rfl, hαw, hih, pow_succ]; ring
  let pairSet : Finset (Fin (d + 1) × Fin (d + 1)) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let predIdx (a b : Fin (d + 1)) : Fin d :=
    if h : b.1 < a.1 then ⟨b.1, by omega⟩
    else if h2 : a.1 < b.1 then ⟨b.1 - 1, by omega⟩
    else ⟨0, hd_pos⟩
  have hsucc_pred : ∀ (a b : Fin (d + 1)), a ≠ b → a.succAbove (predIdx a b) = b := fun a b hne ↦ by
    dsimp only [predIdx]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ¬ b.1 < a.1 := by have := Fin.lt_def.mp hlt; omega
      have h2 : a.1 < b.1 := Fin.lt_def.mp hlt
      simp only [h1, ↓reduceDIte, h2]
      rw [Fin.succAbove_of_le_castSucc _ _ (by change a.1 ≤ b.1 - 1; omega)]
      exact Fin.ext (by simp; omega)
    · have h1 : b.1 < a.1 := Fin.lt_def.mp hgt
      simp only [h1, ↓reduceDIte]
      rw [Fin.succAbove_of_castSucc_lt _ _ (by change b.1 < a.1; omega)]
      exact Fin.ext rfl
  have hpred_succ : ∀ (a : Fin (d + 1)) (j : Fin d), predIdx a (a.succAbove j) = j := fun a j ↦ by
    dsimp only [predIdx]
    by_cases hja : j.castSucc < a
    · rw [Fin.succAbove_of_castSucc_lt _ _ hja]
      have h1 : (j.castSucc : ℕ) < a.1 := Fin.lt_def.mp hja
      simp only [h1, ↓reduceDIte]; exact Fin.ext rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hja)]
      have h1 : ¬ (j.succ : ℕ) < a.1 := by
        have := Fin.le_iff_val_le_val.mp (not_lt.mp hja); simp at this ⊢; omega
      have h2 : a.1 < (j.succ : ℕ) := by
        have := Fin.le_iff_val_le_val.mp (not_lt.mp hja); simp at this ⊢; omega
      simp only [h1, ↓reduceDIte, h2]; exact Fin.ext (by simp)
  have hsum_pair :
      ∑ r : Fin (d + 1), ((-1 : ℝ) ^ (r : ℕ)) *
        ∑ j : Fin d, α (Function.update (u ∘ r.succAbove) j (W r (r.succAbove j))) =
      ∑ p ∈ pairSet,
        ((-1 : ℝ) ^ (p.1 : ℕ)) *
          α (Function.update (u ∘ p.1.succAbove) (predIdx p.1 p.2) (W p.1 p.2)) := by
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun p _ ↦ (p.1, p.1.succAbove p.2))
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.succAbove_ne p.1 p.2).symm⟩)
      (fun p₁ _ p₂ _ h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        cases p₁; cases p₂; dsimp only at h1 h2; subst h1
        exact Prod.ext rfl (Fin.succAbove_right_injective h2))
      (fun q hq ↦ ⟨(q.1, predIdx q.1 q.2), Finset.mem_univ _,
        Prod.ext rfl (hsucc_pred q.1 q.2 (Finset.mem_filter.mp hq).2)⟩)
      (fun p _ ↦ by rw [hpred_succ])
  rw [hsum_pair]
  let F : Fin (d + 1) × Fin (d + 1) → ℝ := fun p ↦
    ((-1 : ℝ) ^ (p.1 : ℕ)) *
      α (Function.update (u ∘ p.1.succAbove) (predIdx p.1 p.2) (W p.1 p.2))
  have hanti : ∀ p ∈ pairSet, F (p.2, p.1) = -F p := fun ⟨a, b⟩ hab ↦ by
    have hne : a ≠ b := (Finset.mem_filter.mp hab).2
    dsimp only [F]
    rw [hmove_nat (predIdx a b).1 (predIdx a b).2 (u ∘ a.succAbove) (W a b),
      hmove_nat (predIdx b a).1 (predIdx b a).2 (u ∘ b.succAbove) (W b a), hW b a]
    have hvec : (fun k : Fin d ↦ if k.1 = 0 then W a b
          else if k.1 ≤ (predIdx b a).1 then (u ∘ b.succAbove) ⟨k.1 - 1, by omega⟩
          else (u ∘ b.succAbove) k) =
        fun k : Fin d ↦ if k.1 = 0 then W a b
          else if k.1 ≤ (predIdx a b).1 then (u ∘ a.succAbove) ⟨k.1 - 1, by omega⟩
          else (u ∘ a.succAbove) k := by
      ext k
      by_cases hk0 : k.1 = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte, Function.comp_apply]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlt' : a.1 < b.1 := Fin.lt_def.mp hlt
          have hna : ¬ b.1 < a.1 := by omega
          have hab_p : (predIdx a b).1 = b.1 - 1 := by
            dsimp only [predIdx]; simp only [hna, ↓reduceDIte, hlt']
          have hba_p : (predIdx b a).1 = a.1 := by
            dsimp only [predIdx]; simp only [hlt', ↓reduceDIte]
          rw [hab_p, hba_p]
          split_ifs with h1 h2 h2
          · refine congrArg u (Fin.ext ?_)
            rw [Fin.succAbove_of_castSucc_lt _ _ (by change k.1 - 1 < b.1; omega),
              Fin.succAbove_of_castSucc_lt _ _ (by change k.1 - 1 < a.1; omega)]
          · omega
          · refine congrArg u (Fin.ext ?_)
            rw [Fin.succAbove_of_castSucc_lt _ _ (by change k.1 < b.1; omega),
              Fin.succAbove_of_le_castSucc _ _ (by change a.1 ≤ k.1 - 1; omega)]; simp; omega
          · refine congrArg u (Fin.ext ?_)
            rw [Fin.succAbove_of_le_castSucc _ _ (by change b.1 ≤ k.1; omega),
              Fin.succAbove_of_le_castSucc _ _ (by change a.1 ≤ k.1; omega)]
        · have hgt' : b.1 < a.1 := Fin.lt_def.mp hgt
          have hnb : ¬ a.1 < b.1 := by omega
          have hba_p : (predIdx b a).1 = a.1 - 1 := by
            dsimp only [predIdx]; simp only [hnb, ↓reduceDIte, hgt']
          have hab_p : (predIdx a b).1 = b.1 := by
            dsimp only [predIdx]; simp only [hgt', ↓reduceDIte]
          rw [hab_p, hba_p]
          split_ifs with h1 h2 h2
          · refine congrArg u (Fin.ext ?_)
            rw [Fin.succAbove_of_castSucc_lt _ _ (by change k.1 - 1 < b.1; omega),
              Fin.succAbove_of_castSucc_lt _ _ (by change k.1 - 1 < a.1; omega)]
          · refine congrArg u (Fin.ext ?_)
            rw [Fin.succAbove_of_le_castSucc _ _ (by change b.1 ≤ k.1 - 1; omega),
              Fin.succAbove_of_castSucc_lt _ _ (by change k.1 < a.1; omega)]; simp; omega
          · omega
          · refine congrArg u (Fin.ext ?_)
            rw [Fin.succAbove_of_le_castSucc _ _ (by change b.1 ≤ k.1; omega),
              Fin.succAbove_of_le_castSucc _ _ (by change a.1 ≤ k.1; omega)]
    rw [hvec]
    have hpar : (b.1 + (predIdx b a).1) + 1 = a.1 + (predIdx a b).1 ∨
        (a.1 + (predIdx a b).1) + 1 = b.1 + (predIdx b a).1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : a.1 < b.1 := Fin.lt_def.mp hlt
        have hna : ¬ b.1 < a.1 := by omega
        have hab_p : (predIdx a b).1 = b.1 - 1 := by
          dsimp only [predIdx]; simp only [hna, ↓reduceDIte, hlt']
        have hba_p : (predIdx b a).1 = a.1 := by
          dsimp only [predIdx]; simp only [hlt', ↓reduceDIte]
        right; omega
      · have hgt' : b.1 < a.1 := Fin.lt_def.mp hgt
        have hnb : ¬ a.1 < b.1 := by omega
        have hba_p : (predIdx b a).1 = a.1 - 1 := by
          dsimp only [predIdx]; simp only [hnb, ↓reduceDIte, hgt']
        have hab_p : (predIdx a b).1 = b.1 := by
          dsimp only [predIdx]; simp only [hgt', ↓reduceDIte]
        left; omega
    have hsign : ((-1 : ℝ) ^ b.1) * ((-1 : ℝ) ^ (predIdx b a).1) =
        -(((-1 : ℝ) ^ a.1) * ((-1 : ℝ) ^ (predIdx a b).1)) := by
      rw [← pow_add, ← pow_add]
      rcases hpar with h1 | h1
      · rw [← h1, pow_succ]; ring
      · rw [← h1, pow_succ]; ring
    rw [← mul_assoc, ← mul_assoc, hsign, neg_mul]
  have hsum_neg : ∑ p ∈ pairSet, F p = -∑ p ∈ pairSet, F p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.symm⟩, rfl⟩)
      fun p hp ↦ by rw [hanti p hp, neg_neg]
  linarith

end BochnerCriterion

/-! ### 3. Ergodicity of `fundKoopman` and Invariant-Form Identification -/

section ErgodicityAndInvariants

private theorem countable_cong_elem (F₀ : Type) [Field F₀] [NumberField F₀] (N : ℕ) :
    Countable (congElem F₀ N) := by
  have _ : Countable F₀ :=
    Function.Injective.countable (Module.Basis.ofVectorSpace ℚ F₀).equivFun.injective
  have _ : Countable (𝓞 F₀) :=
    Function.Injective.countable (IsFractionRing.injective (𝓞 F₀) F₀)
  have _ : Countable (Matrix (Fin N) (Fin N) (𝓞 F₀)) :=
    Function.Injective.countable
      (f := fun (A : Matrix (Fin N) (Fin N) (𝓞 F₀)) (i j : Fin N) ↦ A i j)
      fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j
  have _ : Countable (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) := Subtype.countable
  have _ : Countable (elemSubgroup N (𝓞 F₀)) := Subtype.countable
  exact Subtype.countable

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Positive Haar measure of every congruence fundamental domain `C.fundDom`
(`\label{lem:br-kfb-pos}`). -/
theorem haar_cong_fund_pos [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N) :
    0 < μ C.fundDom := by
  have _ : Countable (congElem F₀ N) := countable_cong_elem F₀ N
  by_contra h0
  have hzero : μ C.fundDom = 0 := le_antisymm (not_lt.mp h0) bot_le
  have huniv : (Set.univ : Set (ArchProd F₀ N)) =
      ⋃ γ : congElem F₀ N, (fun x : ArchProd F₀ N ↦ congEmbed F₀ N γ * x) ⁻¹' C.fundDom := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, true_iff]
    obtain ⟨γ, hγ, _⟩ := C.orbitUnique x
    exact ⟨γ, hγ⟩
  have hzero_u : μ Set.univ = 0 := by
    rw [huniv]
    refine measure_iUnion_null fun γ ↦ ?_
    have hmp := measurePreserving_mul_left μ (congEmbed F₀ N γ)
    have hfund : MeasurableSet C.fundDom :=
      (BorelSpace.measurable_eq (α := ArchProd F₀ N)) ▸ C.measFund
    rw [hmp.measure_preimage hfund.nullMeasurableSet, hzero]
  exact (isOpen_univ.measure_ne_zero μ Set.univ_nonempty) hzero_u

/-- **Ergodicity of `fundKoopman`**: every `ArchProd F₀ N`-invariant `L²` function on
`C.fundDom` is a.e. constant (`\label{thm:br-kfb-ergodic}`). -/
theorem fundKoopman_invariants_const (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    {f : Lp ℝ 2 (μ.restrict C.fundDom)}
    (hf : f ∈ (fundKoopman (by omega) μ C).invariants) :
    ∃ c : ℝ, (f : ArchProd F₀ N → ℝ) =ᵐ[μ.restrict C.fundDom] fun _ ↦ c := by
  let hN5 : 5 ≤ N := by omega
  let ν := μ.restrict C.fundDom
  have _ : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact haar_cong_fund hN μ C⟩
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  have _ : SigmaFinite μ := inferInstance
  have hfund : MeasurableSet C.fundDom :=
    (BorelSpace.measurable_eq (α := ArchProd F₀ N)) ▸ C.measFund
  let f₀ : ArchProd F₀ N → ℝ := f
  have hf₀_meas : Measurable f₀ := (Lp.stronglyMeasurable f).measurable
  let S : Set (ArchProd F₀ N × ArchProd F₀ N) := {p | f₀ (actDom C p.1 p.2) ≠ f₀ p.1}
  have hS_meas : MeasurableSet S := by
    have h1 : Measurable (fun p : ArchProd F₀ N × ArchProd F₀ N ↦ f₀ (actDom C p.1 p.2)) :=
      hf₀_meas.comp (measurable_actDom C)
    have h2 : Measurable (fun p : ArchProd F₀ N × ArchProd F₀ N ↦ f₀ p.1) :=
      hf₀_meas.comp measurable_fst
    exact (measurableSet_eq_fun h1 h2).compl
  have hsec_zero : ∀ g : ArchProd F₀ N, ν {q | (q, g) ∈ S} = 0 := fun g ↦ by
    have hinv_g : fundKoopman hN5 μ C g f = f := hf g
    have hae : (fun q ↦ f₀ (actDom C q g)) =ᵐ[ν] f₀ := by
      refine (Lp.coeFn_compMeasurePreserving f (pres_actDom hN5 μ C g)).symm.trans ?_
      exact Lp.ext_iff.mp hinv_g
    exact ae_iff.mp hae
  have hprod_zero : (ν.prod μ) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    simp_rw [show ∀ g, (Prod.mk · g) ⁻¹' S = {q | (q, g) ∈ S} from fun _ ↦ rfl, hsec_zero]
    simp
  rw [Measure.prod_apply hS_meas] at hprod_zero
  have hae_q : ∀ᵐ q ∂ν, μ (Prod.mk q ⁻¹' S) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas)).mp hprod_zero
  have hne_ae : (∃ q ∈ C.fundDom, μ (Prod.mk q ⁻¹' S) = 0) := by
    by_contra hall
    push Not at hall
    have hnull : ∀ᵐ q ∂ν, False := by
      filter_upwards [hae_q, ae_restrict_mem hfund] with q hq0 hqF
      exact hall q hqF hq0
    have hν0 : ν Set.univ = 0 := by simpa using ae_iff.mp hnull
    rw [Measure.restrict_apply_univ] at hν0
    exact (haar_cong_fund_pos μ C).ne' hν0
  obtain ⟨q₀, hq₀F, hq₀_null⟩ := hne_ae
  refine ⟨f₀ q₀, ?_⟩
  change ∀ᵐ x ∂ν, f₀ x = f₀ q₀
  rw [ae_iff]
  have hpre_null : μ ((fun x : ArchProd F₀ N ↦ q₀⁻¹ * x) ⁻¹' (Prod.mk q₀ ⁻¹' S)) = 0 := by
    have hmp := measurePreserving_mul_left μ q₀⁻¹
    rw [hmp.measure_preimage (hS_meas.preimage measurable_prodMk_left).nullMeasurableSet, hq₀_null]
  have hsub : {x : ArchProd F₀ N | f₀ x ≠ f₀ q₀} ∩ C.fundDom ⊆
      (fun x : ArchProd F₀ N ↦ q₀⁻¹ * x) ⁻¹' (Prod.mk q₀ ⁻¹' S) := by
    intro x ⟨hne, hxF⟩
    change f₀ (actDom C q₀ (q₀⁻¹ * x)) ≠ f₀ q₀
    have hret : retElem C q₀ (q₀⁻¹ * x) = 1 := by
      rw [retElem_eq_iff, map_one, one_mul, mul_inv_cancel_left]
      exact hxF
    have hact : actDom C q₀ (q₀⁻¹ * x) = x := by
      change congEmbed F₀ N (retElem C q₀ (q₀⁻¹ * x)) * (q₀ * (q₀⁻¹ * x)) = x
      rw [hret, map_one, one_mul, mul_inv_cancel_left]
    rwa [hact]
  have hmeas_neq : MeasurableSet {x : ArchProd F₀ N | f₀ x ≠ f₀ q₀} :=
    (measurableSet_eq_fun hf₀_meas measurable_const).compl
  rw [Measure.restrict_apply hmeas_neq]
  exact measure_mono_null hsub hpre_null

/-- Constant `L²` function on `μ.restrict C.fundDom` (`\label{def:br-kfb-const}`). -/
@[expose]
def constFundLp (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N) (c : ℝ) :
    Lp ℝ 2 (μ.restrict C.fundDom) :=
  let _ : IsFiniteMeasure (μ.restrict C.fundDom) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact haar_cong_fund hN μ C⟩
  (memLp_const c).toLp (fun _ ↦ c)

theorem constFundLp_ae (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N) (c : ℝ) :
    (constFundLp hN μ C c : ArchProd F₀ N → ℝ) =ᵐ[μ.restrict C.fundDom] fun _ ↦ c := by
  let _ : IsFiniteMeasure (μ.restrict C.fundDom) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact haar_cong_fund hN μ C⟩
  exact (memLp_const c).coeFn_toLp

theorem constFundLp_mem_invariants (hN : 12 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N) (c : ℝ) :
    constFundLp hN μ C c ∈ (fundKoopman (by omega) μ C).invariants := fun g ↦
  Lp.ext_iff.mpr (by
    refine (Lp.coeFn_compMeasurePreserving _ (pres_actDom (by omega) μ C g)).trans ?_
    filter_upwards [(pres_actDom (by omega) μ C g).quasiMeasurePreserving.ae_eq_comp
      (constFundLp_ae hN μ C c), constFundLp_ae hN μ C c] with q h1 h2
    rw [h1, h2]; rfl)

/-- `frameEvalProdFun` of `invSmoothFormAmb φ` is constant in `q` (`\label{prop:br-kfb-inv}`). -/
@[simp]
theorem frameEvalProdFun_invSmoothForm {d : ℕ} (φ : InvCartanForm F₀ N d)
    (I : Fin d → ProdSymIdx F₀ N) (q : ArchProd F₀ N) :
    frameEvalProdFun (invSmoothFormAmb φ) I q =
      φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i)) := by
  unfold frameEvalProdFun
  let vT : Fin d → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) (archConeBasepoint F₀ N) :=
    fun i ↦ (2 : ℝ) • prodSymElem (I i)
  have h1 := congrArg (fun η : SmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ d ↦
      η.1 (archConeBasepoint F₀ N) vT)
    (mpullback_archConeAct_invSmoothForm q φ)
  have hmf : ∀ i, mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct q) (archConeBasepoint F₀ N) (vT i) =
      (2 : ℝ) • archHermAct q (prodSymElem (I i)) := fun i ↦ by
    have h := mfderiv_openSubmanifold_apply (f := archConeAct q) (fun _ ↦ rfl)
      (archHermAct q).hasFDerivAt (vT i)
    exact h.trans (map_smul _ _ _)
  rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply] at h1
  simp_rw [hmf] at h1
  rw [← invSmoothFormAmb_eq]
  change (invSmoothForm φ).1 (archConeAct q (archConeBasepoint F₀ N))
      (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) = _
  rw [h1]
  have harg : vT = fun i ↦ archCartanIncl F₀ N ((2 : ℝ) • prodSymCartan (I i)) := funext fun i ↦ by
    change (2 : ℝ) • prodSymElem (I i) = _
    rw [map_smul, archCartanIncl_prodSymCartan]
  rw [harg, invSmoothForm_apply_basepoint]

/-- Every `ArchProd F₀ N`-invariant element `ξ ∈ prodFormSub (fundKoopman) d` is realized on the
nose by an invariant Cartan form `φ : InvCartanForm F₀ N d` (`\label{thm:br-kfb-inv}`). -/
theorem exists_invCartanForm_of_invariants (hN : 12 ≤ N) {d : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    {ξ : ProdFormSpace F₀ N (Lp ℝ 2 (μ.restrict C.fundDom)) d}
    (hξ : ξ ∈ prodFormSub (fundKoopman (by omega) μ C) d)
    (hinv : ∀ I : Fin d → ProdSymIdx F₀ N, ξ I ∈ (fundKoopman (by omega) μ C).invariants) :
    ∃ φ : InvCartanForm F₀ N d,
      ∀ I : Fin d → ProdSymIdx F₀ N,
        ξ I = constFundLp hN μ C (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i))) := by
  classical
  let ν := μ.restrict C.fundDom
  have hν_pos : 0 < ν Set.univ := by rw [Measure.restrict_apply_univ]; exact haar_cong_fund_pos μ C
  have hae_eq_const : ∀ {a b : ℝ}, ((fun _ : ArchProd F₀ N ↦ a) =ᵐ[ν] fun _ ↦ b) → a = b := by
    intro a b hab
    by_contra hne
    have h0 : ν Set.univ = 0 := by
      have h1 := ae_iff.mp hab
      simpa [hne] using h1
    exact hν_pos.ne' h0
  choose c hc using fun I ↦ fundKoopman_invariants_const hN μ C (hinv I)
  have hξ_eq : ∀ I, ξ I = constFundLp hN μ C (c I) := fun I ↦
    Lp.ext_iff.mpr ((hc I).trans (constFundLp_ae hN μ C (c I)).symm)
  -- Alternating property of `c`
  have hc_alt : ∀ (σ : Equiv.Perm (Fin d)) (I : Fin d → ProdSymIdx F₀ N),
      c (I ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * c I := fun σ I ↦ by
    apply hae_eq_const
    have h1 := Lp.ext_iff.mp (hξ.1 σ I)
    filter_upwards [hc (I ∘ σ), h1, Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ) : ℝ) (ξ I), hc I]
      with q hq1 hq2 hsm hq3
    rw [← hq1, hq2, hsm, Pi.smul_apply, hq3, smul_eq_mul]
  -- `K_∞`-invariance of `c`
  have hc_K : ∀ (k : ArchProd F₀ N) (hk : IsUnitaryArch k) (I : Fin d → ProdSymIdx F₀ N),
      c I = ∑ J : Fin d → ProdSymIdx F₀ N, (∏ r : Fin d, conjMatProd k hk (I r) (J r)) * c J := by
    intro k hk I
    apply hae_eq_const
    have h1 := Lp.ext_iff.mp ((hinv I k).symm.trans (hξ.2 k hk I))
    have hsum_ae : ∀ (s : Finset (Fin d → ProdSymIdx F₀ N)),
        ((∑ J ∈ s, (∏ r : Fin d, conjMatProd k hk (I r) (J r)) • ξ J : Lp ℝ 2 ν) :
            ArchProd F₀ N → ℝ) =ᵐ[ν]
          fun _ ↦ ∑ J ∈ s, (∏ r : Fin d, conjMatProd k hk (I r) (J r)) * c J := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 ν
      | insert J s hJ ih =>
          simp only [Finset.sum_insert hJ]
          filter_upwards [Lp.coeFn_add
              ((∏ r : Fin d, conjMatProd k hk (I r) (J r)) • ξ J)
              (∑ J' ∈ s, (∏ r : Fin d, conjMatProd k hk (I r) (J' r)) • ξ J'),
            Lp.coeFn_smul (∏ r : Fin d, conjMatProd k hk (I r) (J r)) (ξ J),
            hc J, ih] with q ha hs hJq hih
          rw [ha, Pi.add_apply, hs, Pi.smul_apply, hJq, hih, smul_eq_mul]
    filter_upwards [hc I, h1, hsum_ae Finset.univ] with q hq1 hq2 hq3
    rw [← hq1, hq2, hq3]
  -- Build the alternating `d`-form `φ` on `ArchCartanSpace F₀ N`
  let φMulti : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ ArchCartanSpace F₀ N) ℝ :=
    { toFun := fun v ↦ ∑ I : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (I i) (archConeBasepoint F₀ N).1
          (archCartanIncl F₀ N (v i))) * c I
      map_update_add' := fun v i x y ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← add_mul]; congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          Function.update_self, Function.update_self, Function.update_self, map_add, map_add,
          add_mul]
        have h1 : ∏ j ∈ Finset.univ.erase i, cartanCoordCLM (I j) (archConeBasepoint F₀ N).1
              (archCartanIncl F₀ N (Function.update v i (x + y) j)) =
            ∏ j ∈ Finset.univ.erase i, cartanCoordCLM (I j) (archConeBasepoint F₀ N).1
              (archCartanIncl F₀ N (Function.update v i x j)) :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
              Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have h2 : ∏ j ∈ Finset.univ.erase i, cartanCoordCLM (I j) (archConeBasepoint F₀ N).1
              (archCartanIncl F₀ N (Function.update v i (x + y) j)) =
            ∏ j ∈ Finset.univ.erase i, cartanCoordCLM (I j) (archConeBasepoint F₀ N).1
              (archCartanIncl F₀ N (Function.update v i y j)) :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
              Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        congr 1
        · rw [h1]
        · rw [h2]
      map_update_smul' := fun v i r x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [← mul_assoc]; congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          Function.update_self, Function.update_self, map_smul, map_smul, smul_eq_mul, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
            Function.update_of_ne (Finset.ne_of_mem_erase hj)] }
  let φAlt : AlternatingMap ℝ (ArchCartanSpace F₀ N) ℝ (Fin d) :=
    { toMultilinearMap := φMulti
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        let τ : Equiv.Perm (Fin d) := Equiv.swap i j
        let Sval : ℝ := ∑ I : Fin d → ProdSymIdx F₀ N,
          (∏ k : Fin d, cartanCoordCLM (I k) (archConeBasepoint F₀ N).1
            (archCartanIncl F₀ N (v k))) * c I
        have hsum_neg : Sval = -Sval := by
          change (∑ I : Fin d → ProdSymIdx F₀ N,
              (∏ k : Fin d, cartanCoordCLM (I k) (archConeBasepoint F₀ N).1
                (archCartanIncl F₀ N (v k))) * c I) =
            -(∑ I : Fin d → ProdSymIdx F₀ N,
              (∏ k : Fin d, cartanCoordCLM (I k) (archConeBasepoint F₀ N).1
                (archCartanIncl F₀ N (v k))) * c I)
          rw [← Finset.sum_neg_distrib]
          refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl (ProdSymIdx F₀ N))) _ _
            fun I ↦ ?_
          change (∏ k : Fin d, cartanCoordCLM (I k) (archConeBasepoint F₀ N).1
              (archCartanIncl F₀ N (v k))) * c I =
            -((∏ k : Fin d, cartanCoordCLM (I (τ.symm k)) (archConeBasepoint F₀ N).1
              (archCartanIncl F₀ N (v k))) * c (I ∘ τ.symm))
          have hτs : τ.symm = τ := Equiv.symm_swap i j
          rw [hτs, hc_alt τ I, Equiv.Perm.sign_swap hij]
          have hprod : ∏ k : Fin d, cartanCoordCLM (I (τ k)) (archConeBasepoint F₀ N).1
                (archCartanIncl F₀ N (v k)) =
              ∏ k : Fin d, cartanCoordCLM (I k) (archConeBasepoint F₀ N).1
                (archCartanIncl F₀ N (v k)) := by
            refine Fintype.prod_equiv τ _ _ fun k ↦ ?_
            have hvk : v (τ k) = v k := by
              by_cases hki : k = i
              · subst hki; simp [τ, hv]
              · by_cases hkj : k = j
                · subst hkj; simp [τ, hv]
                · simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
            rw [hvk]
          rw [hprod]; simp
        change Sval = 0
        linarith }
  have hφ_inv : φAlt ∈ InvCartanForm F₀ N d := by
    intro k v
    have hk : IsUnitaryArch k.1 :=
      ⟨fun w ↦ Matrix.mem_unitaryGroup_iff'.mp (k.2.1 w),
       fun w ↦ Matrix.mem_unitaryGroup_iff'.mp (k.2.2 w)⟩
    have hpol : polarFactor (by omega) k.1 (archConeBasepoint F₀ N) = k.1 := by
      refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
      · change ((k.1.1 w).1 * matPiNorm N 1 * (k.1.1 w).1ᴴ) ^ (-(1 / 2 : ℝ)) * (k.1.1 w).1 *
            (matPiNorm N 1) ^ (1 / 2 : ℝ) = (k.1.1 w).1
        rw [matPiNorm_one, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
          Matrix.mem_unitaryGroup_iff.mp (k.2.1 w), one_rpow,
          one_rpow, Matrix.one_mul, Matrix.mul_one]
      · change ((k.1.2 w).1 * matPiNorm N 1 * (k.1.2 w).1ᴴ) ^ (-(1 / 2 : ℝ)) * (k.1.2 w).1 *
            (matPiNorm N 1) ^ (1 / 2 : ℝ) = (k.1.2 w).1
        rw [matPiNorm_one, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
          Matrix.mem_unitaryGroup_iff.mp (k.2.2 w), one_rpow,
          one_rpow, Matrix.one_mul, Matrix.mul_one]
    have hstab : archConeAct k.1 (archConeBasepoint F₀ N) = archConeBasepoint F₀ N :=
      (archConeAct_basepoint_eq_iff k.1).mpr k.2
    have hcoord : ∀ (α : ProdSymIdx F₀ N) (V : ArchCartanSpace F₀ N),
        cartanCoordCLM α (archConeBasepoint F₀ N).1 (archCartanIncl F₀ N (archCartanAct k V)) =
          ∑ β : ProdSymIdx F₀ N,
            cartanCoordCLM β (archConeBasepoint F₀ N).1 (archCartanIncl F₀ N V) *
              conjMatProd k.1 hk β α := fun α V ↦ by
      have hinc : archCartanIncl F₀ N (archCartanAct k V) =
          archHermAct k.1 (archCartanIncl F₀ N V) := rfl
      have h1 := cartanCoordCLM_archConeAct (by omega) k.1 (archConeBasepoint F₀ N)
        (archCartanIncl F₀ N V) α
      rw [hstab] at h1
      rw [hinc, h1]
      have hcm : ∀ {k₁ k₂ : ArchProd F₀ N} (hk₁ : IsUnitaryArch k₁) (hk₂ : IsUnitaryArch k₂),
          k₁ = k₂ → ∀ β α, conjMatProd k₁ hk₁ β α = conjMatProd k₂ hk₂ β α := by
        rintro k₁ _ hk₁ hk₂ rfl _ _; rfl
      refine Finset.sum_congr rfl fun β _ ↦ by rw [hcm _ hk hpol]
    change ∑ I : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (I i) (archConeBasepoint F₀ N).1
          (archCartanIncl F₀ N (archCartanAct k (v i)))) * c I =
      ∑ J : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (J i) (archConeBasepoint F₀ N).1
          (archCartanIncl F₀ N (v i))) * c J
    have hexp : ∀ I : Fin d → ProdSymIdx F₀ N,
        (∏ i : Fin d, cartanCoordCLM (I i) (archConeBasepoint F₀ N).1
            (archCartanIncl F₀ N (archCartanAct k (v i)))) * c I =
          ∑ J : Fin d → ProdSymIdx F₀ N,
            (∏ i : Fin d, cartanCoordCLM (J i) (archConeBasepoint F₀ N).1
              (archCartanIncl F₀ N (v i))) *
            ((∏ i : Fin d, conjMatProd k.1 hk (J i) (I i)) * c I) := fun I ↦ by
      simp_rw [hcoord]
      rw [Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ ↦ by rw [Finset.prod_mul_distrib, mul_assoc]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← Finset.mul_sum, ← hc_K k.1 hk J]
  refine ⟨⟨φAlt, hφ_inv⟩, fun I ↦ ?_⟩
  rw [hξ_eq I]
  congr 1
  change c I = ∑ J : Fin d → ProdSymIdx F₀ N,
    (∏ i : Fin d, cartanCoordCLM (J i) (archConeBasepoint F₀ N).1
      (archCartanIncl F₀ N ((2 : ℝ) • prodSymCartan (I i)))) * c J
  rw [Finset.sum_eq_single I]
  · have hprod1 : ∏ i : Fin d, cartanCoordCLM (I i) (archConeBasepoint F₀ N).1
        (archCartanIncl F₀ N ((2 : ℝ) • prodSymCartan (I i))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        rw [map_smul, archCartanIncl_prodSymCartan, map_smul,
          cartanCoordCLM_basepoint_prodSymElem]
        simp
    rw [hprod1, one_mul]
  · intro J _ hne
    obtain ⟨i, hi⟩ : ∃ i, I i ≠ J i := by
      by_contra hall; push Not at hall; exact hne (funext fun i ↦ (hall i).symm)
    have hprod0 : ∏ r : Fin d, cartanCoordCLM (J r) (archConeBasepoint F₀ N).1
        (archCartanIncl F₀ N ((2 : ℝ) • prodSymCartan (I r))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [map_smul, archCartanIncl_prodSymCartan, map_smul,
          cartanCoordCLM_basepoint_prodSymElem, ite_eq_right hi, smul_zero])
    rw [hprod0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Injectivity of `frameEvalProd` on `InvCartanForm F₀ N d` (`\label{prop:br-kfb-inv}`). -/
theorem invCartanForm_eq_zero_of_frameEval_zero {d : ℕ} (φ : InvCartanForm F₀ N d)
    (h0 : ∀ I : Fin d → ProdSymIdx F₀ N, φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i)) = 0) :
    φ = 0 := by
  classical
  have hbase : ∀ (V : ArchCartanSpace F₀ N),
      V = ∑ α : ProdSymIdx F₀ N,
        cartanCoordCLM α (archConeBasepoint F₀ N).1 (archCartanIncl F₀ N V) •
          ((2 : ℝ) • prodSymCartan α) := fun V ↦ by
    have hsumR : ∀ (w : RealPlace F₀) (X : tracelessHerm ℝ N),
        X.1 = ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
          (X.1 * (symBasis ℝ N a).val).trace • (symBasis ℝ N a).val := fun w X ↦ by
      let X' : SymLie ℝ N := ⟨X.1, Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2.1, X.2.2⟩
      have hrepr : X' = ∑ a, inner ℝ (symBasis ℝ N a) X' • symBasis ℝ N a :=
        ((symBasis ℝ N).sum_repr' X').symm
      have hsum_val : ∀ (s : Finset (Fin (Module.finrank ℝ (SymLie ℝ N))))
          (F : Fin (Module.finrank ℝ (SymLie ℝ N)) → SymLie ℝ N),
          (∑ a ∈ s, F a).val = ∑ a ∈ s, (F a).val := fun s F ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SymLie.val_add, ih]
      have hv := congrArg SymLie.val hrepr
      rw [hsum_val] at hv
      refine hv.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
      rw [SymLie.val_smul, real_inner_comm, SymLie.inner_def]; rfl
    have hsumC : ∀ (w : ComplexPlace F₀) (X : tracelessHerm ℂ N),
        X.1 = ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
          Complex.re (X.1 * (symBasis ℂ N a).val).trace • (symBasis ℂ N a).val := fun w X ↦ by
      let X' : SymLie ℂ N := ⟨X.1, Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2.1, X.2.2⟩
      have hrepr : X' = ∑ a, inner ℝ (symBasis ℂ N a) X' • symBasis ℂ N a :=
        ((symBasis ℂ N).sum_repr' X').symm
      have hsum_val : ∀ (s : Finset (Fin (Module.finrank ℝ (SymLie ℂ N))))
          (F : Fin (Module.finrank ℝ (SymLie ℂ N)) → SymLie ℂ N),
          (∑ a ∈ s, F a).val = ∑ a ∈ s, (F a).val := fun s F ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SymLie.val_add, ih]
      have hv := congrArg SymLie.val hrepr
      rw [hsum_val] at hv
      refine hv.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
      rw [SymLie.val_smul, real_inner_comm, SymLie.inner_def]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
    have hpc11 : ∀ (w' w : RealPlace F₀) (a : Fin (Module.finrank ℝ (SymLie ℝ N))),
        (prodSymCartan (F₀ := F₀) (N := N) (Sum.inl (w', a))).1 w =
          @ite _ (w = w') (Classical.propDecidable _)
            ⟨(symBasis ℝ N a).val, (mem_tracelessHerm _).mpr
              ⟨Matrix.isHermitian_iff_isSelfAdjoint.mp (symBasis ℝ N a).herm,
                (symBasis ℝ N a).tr⟩⟩ 0 := fun _ _ _ ↦ rfl
    have hpc12 : ∀ (w' : RealPlace F₀) (w : ComplexPlace F₀)
        (a : Fin (Module.finrank ℝ (SymLie ℝ N))),
        (prodSymCartan (F₀ := F₀) (N := N) (Sum.inl (w', a))).2 w = 0 := fun _ _ _ ↦ rfl
    have hpc21 : ∀ (w' : ComplexPlace F₀) (w : RealPlace F₀)
        (a : Fin (Module.finrank ℝ (SymLie ℂ N))),
        (prodSymCartan (F₀ := F₀) (N := N) (Sum.inr (w', a))).1 w = 0 := fun _ _ _ ↦ rfl
    have hpc22 : ∀ (w' w : ComplexPlace F₀) (a : Fin (Module.finrank ℝ (SymLie ℂ N))),
        (prodSymCartan (F₀ := F₀) (N := N) (Sum.inr (w', a))).2 w =
          @ite _ (w = w') (Classical.propDecidable _)
            ⟨(symBasis ℂ N a).val, (mem_tracelessHerm _).mpr
              ⟨Matrix.isHermitian_iff_isSelfAdjoint.mp (symBasis ℂ N a).herm,
                (symBasis ℂ N a).tr⟩⟩ 0 := fun _ _ _ ↦ rfl
    have hinc1 : ∀ (w : RealPlace F₀), ((archCartanIncl F₀ N V).1 w).1 = (V.1 w).1 := fun _ ↦ rfl
    have hinc2 : ∀ (w : ComplexPlace F₀), ((archCartanIncl F₀ N V).2 w).1 = (V.2 w).1 :=
      fun _ ↦ rfl
    refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
    · rw [Prod.fst_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hC0 : ∑ w' : ComplexPlace F₀, ∑ a,
          ((cartanCoordCLM (Sum.inr (w', a)) (archConeBasepoint F₀ N).1 (archCartanIncl F₀ N V) •
            ((2 : ℝ) • prodSymCartan (Sum.inr (w', a)))).1 w).1 = 0 := by simp [hpc21]
      rw [hC0, add_zero, Finset.sum_eq_single w]
      · rw [hsumR w (V.1 w)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [cartanCoordCLM_apply_real]
        simp only [Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul, hpc11, ↓reduceIte, hinc1,
          smul_smul]
        have h1 : ((archConeBasepoint F₀ N).1.1 w).1 ^ (-(1 / 2 : ℝ)) = 1 := one_rpow _
        rw [h1, Matrix.one_mul, Matrix.mul_one]
        congr 1; ring
      · intro w' _ hne; refine Finset.sum_eq_zero fun a _ ↦ by simp [hpc11, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Prod.snd_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hR0 : ∑ w' : RealPlace F₀, ∑ a,
          ((cartanCoordCLM (Sum.inl (w', a)) (archConeBasepoint F₀ N).1 (archCartanIncl F₀ N V) •
            ((2 : ℝ) • prodSymCartan (Sum.inl (w', a)))).2 w).1 = 0 := by simp [hpc12]
      rw [hR0, zero_add, Finset.sum_eq_single w]
      · rw [hsumC w (V.2 w)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [cartanCoordCLM_apply_cpx]
        simp only [Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, hpc22, ↓reduceIte, hinc2,
          smul_smul]
        have h1 : ((archConeBasepoint F₀ N).1.2 w).1 ^ (-(1 / 2 : ℝ)) = 1 := one_rpow _
        rw [h1, Matrix.one_mul, Matrix.mul_one]
        congr 1; ring
      · intro w' _ hne; refine Finset.sum_eq_zero fun a _ ↦ by simp [hpc22, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  apply Subtype.ext; apply AlternatingMap.ext; intro v
  have hv : v = fun i : Fin d ↦ ∑ α : ProdSymIdx F₀ N,
      cartanCoordCLM α (archConeBasepoint F₀ N).1 (archCartanIncl F₀ N (v i)) •
        ((2 : ℝ) • prodSymCartan α) := funext fun i ↦ hbase (v i)
  rw [hv]
  change φ.1.toMultilinearMap (fun i ↦ ∑ α ∈ Finset.univ, _) = 0
  rw [φ.1.toMultilinearMap.map_sum_finset]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  change φ.1 (fun i ↦ cartanCoordCLM (I i) (archConeBasepoint F₀ N).1 (archCartanIncl F₀ N (v i)) •
      ((2 : ℝ) • prodSymCartan (I i))) = 0
  rw [φ.1.map_smul_univ, h0 I, smul_zero]

end ErgodicityAndInvariants

/-! ### 4. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `haar_cong_fund_pos` and
`invCartanForm_eq_zero_of_frameEval_zero` (`\label{prop:br-kfe-ground}`). -/
theorem ground_koopman_frame_eval (φ : InvCartanForm ℚ 12 2)
    (h0 : ∀ I q, frameEvalProdFun (invSmoothFormAmb φ) I q = 0) : φ = 0 :=
  invCartanForm_eq_zero_of_frameEval_zero φ fun I ↦ by
    have h := h0 I 1
    rwa [frameEvalProdFun_invSmoothForm] at h

end PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFrameEval

end
