/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.CompactSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.DiscreteSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.ExpSchwartzModulated
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.ExpSchwartzOperators
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.ExponentialSystem
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.ModulatedGroup
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.PeriodizationBase
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.PeriodizationOperators
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.PeriodizationQuotient
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.QuotientMeasure
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.SmoothPeriodic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Hardy–Sobolev Embeddings, Dual Countability, Quasi-Characters, and Quotient Sharpness

This module assembles the periodic Schauder and Bruhat–Schwartz prerequisites on an
$\mathbb{R}_{>0}$-modulated locally compact abelian group $G$ together with five additional
analytic bridges:

* **Hardy–Sobolev $L^2$ spaces $W_{[-\alpha,\alpha]}^{s,2}(G)$**: weighted measure
  `hardySobolevMeasure`, section independence `hardySobolevMeasure_eq_of_section`,
  weighted Hilbert space `HardySobolevSpace`, and the continuous linear embedding
  `ExpSchwartzModulated.toHardySobolevCLM : S_E(G) →L[ℂ] W_{[-α,α]}^{s,2}(G)`.
* **Pontryagin dual countability**: countability of `PontryaginDual (normOneSubgroup mod)` and
  `PontryaginDual (G ⧸ gammaSubgroup γ)` when `G` is second-countable.
* **Continuous quasi-character parametrization**: `quasiCharOf`, the homeomorphism
  `quasiCharParamEquiv : PontryaginDual G^1 × ℂ ≃ₜ (G →ₜ* ℂˣ)`, restriction to pure imaginary
  frequencies `quasiCharParamEquiv_pure_imag`, complex holomorphicity `hasDerivAt_quasiCharOf` and
  `differentiable_quasiCharParam`, and smoothness along vertical lines
  `contDiff_dualParamEquiv_line`.
* **Haar volume scaling on $G^1$**: explicit proportionality of `periodizeCharFun`,
  `periodizeCharQuot`, and `periodizeCharCLM` with `μ₁.real Set.univ` relative to
  `TauCeti.haarProb (normOneSubgroup mod)`.
* **Zero-exponent quotient sharpness on $S(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$**:
  lifting `liftPosRealFun`, Euler supremum agreement
  `posRealExpSeminorm_zero_eq_eulerSupSeminorm`, monotonicity in `N`, and vanishing of the
  zero-weight quotient seminorm `posRealQuotientSeminorm_zero_eq_zero`.

## Main declarations

* `LocallyConvex.PeriodicSchauder.hardySobolevMeasure`,
  `LocallyConvex.PeriodicSchauder.hardySobolevMeasure_def`,
  `LocallyConvex.PeriodicSchauder.hardySobolevMeasure_eq_of_section`,
  `LocallyConvex.PeriodicSchauder.HardySobolevSpace`,
  `LocallyConvex.PeriodicSchauder.memLp_hardySobolevMeasure`,
  `LocallyConvex.PeriodicSchauder.ExpSchwartzModulated.toHardySobolevCLM`.
* `LocallyConvex.PeriodicSchauder.countable_pontryaginDual_normOneSubgroup`,
  `LocallyConvex.PeriodicSchauder.countable_pontryaginDual_gammaQuotient`.
* `LocallyConvex.PeriodicSchauder.quasiCharOf`,
  `LocallyConvex.PeriodicSchauder.coe_quasiCharOf_apply`,
  `LocallyConvex.PeriodicSchauder.quasiCharParamEquiv`,
  `LocallyConvex.PeriodicSchauder.quasiCharParamEquiv_pure_imag`,
  `LocallyConvex.PeriodicSchauder.hasDerivAt_quasiCharOf`,
  `LocallyConvex.PeriodicSchauder.differentiable_quasiCharParam`,
  `LocallyConvex.PeriodicSchauder.contDiff_dualParamEquiv_line`.
* `LocallyConvex.PeriodicSchauder.normOneSubgroup_haar_eq_smul_haarProb`,
  `LocallyConvex.PeriodicSchauder.periodizeCharFun_eq_smul_haarProb`,
  `LocallyConvex.PeriodicSchauder.periodizeCharQuot_eq_smul_haarProb`,
  `LocallyConvex.PeriodicSchauder.periodizeCharCLM_eq_smul_haarProb`,
  `LocallyConvex.PeriodicSchauder.periodizeCharCLM_eq_of_measureReal_univ_eq`.
* `LocallyConvex.PeriodicSchauder.liftPosRealFun`,
  `LocallyConvex.PeriodicSchauder.posRealExpSeminorm_zero_eq_eulerSupSeminorm`,
  `LocallyConvex.PeriodicSchauder.posRealExpSeminorm_mono`,
  `LocallyConvex.PeriodicSchauder.posRealExpSeminorm_zero_le`,
  `LocallyConvex.PeriodicSchauder.posRealQuotientSeminorm_mono`,
  `LocallyConvex.PeriodicSchauder.posRealQuotientSeminorm_zero_le`,
  `LocallyConvex.PeriodicSchauder.posRealQuotientSeminorm_zero_eq_zero`.
-/

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

@[expose] public section

noncomputable section

namespace LocallyConvex.PeriodicSchauder

/-! ### Hardy–Sobolev spaces and continuous embedding of $S_E(G)$ -/

section HardySobolev

section MeasureDef

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G]

/-- The weighted Haar measure `hardySobolevWeight mod α s * modulatedHaarMeasure mod τ hτ μ₁`
defining the Hardy–Sobolev Hilbert space $W_{[-\alpha,\alpha]}^{s,2}(G)$. -/
def hardySobolevMeasure (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) (μ₁ : Measure (normOneSubgroup mod))
    (α s : ℝ) : Measure G :=
  (modulatedHaarMeasure mod τ hτ μ₁).withDensity
    (fun g ↦ ENNReal.ofReal (hardySobolevWeight mod α s g))

/-- Definitional unfolding of `hardySobolevMeasure`. -/
theorem hardySobolevMeasure_def (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) (μ₁ : Measure (normOneSubgroup mod)) (α s : ℝ) :
    hardySobolevMeasure mod τ hτ μ₁ α s =
      (modulatedHaarMeasure mod τ hτ μ₁).withDensity
        (fun g ↦ ENNReal.ofReal (hardySobolevWeight mod α s g)) :=
  rfl

/-- The Hardy–Sobolev Hilbert space $W_{[-\alpha,\alpha]}^{s,2}(G)$, realized as `Lp ℂ 2` with
respect to `hardySobolevMeasure mod τ hτ μ₁ α s`. -/
abbrev HardySobolevSpace (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G)
    (hτ : Function.RightInverse τ mod) (μ₁ : Measure (normOneSubgroup mod))
    (α s : ℝ) : Type _ :=
  MeasureTheory.Lp ℂ 2 (hardySobolevMeasure mod τ hτ μ₁ α s)

end MeasureDef

section WeightBound

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

private lemma hardySobolevWeight_le_exp_bound (mod : G →ₜ* ℝ≥0ˣ) {α : ℝ} (hα : 0 ≤ α)
    (s : ℝ) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : G,
      hardySobolevWeight mod α s g ≤ C * Real.exp ((M : ℝ) * |Real.log (normVal mod g)|) := by
  let Nα : ℕ := Nat.ceil (2 * α); let Ns : ℕ := Nat.ceil (max s 0)
  refine ⟨Nα + Ns, 2 ^ Ns, by positivity, fun g ↦ ?_⟩
  let u : ℝ := Real.log (normVal mod g); have hpos : 0 < normVal mod g := normVal_pos mod g
  have hmax : max (normVal mod g ^ (-2 * α)) (normVal mod g ^ (2 * α)) ≤
      Real.exp ((Nα : ℝ) * |u|) := by
    rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos, mul_comm u (-2 * α), mul_comm u]
    refine max_le (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
    · calc (-2 * α) * u ≤ |(-2 * α) * u| := le_abs_self _
        _ = (2 * α) * |u| := by
            rw [abs_mul, show (-2 * α) = -(2 * α) by ring, abs_neg,
              abs_of_nonneg (by linarith)]
        _ ≤ (Nα : ℝ) * |u| := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (abs_nonneg _)
    · calc (2 * α) * u ≤ (2 * α) * |u| := mul_le_mul_of_nonneg_left (le_abs_self u) (by linarith)
        _ ≤ (Nα : ℝ) * |u| := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (abs_nonneg _)
  have hsob : (1 + u ^ 2) ^ (s / 2) ≤ (2 : ℝ) ^ Ns * Real.exp ((Ns : ℝ) * |u|) := by
    have hpow1 : (1 + u ^ 2) ^ (s / 2) ≤ (1 + u ^ 2) ^ (Ns : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) ?_
      have h1 : s / 2 ≤ max s 0 := by
        rcases le_or_gt s 0 with hs | hs
        · exact le_trans (by linarith) (le_max_right s 0)
        · exact le_trans (by linarith) (le_max_left s 0)
      exact h1.trans (Nat.le_ceil _)
    have h1u : 1 + u ^ 2 ≤ 2 * Real.exp |u| := by
      have hexp := Real.sum_le_exp_of_nonneg (abs_nonneg u) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add, Nat.mul_one] at hexp
      have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
      rw [hsq] at hexp; norm_num at hexp; linarith [abs_nonneg u]
    calc (1 + u ^ 2) ^ (s / 2) ≤ (1 + u ^ 2) ^ (Ns : ℝ) := hpow1
      _ = (1 + u ^ 2) ^ Ns := Real.rpow_natCast _ Ns
      _ ≤ (2 * Real.exp |u|) ^ Ns := pow_le_pow_left₀ (by positivity) h1u Ns
      _ = (2 : ℝ) ^ Ns * Real.exp ((Ns : ℝ) * |u|) := by rw [mul_pow, ← Real.exp_nat_mul]
  rw [hardySobolevWeight_def]
  calc max (normVal mod g ^ (-2 * α)) (normVal mod g ^ (2 * α)) * (1 + u ^ 2) ^ (s / 2)
      ≤ Real.exp ((Nα : ℝ) * |u|) * ((2 : ℝ) ^ Ns * Real.exp ((Ns : ℝ) * |u|)) :=
        mul_le_mul hmax hsob (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
    _ = (2 : ℝ) ^ Ns * Real.exp (((Nα + Ns : ℕ) : ℝ) * |u|) := by
        push_cast; rw [add_mul, Real.exp_add]; ring

end WeightBound

section BorelDom

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Every element of `ExpSchwartzModulated mod τ hτ` belongs to `MemLp · 2` for
`hardySobolevMeasure mod τ hτ μ₁ α s`. -/
theorem memLp_hardySobolevMeasure {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} {hτ : Function.RightInverse τ mod}
    (φ : ExpSchwartzModulated mod τ hτ) (μ₁ : Measure (normOneSubgroup mod))
    [μ₁.IsHaarMeasure] {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    MemLp (φ : G → ℂ) 2 (hardySobolevMeasure mod τ hτ μ₁ α s) := by
  have hmeas : AEStronglyMeasurable (φ : G → ℂ) (hardySobolevMeasure mod τ hτ μ₁ α s) :=
    φ.continuous.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas, hardySobolevMeasure_def,
    integrable_withDensity_iff
      ((continuous_hardySobolevWeight mod α s).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (ExpSchwartzModulated.integrable_norm_sq_mul_hardySobolevWeight φ μ₁ hα s).congr
    (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hardySobolevWeight_pos mod α s g).le]

private lemma integrable_exp_neg_abs_modulated (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] :
    Integrable (fun x : G ↦ Real.exp (-|Real.log (normVal mod x)|))
      (modulatedHaarMeasure mod τ hτ μ₁) := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_posReal
  have : SecondCountableTopology ℝ≥0ˣ := secondCountableTopology_posReal
  have : BorelSpace (normOneSubgroup mod × ℝ≥0ˣ) := inferInstance
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  let e := (splittingEquiv mod τ hτ).symm.toHomeomorph.toMeasurableEquiv
  change Integrable _ (Measure.map e (μ₁.prod posRealHaarMeasure))
  rw [integrable_map_equiv]
  have hposReal : Integrable (fun t : ℝ≥0ˣ ↦ Real.exp (-|Real.log ((t : ℝ≥0) : ℝ)|))
      posRealHaarMeasure := by
    let eR : Multiplicative ℝ ≃ᵐ ℝ≥0ˣ := posRealExpEquiv.toHomeomorph.toMeasurableEquiv
    let μR : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
    have hdef : posRealHaarMeasure = Measure.map eR μR := by
      have hmap : Measure.map (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) (volume : Measure ℝ) =
          μR := Measure.map_id
      change Measure.map posRealExpEquiv
          (Measure.map Multiplicative.ofAdd (volume : Measure ℝ)) = _
      rw [hmap]; rfl
    rw [hdef, integrable_map_equiv]
    exact (TauCeti.integrable_exp_neg_mul_abs (a := 1) one_pos).congr
      (Eventually.of_forall fun u : Multiplicative ℝ ↦ by
        change Real.exp (-(1 * |u.toAdd|)) =
          Real.exp (-|Real.log ((posRealExpEquiv u : ℝ≥0) : ℝ)|)
        rw [one_mul, coe_posRealExpEquiv_apply, Real.log_exp])
  have hmeas : AEStronglyMeasurable
      (fun p : normOneSubgroup mod × ℝ≥0ˣ ↦ Real.exp (-|Real.log ((p.2 : ℝ≥0) : ℝ)|))
      (μ₁.prod posRealHaarMeasure) :=
    (Real.continuous_exp.comp ((Real.continuousOn_log.comp_continuous
      (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_snd))
      fun p ↦ (NNReal.coe_pos.mpr (Units.ne_zero p.2).bot_lt).ne').abs.neg)).aestronglyMeasurable
  have hprod : Integrable
      (fun p : normOneSubgroup mod × ℝ≥0ˣ ↦ Real.exp (-|Real.log ((p.2 : ℝ≥0) : ℝ)|))
      (μ₁.prod posRealHaarMeasure) :=
    (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall fun _ ↦ hposReal, by simp⟩
  refine hprod.congr (Eventually.of_forall fun ⟨g, t⟩ ↦ ?_)
  have hmod : normVal mod ((g : G) * τ t) = ((t : ℝ≥0) : ℝ) := by
    rw [normVal_mul, normVal_eq_one_of_mem_normOneSubgroup mod g.2, one_mul, normVal_def, hτ t]
  simp [e, splittingEquiv_symm_apply, hmod]

private lemma memLp_domFun_hardySobolev (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    (α s : ℝ) (M₀ : ℕ) {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hW : ∀ g : G, hardySobolevWeight mod α s g ≤
      Cw * Real.exp ((M₀ : ℝ) * |Real.log (normVal mod g)|)) :
    MemLp (fun g : G ↦ Real.exp (-((M₀ + 1 : ℕ) : ℝ) * |Real.log (normVal mod g)|))
      2 (hardySobolevMeasure mod τ hτ μ₁ α s) := by
  let N : ℕ := M₀ + 1
  let dom : G → ℝ := fun g ↦ Real.exp (-(N : ℝ) * |Real.log (normVal mod g)|)
  have hcont : Continuous dom := Real.continuous_exp.comp
    (continuous_const.mul ((Real.continuousOn_log.comp_continuous (continuous_normVal mod)
      (normVal_ne_zero mod)).abs))
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable, hardySobolevMeasure_def,
    integrable_withDensity_iff
      ((continuous_hardySobolevWeight mod α s).measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hmeas_w : Measurable (fun g ↦ (ENNReal.ofReal (hardySobolevWeight mod α s g)).toReal) :=
    (continuous_hardySobolevWeight mod α s).measurable.ennreal_ofReal.ennreal_toReal
  refine ((integrable_exp_neg_abs_modulated mod τ hτ μ₁).const_mul Cw).mono'
    (((hcont.norm.pow 2).measurable.mul hmeas_w).aestronglyMeasurable) ?_
  · refine Eventually.of_forall fun g ↦ ?_
    have hpos_w : 0 ≤ hardySobolevWeight mod α s g := (hardySobolevWeight_pos mod α s g).le
    rw [ENNReal.toReal_ofReal hpos_w, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) hpos_w)]
    have hnorm : ‖dom g‖ ^ 2 = Real.exp (-(2 * (N : ℝ)) * |Real.log (normVal mod g)|) := by
      dsimp only [dom]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
      congr 1; ring
    rw [hnorm]
    calc Real.exp (-(2 * (N : ℝ)) * |Real.log (normVal mod g)|) * hardySobolevWeight mod α s g
        ≤ Real.exp (-(2 * (N : ℝ)) * |Real.log (normVal mod g)|) *
            (Cw * Real.exp ((M₀ : ℝ) * |Real.log (normVal mod g)|)) :=
          mul_le_mul_of_nonneg_left (hW g) (Real.exp_pos _).le
      _ ≤ Cw * Real.exp (-|Real.log (normVal mod g)|) := by
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCw
          have hM : (M₀ : ℝ) + 1 = (N : ℝ) := by push_cast [N]; ring
          have hu : 0 ≤ |Real.log (normVal mod g)| := abs_nonneg _
          nlinarith

end BorelDom

section SectionIndep

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Section independence of `hardySobolevMeasure`**: when `G` is second-countable, the
weighted measure does not depend on the choice of continuous homomorphic section `τ`. -/
theorem hardySobolevMeasure_eq_of_section [SecondCountableTopology G]
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ₁ τ₂ : ℝ≥0ˣ →ₜ* G) (hτ₁ : Function.RightInverse τ₁ mod)
    (hτ₂ : Function.RightInverse τ₂ mod) (μ₁ : Measure (normOneSubgroup mod))
    [μ₁.IsHaarMeasure] (α s : ℝ) :
    hardySobolevMeasure mod τ₁ hτ₁ μ₁ α s = hardySobolevMeasure mod τ₂ hτ₂ μ₁ α s := by
  rw [hardySobolevMeasure_def, hardySobolevMeasure_def,
    modulatedHaarMeasure_eq_of_section mod τ₁ τ₂ hτ₁ hτ₂ μ₁]

end SectionIndep

section Embedding

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma norm_expModStep_le_seminorm_mul_exp {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    {τ : ℝ≥0ˣ →ₜ* G} (hτ : Function.RightInverse τ mod)
    {S : Finset (PontryaginDual (normOneSubgroup mod))}
    (φ : ExpSchwartzModulatedStep mod τ hτ S) (N : ℕ) (x : G) :
    ‖φ x‖ ≤ (∑' ω : fgSubgroup S, ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹) *
        expModStepSeminorm mod τ hτ S (S.card + 2) N 0 φ *
        Real.exp (-(N : ℝ) * |Real.log (normVal mod x)|) := by
  let u : ℝ := Real.log (normVal mod x)
  have hsumW := summable_inv_one_add_wordLen_pow S (p := S.card + 2) le_rfl
  rw [φ.isStep.fourierInversion hτ x]
  have hnorm_sum : Summable (fun ω : PontryaginDual (normOneSubgroup mod) ↦
      ‖fiberFourierMode mod τ φ ω u * (ω (splittingEquiv mod τ hτ x).1 : ℂ)‖) :=
    (φ.isStep.summable_norm_fiberFourierMode u).congr fun ω ↦ by
      rw [norm_mul, Circle.norm_coe, mul_one]
  have hle1 : ‖∑' ω : PontryaginDual (normOneSubgroup mod),
        fiberFourierMode mod τ φ ω u * (ω (splittingEquiv mod τ hτ x).1 : ℂ)‖ ≤
      ∑' ω : PontryaginDual (normOneSubgroup mod), ‖fiberFourierMode mod τ φ ω u‖ :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans_eq <|
      tsum_congr fun ω ↦ by rw [norm_mul, Circle.norm_coe, mul_one]
  have hsupp : Function.support
      (fun ω : PontryaginDual (normOneSubgroup mod) ↦ ‖fiberFourierMode mod τ φ ω u‖) ⊆
      (fgSubgroup S : Set (PontryaginDual (normOneSubgroup mod))) := fun ω hω ↦ by
    by_contra hnot
    exact hω (by change ‖fiberFourierMode mod τ φ ω u‖ = 0; rw [φ.isStep.2.1 ω hnot u, norm_zero])
  have hsub_sum : Summable (fun ω : fgSubgroup S ↦ ‖fiberFourierMode mod τ φ (ω : _) u‖) :=
    let ⟨L, hL⟩ := φ.isStep.summable_norm_fiberFourierMode u
    ⟨L, (hasSum_subtype_iff_of_support_subset hsupp).mpr hL⟩
  let A : ℝ := expModStepSeminorm mod τ hτ S (S.card + 2) N 0 φ
  calc ‖∑' ω : PontryaginDual (normOneSubgroup mod),
          fiberFourierMode mod τ φ ω u * (ω (splittingEquiv mod τ hτ x).1 : ℂ)‖
      ≤ ∑' ω : fgSubgroup S, ‖fiberFourierMode mod τ φ (ω : _) u‖ := by
          rw [← tsum_subtype_eq_of_support_subset hsupp] at hle1; exact hle1
    _ ≤ ∑' ω : fgSubgroup S, (A * Real.exp (-(N : ℝ) * |u|)) *
          ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹ := by
          refine hsub_sum.tsum_le_tsum (fun ω ↦ ?_) (hsumW.mul_left _)
          have hp : (0 : ℝ) < (1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2) := by positivity
          have hb := weight_mul_norm_iteratedDeriv_le_expModStepSeminorm φ (S.card + 2) N 0 ω u
          rw [iteratedDeriv_zero] at hb
          have hexp1 : Real.exp ((N : ℝ) * |u|) * Real.exp (-(N : ℝ) * |u|) = 1 := by
            rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
          calc ‖fiberFourierMode mod τ φ (ω : _) u‖
              = (((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2) * Real.exp ((N : ℝ) * |u|) *
                    ‖fiberFourierMode mod τ φ (ω : _) u‖) *
                  Real.exp (-(N : ℝ) * |u|)) *
                  ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹ := by
                  calc ‖fiberFourierMode mod τ φ (ω : _) u‖
                      = 1 * 1 * ‖fiberFourierMode mod τ φ (ω : _) u‖ := by ring
                    _ = (((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2) *
                            ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹) *
                          (Real.exp ((N : ℝ) * |u|) * Real.exp (-(N : ℝ) * |u|))) *
                          ‖fiberFourierMode mod τ φ (ω : _) u‖ := by
                          rw [mul_inv_cancel₀ hp.ne', hexp1]
                    _ = _ := by ring
            _ ≤ (A * Real.exp (-(N : ℝ) * |u|)) *
                  ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹ := by
                  gcongr
    _ = (∑' ω : fgSubgroup S, ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹) * A *
          Real.exp (-(N : ℝ) * |u|) := by
          rw [tsum_mul_left]; ring

namespace ExpSchwartzModulated

/-- **Continuous Hardy–Sobolev embedding** ($S_E(G) \hookrightarrow W_{[-\alpha,\alpha]}^{s,2}(G)$):
canonical continuous `ℂ`-linear map from `ExpSchwartzModulated mod τ hτ` into
`HardySobolevSpace mod τ hτ μ₁ α s`. -/
def toHardySobolevCLM
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    ExpSchwartzModulated mod τ hτ →L[ℂ] HardySobolevSpace mod τ hτ μ₁ α s :=
  let f : ExpSchwartzModulated mod τ hτ →ₗ[ℂ] HardySobolevSpace mod τ hτ μ₁ α s :=
    { toFun := fun φ ↦ (memLp_hardySobolevMeasure φ μ₁ hα s).toLp (φ : G → ℂ)
      map_add' := fun φ₁ φ₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_hardySobolevMeasure (φ₁ + φ₂) μ₁ hα s).coeFn_toLp,
          (memLp_hardySobolevMeasure φ₁ μ₁ hα s).coeFn_toLp,
          (memLp_hardySobolevMeasure φ₂ μ₁ hα s).coeFn_toLp,
          Lp.coeFn_add ((memLp_hardySobolevMeasure φ₁ μ₁ hα s).toLp (φ₁ : G → ℂ))
            ((memLp_hardySobolevMeasure φ₂ μ₁ hα s).toLp (φ₂ : G → ℂ))]
          with x h12 h1 h2 hadd
        rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
      map_smul' := fun c φ ↦ Lp.ext <| by
        filter_upwards [(memLp_hardySobolevMeasure (c • φ) μ₁ hα s).coeFn_toLp,
          (memLp_hardySobolevMeasure φ μ₁ hα s).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_hardySobolevMeasure φ μ₁ hα s).toLp (φ : G → ℂ))]
          with x hcf hφ hsmul
        simp only [RingHom.id_apply]
        rw [hcf, hsmul, Pi.smul_apply, hφ]; rfl }
  { __ := f
    cont := by
      refine (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
        (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦
          (ofStep S).restrictScalars ℝ) f).mpr fun S ↦ ?_
      obtain ⟨M₀, Cw, hCw, hW⟩ := hardySobolevWeight_le_exp_bound mod hα s
      let N : ℕ := M₀ + 1
      let dom : G → ℝ := fun g ↦ Real.exp (-(N : ℝ) * |Real.log (normVal mod g)|)
      have hdom := memLp_domFun_hardySobolev mod τ hτ μ₁ α s M₀ hCw hW
      let CS : ℝ := ∑' ω : fgSubgroup S, ((1 + (wordLen S (ω : _) : ℝ)) ^ (S.card + 2))⁻¹
      let K : ℝ := CS * ‖hdom.toLp dom‖
      refine (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm (mod := mod) (τ := τ)
        (hτ := hτ) (S := S)).continuous_of_isBounded (norm_withSeminorms ℂ _)
        (f.comp (ofStep S)) fun _ ↦ ⟨{(S.card + 2, N, 0)}, K.toNNReal, fun φ ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton, FunLike.coe_smul, NNReal.smul_def,
        coe_normSeminorm]
      change ‖(memLp_hardySobolevMeasure (ofStep S φ) μ₁ hα s).toLp (ofStep S φ : G → ℂ)‖ ≤ _
      rw [MeasureTheory.Lp.norm_toLp]
      let A : ℝ := CS * expModStepSeminorm mod τ hτ S (S.card + 2) N 0 φ
      have hA0 : 0 ≤ A := mul_nonneg (tsum_nonneg fun _ ↦ by positivity) (apply_nonneg _ _)
      have hpt : ∀ x : G, ‖(ofStep S φ : G → ℂ) x‖ ≤ A * dom x := fun x ↦ by
        simpa [A, CS, dom, mul_assoc] using norm_expModStep_le_seminorm_mul_exp hτ φ N x
      have heLp : eLpNorm (ofStep S φ : G → ℂ) 2 (hardySobolevMeasure mod τ hτ μ₁ α s) ≤
          ENNReal.ofReal A * eLpNorm dom 2 (hardySobolevMeasure mod τ hτ μ₁ α s) := by
        calc eLpNorm (ofStep S φ : G → ℂ) 2 (hardySobolevMeasure mod τ hτ μ₁ α s)
            ≤ eLpNorm (fun x ↦ A * dom x) 2 (hardySobolevMeasure mod τ hτ μ₁ α s) :=
              eLpNorm_mono_real (ofStep S φ).continuous.aestronglyMeasurable hpt
          _ = ENNReal.ofReal A * eLpNorm dom 2 (hardySobolevMeasure mod τ hτ μ₁ α s) := by
              rw [show (fun x ↦ A * dom x) = A • dom from rfl, eLpNorm_const_smul,
                Real.eNorm_eq_ofReal_abs, abs_of_nonneg hA0]
      have hfin : ENNReal.ofReal A * eLpNorm dom 2 (hardySobolevMeasure mod τ hτ μ₁ α s) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdom.eLpNorm_ne_top
      calc (eLpNorm (ofStep S φ : G → ℂ) 2 (hardySobolevMeasure mod τ hτ μ₁ α s)).toReal
          ≤ (ENNReal.ofReal A * eLpNorm dom 2 (hardySobolevMeasure mod τ hτ μ₁ α s)).toReal :=
            ENNReal.toReal_mono hfin heLp
        _ = A * ‖hdom.toLp dom‖ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0, MeasureTheory.Lp.norm_toLp]
        _ = K * expModStepSeminorm mod τ hτ S (S.card + 2) N 0 φ := by dsimp only [A, K]; ring
        _ ≤ (K.toNNReal : ℝ) * expModStepSeminorm mod τ hτ S (S.card + 2) N 0 φ :=
            mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (apply_nonneg _ _) }

omit [LocallyCompactSpace G] [T2Space G] in
/-- Evaluation formula for `ExpSchwartzModulated.toHardySobolevCLM`. -/
@[simp]
theorem toHardySobolevCLM_apply
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {α : ℝ} (hα : 0 ≤ α) (s : ℝ) (φ : ExpSchwartzModulated mod τ hτ) :
    toHardySobolevCLM mod τ hτ μ₁ hα s φ =
      (memLp_hardySobolevMeasure φ μ₁ hα s).toLp (φ : G → ℂ) :=
  rfl

omit [LocallyCompactSpace G] [T2Space G] in
/-- Almost-everywhere equality between `toHardySobolevCLM mod τ hτ μ₁ hα s φ` and `φ`. -/
theorem toHardySobolevCLM_ae_eq
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {α : ℝ} (hα : 0 ≤ α) (s : ℝ) (φ : ExpSchwartzModulated mod τ hτ) :
    (toHardySobolevCLM mod τ hτ μ₁ hα s φ : G → ℂ) =ᵐ[hardySobolevMeasure mod τ hτ μ₁ α s]
      φ :=
  (memLp_hardySobolevMeasure φ μ₁ hα s).coeFn_toLp

end ExpSchwartzModulated

end Embedding

end HardySobolev

/-! ### Countability of compact-group Pontryagin duals -/

section DualCountability

private lemma countable_of_discrete_secondCountable (X : Type*)
    [TopologicalSpace X] [DiscreteTopology X] [SecondCountableTopology X] :
    Countable X := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
  have hsub : (Set.univ : Set X) ⊆ D := fun x _ ↦ by
    obtain ⟨y, hyx, hyD⟩ := hDd.inter_open_nonempty {x} (isOpen_discrete _) ⟨x, rfl⟩
    rw [Set.mem_singleton_iff] at hyx
    exact hyx ▸ hyD
  exact Set.countable_univ_iff.mp (hDc.mono hsub)

/-- For a second-countable modulated LCA group `G`, the Pontryagin dual of the compact norm-one
subgroup `normOneSubgroup mod` is countable. -/
theorem countable_pontryaginDual_normOneSubgroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G]
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] :
    Countable (PontryaginDual (normOneSubgroup mod)) := by
  have : CompactSpace (normOneSubgroup mod) := instCompactSpaceNormOneSubgroup mod
  have : LocallyCompactSpace (normOneSubgroup mod) := inferInstance
  have : SecondCountableTopology (normOneSubgroup mod) :=
    IsInducing.subtypeVal.secondCountableTopology
  exact countable_of_discrete_secondCountable _

/-- For a second-countable modulated LCA group `G` and `γ : G` with `1 < normVal mod γ`, the
Pontryagin dual of the compact quotient `G ⧸ gammaSubgroup γ` is countable. -/
theorem countable_pontryaginDual_gammaQuotient {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] {γ : G} (hγ : 1 < normVal mod γ) :
    Countable (PontryaginDual (G ⧸ gammaSubgroup γ)) := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  have : LocallyCompactSpace (G ⧸ gammaSubgroup γ) := inferInstance
  have : SecondCountableTopology (G ⧸ gammaSubgroup γ) :=
    (QuotientGroup.isOpenQuotientMap_mk (N := gammaSubgroup γ)).secondCountableTopology
  exact countable_of_discrete_secondCountable _

end DualCountability

/-! ### Continuous quasi-character parametrization and holomorphicity -/

section QuasiCharacterParam

/-- Construct a continuous quasi-character `G →ₜ* ℂˣ` from a unitary character `χ : PontryaginDual
G` and a complex exponent `s : ℂ`, via `x ↦ (χ x : ℂ) * exp (s * log (normVal mod x))`. -/
def quasiCharOf {G : Type*} [CommGroup G] [TopologicalSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) (χ : PontryaginDual G) (s : ℂ) : G →ₜ* ℂˣ :=
  ({ toFun := fun z ↦ Units.mk0 (z : ℂ) (Circle.coe_ne_zero z)
     map_one' := Units.ext rfl
     map_mul' := fun _ _ ↦ Units.ext rfl
     continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val } :
      Circle →ₜ* ℂˣ).comp χ *
    ((posRealQuasiChar s).comp mod)

/-- Complex-valued evaluation formula for `quasiCharOf`. -/
@[simp]
theorem coe_quasiCharOf_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) (χ : PontryaginDual G) (s : ℂ) (x : G) :
    (quasiCharOf mod χ s x : ℂ) =
      (χ x : ℂ) * Complex.exp (s * Real.log (normVal mod x)) :=
  rfl

private lemma continuous_posRealQuasiChar : Continuous posRealQuasiChar := by
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
  refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
  change Continuous fun p : ℂ × ℝ≥0ˣ ↦
    Complex.exp (p.1 * Real.log ((p.2 : ℝ≥0) : ℝ))
  refine Complex.continuous_exp.comp (continuous_fst.mul (Complex.continuous_ofReal.comp ?_))
  exact Real.continuousOn_log.comp_continuous (NNReal.continuous_coe.comp
    (Units.continuous_val.comp continuous_snd)) fun p ↦
      (NNReal.coe_pos.mpr (Units.ne_zero p.2).bot_lt).ne'

private lemma quasiChar_normOne_mem_sphere {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (Ψ : G →ₜ* ℂˣ) (k : normOneSubgroup mod) :
    (Ψ (k : G) : ℂ) ∈ Submonoid.unitSphere ℂ := by
  obtain ⟨p, hp, _⟩ := existsUnique_quasiChar_factor mod τ hτ χLift hχ Ψ
  have hk := hp (k : G)
  rw [(mem_normOneSubgroup_iff mod).mp k.2, map_one, Units.val_one, mul_one] at hk
  change (Ψ (k : G) : ℂ) ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, hk]
  exact Circle.norm_coe _

private def quasiCharOmega {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (Ψ : G →ₜ* ℂˣ) : PontryaginDual (normOneSubgroup mod) where
  toFun k := ⟨(Ψ (k : G) : ℂ), quasiChar_normOne_mem_sphere mod τ hτ χLift hχ Ψ k⟩
  map_one' := Circle.ext (by simp)
  map_mul' k₁ k₂ := Circle.ext (by
    change (Ψ ((k₁ * k₂ : normOneSubgroup mod) : G) : ℂ) = (Ψ (k₁ : G) : ℂ) * (Ψ (k₂ : G) : ℂ)
    simp)
  continuous_toFun :=
    (Units.continuous_val.comp (Ψ.continuous.comp continuous_subtype_val)).subtype_mk _

private lemma quasiCharOmega_eq {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    {Ψ : G →ₜ* ℂˣ} {ω₀ : PontryaginDual (normOneSubgroup mod)} {s₀ : ℂ}
    (hspec : ∀ x : G, (Ψ x : ℂ) = (χLift ω₀ x : ℂ) * (posRealQuasiChar s₀ (mod x) : ℂ)) :
    quasiCharOmega mod τ hτ χLift hχ Ψ = ω₀ :=
  PontryaginDual.ext fun k ↦ Circle.ext <| by
    have hk := hspec (k : G)
    rw [(mem_normOneSubgroup_iff mod).mp k.2, map_one, Units.val_one, mul_one] at hk
    have hχk := congrArg (fun z : Circle ↦ (z : ℂ)) (DFunLike.congr_fun (hχ ω₀) k)
    rw [restrictNormOne_apply] at hχk
    exact hk.trans hχk

private def quasiCharSigma {G : Type*} [CommGroup G] [TopologicalSpace G]
    (τ : ℝ≥0ˣ →ₜ* G) (Ψ : G →ₜ* ℂˣ) : ℝ :=
  Real.log ‖(Ψ (τ (posRealExpEquiv (Multiplicative.ofAdd (1 : ℝ)))) : ℂ)‖

private lemma quasiCharSigma_eq {G : Type*} [CommGroup G] [TopologicalSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    {Ψ : G →ₜ* ℂˣ} {ω₀ : PontryaginDual (normOneSubgroup mod)} {s₀ : ℂ}
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hspec : ∀ x : G, (Ψ x : ℂ) = (χLift ω₀ x : ℂ) * (posRealQuasiChar s₀ (mod x) : ℂ)) :
    quasiCharSigma τ Ψ = s₀.re := by
  let e1 : ℝ≥0ˣ := posRealExpEquiv (Multiplicative.ofAdd (1 : ℝ))
  have hτ1 := hspec (τ e1)
  rw [hτ e1] at hτ1
  have hnorm : ‖(Ψ (τ e1) : ℂ)‖ = Real.exp s₀.re := by
    rw [hτ1, norm_mul, Circle.norm_coe, one_mul, coe_posRealQuasiChar_apply,
      coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp, Complex.norm_exp,
      Complex.ofReal_one, mul_one]
  dsimp only [quasiCharSigma]; rw [hnorm, Real.log_exp]

private lemma quasiCharEta_mem {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (Ψ : G →ₜ* ℂˣ) (t : ℝ≥0ˣ) :
    (Ψ (τ t) : ℂ) * (χLift (quasiCharOmega mod τ hτ χLift hχ Ψ) (τ t) : ℂ)⁻¹ *
      (Real.exp (-(quasiCharSigma τ Ψ * Real.log ((t : ℝ≥0) : ℝ))) : ℂ) ∈
        Submonoid.unitSphere ℂ := by
  rcases existsUnique_quasiChar_factor mod τ hτ χLift hχ Ψ with ⟨⟨ω₀, s₀⟩, hspec, _⟩
  dsimp only at hspec
  have hωeq := quasiCharOmega_eq mod τ hτ χLift hχ hspec
  have hσeq := quasiCharSigma_eq mod τ hτ χLift hspec
  have hspec_t := hspec (τ t)
  rw [hτ t, coe_posRealQuasiChar_apply] at hspec_t
  have hcancel : (χLift ω₀ (τ t) : ℂ) * (χLift ω₀ (τ t) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Circle.coe_ne_zero _)
  have ht_val : (Ψ (τ t) : ℂ) * (χLift (quasiCharOmega mod τ hτ χLift hχ Ψ) (τ t) : ℂ)⁻¹ *
      (Real.exp (-(quasiCharSigma τ Ψ * Real.log ((t : ℝ≥0) : ℝ))) : ℂ) =
      Complex.exp (Complex.I * s₀.im * Real.log ((t : ℝ≥0) : ℝ)) := by
    rw [hωeq, hspec_t]
    calc (χLift ω₀ (τ t) : ℂ) * Complex.exp (s₀ * Real.log ((t : ℝ≥0) : ℝ)) *
          (χLift ω₀ (τ t) : ℂ)⁻¹ *
          (Real.exp (-(quasiCharSigma τ Ψ * Real.log ((t : ℝ≥0) : ℝ))) : ℂ)
        = ((χLift ω₀ (τ t) : ℂ) * (χLift ω₀ (τ t) : ℂ)⁻¹) *
            (Complex.exp (s₀ * Real.log ((t : ℝ≥0) : ℝ)) *
              Complex.exp ((-(quasiCharSigma τ Ψ * Real.log ((t : ℝ≥0) : ℝ)) : ℝ) : ℂ)) := by
          rw [Complex.ofReal_exp]; ring
      _ = Complex.exp (Complex.I * s₀.im * Real.log ((t : ℝ≥0) : ℝ)) := by
          rw [hcancel, one_mul, ← Complex.exp_add]
          congr 1
          conv_lhs => rw [← Complex.re_add_im s₀, hσeq]
          push_cast; ring
  change _ ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, ht_val,
    show Complex.I * s₀.im * (Real.log ((t : ℝ≥0) : ℝ) : ℂ) =
      ((s₀.im * Real.log ((t : ℝ≥0) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private def quasiCharEta {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (Ψ : G →ₜ* ℂˣ) : PontryaginDual ℝ≥0ˣ where
  toFun t := ⟨_, quasiCharEta_mem mod τ hτ χLift hχ Ψ t⟩
  map_one' := Circle.ext (by simp [quasiCharSigma])
  map_mul' t₁ t₂ := Circle.ext <| by
    have h1 : ((t₁ : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (Units.ne_zero t₁).bot_lt).ne'
    have h2 : ((t₂ : ℝ≥0) : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (Units.ne_zero t₂).bot_lt).ne'
    change (Ψ (τ (t₁ * t₂)) : ℂ) *
      (χLift (quasiCharOmega mod τ hτ χLift hχ Ψ) (τ (t₁ * t₂)) : ℂ)⁻¹ *
      (Real.exp (-(quasiCharSigma τ Ψ * Real.log (((t₁ * t₂ : ℝ≥0ˣ) : ℝ≥0) : ℝ))) : ℂ) =
      ((Ψ (τ t₁) : ℂ) * (χLift (quasiCharOmega mod τ hτ χLift hχ Ψ) (τ t₁) : ℂ)⁻¹ *
        (Real.exp (-(quasiCharSigma τ Ψ * Real.log ((t₁ : ℝ≥0) : ℝ))) : ℂ)) *
      ((Ψ (τ t₂) : ℂ) * (χLift (quasiCharOmega mod τ hτ χLift hχ Ψ) (τ t₂) : ℂ)⁻¹ *
        (Real.exp (-(quasiCharSigma τ Ψ * Real.log ((t₂ : ℝ≥0) : ℝ))) : ℂ))
    simp only [map_mul, Units.val_mul, NNReal.coe_mul, Real.log_mul h1 h2, Circle.coe_mul,
      mul_inv, mul_add, neg_add, Real.exp_add, Complex.ofReal_mul]
    ring
  continuous_toFun := by
    refine (((Units.continuous_val.comp (Ψ.continuous.comp τ.continuous)).mul
      ((continuous_subtype_val.comp
        ((χLift (quasiCharOmega mod τ hτ χLift hχ Ψ)).continuous.comp τ.continuous)).inv₀
        fun _ ↦ Circle.coe_ne_zero _)).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (Real.continuousOn_log.comp_continuous
          (NNReal.continuous_coe.comp Units.continuous_val)
          fun t ↦ (NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt).ne')).neg))).subtype_mk
      (quasiCharEta_mem mod τ hτ χLift hχ Ψ)

private def quasiCharS {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (Ψ : G →ₜ* ℂˣ) : ℂ :=
  (quasiCharSigma τ Ψ : ℂ) +
    Complex.I * ((posRealCharEquiv.symm (quasiCharEta mod τ hτ χLift hχ Ψ)).toAdd : ℂ)

private lemma quasiCharFactor_eq {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (Ψ : G →ₜ* ℂˣ) (x : G) :
    (Ψ x : ℂ) = (quasiCharOf mod (χLift (quasiCharOmega mod τ hτ χLift hχ Ψ))
      (quasiCharS mod τ hτ χLift hχ Ψ) x : ℂ) := by
  rcases existsUnique_quasiChar_factor mod τ hτ χLift hχ Ψ with ⟨⟨ω₀, s₀⟩, hspec, _⟩
  dsimp only at hspec
  have hωeq := quasiCharOmega_eq mod τ hτ χLift hχ hspec
  have hσeq := quasiCharSigma_eq mod τ hτ χLift hspec
  have hηeq : quasiCharEta mod τ hτ χLift hχ Ψ = posRealChar s₀.im :=
    PontryaginDual.ext fun t ↦ Circle.ext <| by
      have hspec_t := hspec (τ t); rw [hτ t, coe_posRealQuasiChar_apply] at hspec_t
      have hcancel : (χLift ω₀ (τ t) : ℂ) * (χLift ω₀ (τ t) : ℂ)⁻¹ = 1 :=
        mul_inv_cancel₀ (Circle.coe_ne_zero _)
      change (Ψ (τ t) : ℂ) * (χLift (quasiCharOmega mod τ hτ χLift hχ Ψ) (τ t) : ℂ)⁻¹ *
        (Real.exp (-(quasiCharSigma τ Ψ * Real.log ((t : ℝ≥0) : ℝ))) : ℂ) = _
      rw [hωeq, hspec_t, coe_posRealChar_apply]
      calc (χLift ω₀ (τ t) : ℂ) * Complex.exp (s₀ * Real.log ((t : ℝ≥0) : ℝ)) *
            (χLift ω₀ (τ t) : ℂ)⁻¹ *
            (Real.exp (-(quasiCharSigma τ Ψ * Real.log ((t : ℝ≥0) : ℝ))) : ℂ)
          = ((χLift ω₀ (τ t) : ℂ) * (χLift ω₀ (τ t) : ℂ)⁻¹) *
              (Complex.exp (s₀ * Real.log ((t : ℝ≥0) : ℝ)) *
                Complex.exp ((-(quasiCharSigma τ Ψ * Real.log ((t : ℝ≥0) : ℝ)) : ℝ) : ℂ)) := by
            rw [Complex.ofReal_exp]; ring
        _ = Complex.exp (Complex.I * (s₀.im : ℂ) * (Real.log ((t : ℝ≥0) : ℝ) : ℂ)) := by
            rw [hcancel, one_mul, ← Complex.exp_add]
            congr 1
            conv_lhs => rw [← Complex.re_add_im s₀, hσeq]
            push_cast; ring
  have hseq : quasiCharS mod τ hτ χLift hχ Ψ = s₀ := by
    dsimp only [quasiCharS]; rw [hσeq, hηeq]
    have him : (posRealCharEquiv.symm (posRealChar s₀.im)).toAdd = s₀.im :=
      congrArg Multiplicative.toAdd (posRealCharEquiv.symm_apply_apply (Multiplicative.ofAdd _))
    rw [him, mul_comm Complex.I _]; exact Complex.re_add_im s₀
  rw [hωeq, hseq]; exact hspec x

private lemma continuous_quasiCharOmega {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω) :
    Continuous (quasiCharOmega mod τ hτ χLift hχ) := by
  have : CompactSpace (normOneSubgroup mod) := instCompactSpaceNormOneSubgroup mod
  have : LocallyCompactSpace (normOneSubgroup mod) := inferInstance
  let subHom := TauCeti.ContinuousMonoidHom.subgroupSubtype (normOneSubgroup mod)
  refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
  refine Continuous.subtype_mk ?_ _
  refine Units.continuous_val.comp <|
    continuous_eval.comp <|
      (((ContinuousMonoidHom.isInducing_toContinuousMap (normOneSubgroup mod) ℂˣ).continuous.comp
        (ContinuousMonoidHom.continuous_comp_left subHom)).prodMap continuous_id)

private lemma continuous_quasiCharSigma {G : Type*} [CommGroup G] [TopologicalSpace G]
    (τ : ℝ≥0ˣ →ₜ* G) : Continuous (quasiCharSigma τ) :=
  let e1 : ℝ≥0ˣ := posRealExpEquiv (Multiplicative.ofAdd (1 : ℝ))
  Real.continuousOn_log.comp_continuous
    ((Units.continuous_val.comp ((continuous_eval_const (τ e1)).comp
      (ContinuousMonoidHom.isInducing_toContinuousMap G ℂˣ).continuous)).norm)
    fun Ψ ↦ norm_ne_zero_iff.mpr (Units.ne_zero (Ψ (τ e1)))

private lemma continuous_quasiCharS {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω) :
    Continuous (quasiCharS mod τ hτ χLift hχ) := by
  have hω_cont := continuous_quasiCharOmega mod τ hτ χLift hχ
  have hσ_cont := continuous_quasiCharSigma τ
  have hη_cont : Continuous (quasiCharEta mod τ hτ χLift hχ) := by
    have : LocallyCompactSpace ℝ≥0ˣ :=
      posRealExpEquiv.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
    have : CompactSpace (normOneSubgroup mod) := instCompactSpaceNormOneSubgroup mod
    have : LocallyCompactSpace (normOneSubgroup mod) := inferInstance
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : (G →ₜ* ℂˣ) × ℝ≥0ˣ ↦ (p.1 (τ p.2) : ℂ) :=
      Units.continuous_val.comp <| continuous_eval.comp <|
        (((ContinuousMonoidHom.isInducing_toContinuousMap ℝ≥0ˣ ℂˣ).continuous.comp
          (ContinuousMonoidHom.continuous_comp_left τ)).prodMap continuous_id)
    have h2 : Continuous fun p : (G →ₜ* ℂˣ) × ℝ≥0ˣ ↦
        (χLift (quasiCharOmega mod τ hτ χLift hχ p.1) (τ p.2) : ℂ)⁻¹ := by
      refine Continuous.inv₀ (continuous_subtype_val.comp ?_) (fun _ ↦ Circle.coe_ne_zero _)
      exact ((continuous_prod_of_discrete_left
          (f := fun p : PontryaginDual (normOneSubgroup mod) × ℝ≥0ˣ ↦ χLift p.1 (τ p.2))).mpr
        fun ω ↦ (χLift ω).continuous.comp τ.continuous).comp (hω_cont.prodMap continuous_id)
    have h3 : Continuous fun p : (G →ₜ* ℂˣ) × ℝ≥0ˣ ↦
        (Real.exp (-(quasiCharSigma τ p.1 * Real.log ((p.2 : ℝ≥0) : ℝ))) : ℂ) :=
      Complex.continuous_ofReal.comp <| Real.continuous_exp.comp
        ((hσ_cont.comp continuous_fst).mul (Real.continuousOn_log.comp_continuous
          (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_snd))
          fun p ↦ (NNReal.coe_pos.mpr (Units.ne_zero p.2).bot_lt).ne')).neg
    exact (h1.mul h2).mul h3
  exact (Complex.continuous_ofReal.comp hσ_cont).add
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_toAdd.comp (posRealCharEquiv.symm.continuous.comp hη_cont))))

end QuasiCharacterParam

end LocallyConvex.PeriodicSchauder

end

end

public section

noncomputable section

namespace LocallyConvex.PeriodicSchauder

section QuasiCharacterParam

/-- **Parametrization homeomorphism of continuous quasi-characters**: for a modulated group `G`
with continuous section `τ` and lift `χLift`, `(ω, s) ↦ quasiCharOf mod (χLift ω) s` is a
homeomorphism `PontryaginDual (normOneSubgroup mod) × ℂ ≃ₜ (G →ₜ* ℂˣ)`. -/
def quasiCharParamEquiv {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω) :
    PontryaginDual (normOneSubgroup mod) × ℂ ≃ₜ (G →ₜ* ℂˣ) where
  toFun p := quasiCharOf mod (χLift p.1) p.2
  invFun Ψ := (quasiCharOmega mod τ hτ χLift hχ Ψ, quasiCharS mod τ hτ χLift hχ Ψ)
  left_inv := fun ⟨ω, s⟩ ↦ by
    obtain ⟨_, _, huniq⟩ :=
      existsUnique_quasiChar_factor mod τ hτ χLift hχ (quasiCharOf mod (χLift ω) s)
    have h1 := huniq (ω, s) fun _ ↦ rfl
    have h2 := huniq
      (quasiCharOmega mod τ hτ χLift hχ (quasiCharOf mod (χLift ω) s),
        quasiCharS mod τ hτ χLift hχ (quasiCharOf mod (χLift ω) s))
      fun x ↦ by
        have h := quasiCharFactor_eq mod τ hτ χLift hχ (quasiCharOf mod (χLift ω) s) x
        rw [coe_quasiCharOf_apply] at h
        rw [coe_quasiCharOf_apply, h, coe_posRealQuasiChar_apply]; rfl
    exact h2.trans h1.symm
  right_inv Ψ := ContinuousMonoidHom.ext fun x ↦
    Units.ext (quasiCharFactor_eq mod τ hτ χLift hχ Ψ x).symm
  continuous_toFun := by
    have : CompactSpace (normOneSubgroup mod) := instCompactSpaceNormOneSubgroup mod
    let toUnits : Circle →ₜ* ℂˣ :=
      { toFun := fun z ↦ Units.mk0 (z : ℂ) (Circle.coe_ne_zero z)
        map_one' := Units.ext rfl
        map_mul' := fun _ _ ↦ Units.ext rfl
        continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val }
    have hcont1 : Continuous fun ω : PontryaginDual (normOneSubgroup mod) ↦
        toUnits.comp (χLift ω) := continuous_of_discreteTopology
    exact (hcont1.comp continuous_fst).mul
      ((ContinuousMonoidHom.continuous_comp_left mod).comp
        (continuous_posRealQuasiChar.comp continuous_snd))
  continuous_invFun :=
    (continuous_quasiCharOmega mod τ hτ χLift hχ).prodMk
      (continuous_quasiCharS mod τ hτ χLift hχ)

end QuasiCharacterParam

end LocallyConvex.PeriodicSchauder

end

end

@[expose] public section

noncomputable section

namespace LocallyConvex.PeriodicSchauder

section QuasiCharacterParam

/-- Forward evaluation formula for `quasiCharParamEquiv`. -/
@[simp]
theorem quasiCharParamEquiv_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (p : PontryaginDual (normOneSubgroup mod) × ℂ) :
    quasiCharParamEquiv mod τ hτ χLift hχ p = quasiCharOf mod (χLift p.1) p.2 := by
  rfl

/-- Inverse evaluation of `quasiCharParamEquiv` on `quasiCharOf mod (χLift ω) s`. -/
@[simp]
theorem quasiCharParamEquiv_symm_quasiCharOf {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (ω : PontryaginDual (normOneSubgroup mod)) (s : ℂ) :
    (quasiCharParamEquiv mod τ hτ χLift hχ).symm (quasiCharOf mod (χLift ω) s) = (ω, s) := by
  rw [← quasiCharParamEquiv_apply mod τ hτ χLift hχ (ω, s)]
  exact (quasiCharParamEquiv mod τ hτ χLift hχ).left_inv (ω, s)

/-- **Pure imaginary restriction**: at `s = i * y`, `quasiCharParamEquiv` agrees with the unitary
dual parametrization `dualParamEquiv`. -/
theorem quasiCharParamEquiv_pure_imag {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (ω : PontryaginDual (normOneSubgroup mod)) (y : ℝ) (x : G) :
    (quasiCharParamEquiv mod τ hτ χLift hχ (ω, Complex.I * (y : ℂ)) x : ℂ) =
      (dualParamEquiv mod τ hτ χLift hχ (ω, y) x : ℂ) := by
  rw [quasiCharParamEquiv_apply, coe_quasiCharOf_apply, dualParamEquiv_apply,
    PontryaginDual.mul_apply, PontryaginDual.map_apply, Circle.coe_mul, coe_posRealChar_apply]
  congr 1

/-- **Complex holomorphicity of quasi-characters**: `z ↦ (quasiCharOf mod χ z x : ℂ)` is complex
differentiable everywhere with derivative `log (normVal mod x) * (quasiCharOf mod χ s x : ℂ)`. -/
theorem hasDerivAt_quasiCharOf {G : Type*} [CommGroup G] [TopologicalSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) (χ : PontryaginDual G) (x : G) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (quasiCharOf mod χ z x : ℂ))
      ((Real.log (normVal mod x) : ℂ) * (quasiCharOf mod χ s x : ℂ)) s := by
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * (Real.log (normVal mod x) : ℂ)))
      (Complex.exp (s * (Real.log (normVal mod x) : ℂ)) * (Real.log (normVal mod x) : ℂ)) s := by
    simpa only [one_mul] using ((hasDerivAt_id' s).mul_const _).cexp
  simpa only [coe_quasiCharOf_apply, mul_left_comm, mul_comm, mul_assoc] using
    hd.const_mul (χ x : ℂ)

/-- Complex differentiability of `z ↦ (quasiCharParamEquiv ... (ω, z) x : ℂ)`. -/
theorem differentiable_quasiCharParam {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (ω : PontryaginDual (normOneSubgroup mod)) (x : G) :
    Differentiable ℂ (fun z : ℂ ↦ (quasiCharParamEquiv mod τ hτ χLift hχ (ω, z) x : ℂ)) :=
  fun s ↦ by
    simpa only [quasiCharParamEquiv_apply] using
      (hasDerivAt_quasiCharOf mod (χLift ω) x s).differentiableAt

/-- Smoothness (`C^∞`) of the unitary character family `y ↦ (dualParamEquiv ... (ω, y) x : ℂ)`
along the real frequency line. -/
theorem contDiff_dualParamEquiv_line {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (χLift : PontryaginDual (normOneSubgroup mod) → PontryaginDual G)
    (hχ : ∀ ω, restrictNormOne mod (χLift ω) = ω)
    (ω : PontryaginDual (normOneSubgroup mod)) (x : G) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ (dualParamEquiv mod τ hτ χLift hχ (ω, y) x : ℂ)) := by
  have hfun : (fun y : ℝ ↦ (dualParamEquiv mod τ hτ χLift hχ (ω, y) x : ℂ)) =
      fun y : ℝ ↦ (χLift ω x : ℂ) *
        Complex.exp (Complex.I * (Real.log (normVal mod x) : ℂ) * (y : ℂ)) := funext fun y ↦ by
    rw [dualParamEquiv_apply, PontryaginDual.mul_apply, PontryaginDual.map_apply, Circle.coe_mul,
      coe_posRealChar_apply, normVal_def]; congr 2; ring
  rw [hfun]
  exact contDiff_const.mul
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))

end QuasiCharacterParam

/-! ### Haar volume scaling on `normOneSubgroup mod` -/

section HaarVolumeScaling

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every Haar measure `μ₁` on the compact subgroup `normOneSubgroup mod` equals
`(μ₁ Set.univ) • TauCeti.haarProb (normOneSubgroup mod)`. -/
theorem normOneSubgroup_haar_eq_smul_haarProb
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] :
    μ₁ = (μ₁ Set.univ) • TauCeti.haarProb (normOneSubgroup mod) := by
  have : CompactSpace (normOneSubgroup mod) := instCompactSpaceNormOneSubgroup mod
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  let _ : ((μ₁ Set.univ) • TauCeti.haarProb (normOneSubgroup mod)).IsHaarMeasure :=
    Measure.IsHaarMeasure.smul _ (NeZero.ne _) (measure_ne_top μ₁ Set.univ)
  refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_
  rw [smul_apply, smul_eq_mul, measure_univ (μ := TauCeti.haarProb (normOneSubgroup mod)), mul_one]

/-- Volume scaling of `periodizeCharFun`: replacing an arbitrary Haar measure `μ₁` by
`TauCeti.haarProb (normOneSubgroup mod)` multiplies `periodizeCharFun` by `μ₁.real Set.univ`. -/
theorem periodizeCharFun_eq_smul_haarProb
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    (γ : G) (χ : PontryaginDual G) (φ : G → ℂ) (x : G) :
    periodizeCharFun mod μ₁ γ χ φ x =
      (μ₁.real Set.univ : ℂ) *
        periodizeCharFun mod (TauCeti.haarProb (normOneSubgroup mod)) γ χ φ x := by
  have : CompactSpace (normOneSubgroup mod) := inferInstance
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  rw [periodizeCharFun_def, periodizeCharFun_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  conv_lhs => rw [normOneSubgroup_haar_eq_smul_haarProb mod μ₁]
  rw [MeasureTheory.integral_smul_measure, ← measureReal_def, Complex.real_smul]

/-- Volume scaling of `periodizeCharQuot` with `μ₁.real Set.univ`. -/
theorem periodizeCharQuot_eq_smul_haarProb
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    (γ : G) (χ : PontryaginDual G) (φ : G → ℂ) (q : G ⧸ gammaSubgroup γ) :
    periodizeCharQuot mod μ₁ γ χ φ q =
      (μ₁.real Set.univ : ℂ) *
        periodizeCharQuot mod (TauCeti.haarProb (normOneSubgroup mod)) γ χ φ q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact periodizeCharFun_eq_smul_haarProb mod μ₁ γ χ φ x

/-- Volume scaling of the continuous linear operator `periodizeCharCLM` with `μ₁.real Set.univ`. -/
theorem periodizeCharCLM_eq_smul_haarProb [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) :
    let _ := t2Space_gammaQuotient mod hγ
    let _ := compactSpace_gammaQuotient mod hγ
    let _ := borelSpace_gammaQuotient mod hγ
    periodizeCharCLM mod τ hτ μ₁ hγ χ =
      (μ₁.real Set.univ : ℂ) •
        periodizeCharCLM mod τ hτ (TauCeti.haarProb (normOneSubgroup mod)) hγ χ := by
  let _ := t2Space_gammaQuotient mod hγ
  let _ := compactSpace_gammaQuotient mod hγ
  let _ := borelSpace_gammaQuotient mod hγ
  have : CompactSpace (normOneSubgroup mod) := instCompactSpaceNormOneSubgroup mod
  have hprob : (TauCeti.haarProb (normOneSubgroup mod)).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [periodizeCharCLM_eq_smul_isotypicProjCLM, smul_apply,
    periodizeCharCLM_eq_smul_isotypicProjCLM, hprob, Complex.ofReal_one, one_smul]

/-- Two Haar measures on `normOneSubgroup mod` with the same total mass induce identical
periodization operators `periodizeCharCLM`. -/
theorem periodizeCharCLM_eq_of_measureReal_univ_eq [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod] (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ μ₂ : Measure (normOneSubgroup mod)) {γ : G} (hγ : 1 < normVal mod γ)
    (χ : PontryaginDual G) (hvol : μ₁.real Set.univ = μ₂.real Set.univ) :
    periodizeCharCLM mod τ hτ μ₁ hγ χ = periodizeCharCLM mod τ hτ μ₂ hγ χ := by
  rw [periodizeCharCLM_eq_smul_haarProb mod τ hτ μ₁ hγ χ,
    periodizeCharCLM_eq_smul_haarProb mod τ hτ μ₂ hγ χ, hvol]

end HaarVolumeScaling

/-! ### Euler $N = 0$ seminorms and quotient sharpness -/

section EulerSharpness

/-- Lift a function `φ : ℝ≥0ˣ → ℂ` to `ℝ → ℂ`, extending by `0` on `(-∞, 0]`. -/
def liftPosRealFun (φ : ℝ≥0ˣ → ℂ) (t : ℝ) : ℂ :=
  if ht : 0 < t then
    φ (Units.mk0 ⟨t, ht.le⟩ (fun h ↦ ht.ne' (congrArg NNReal.toReal h)))
  else 0

/-- Positive-argument evaluation of `liftPosRealFun`. -/
theorem liftPosRealFun_pos {φ : ℝ≥0ˣ → ℂ} {t : ℝ} (ht : 0 < t) :
    liftPosRealFun φ t = φ (Units.mk0 ⟨t, ht.le⟩ (fun h ↦ ht.ne' (congrArg NNReal.toReal h))) :=
  dite_eq_left ht

/-- Evaluation of `liftPosRealFun` on positive-real unit coercions `((t : ℝ≥0) : ℝ)`. -/
@[simp]
theorem liftPosRealFun_coe_units (φ : ℝ≥0ˣ → ℂ) (t : ℝ≥0ˣ) :
    liftPosRealFun φ ((t : ℝ≥0) : ℝ) = φ t := by
  have ht : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt
  rw [liftPosRealFun_pos ht]; congr 2; ext; rfl

/-- Exact identification of the zero-exponential-weight seminorm `posRealExpSeminorm 0 k` with
the `k`-th Euler supremum seminorm `eulerSupSeminorm k` on `ℝ_{>0}`. -/
theorem posRealExpSeminorm_zero_eq_eulerSupSeminorm (k : ℕ)
    (φ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse) :
    posRealExpSeminorm 0 k φ = eulerSupSeminorm k (liftPosRealFun (φ : ℝ≥0ˣ → ℂ)) := by
  set f : ExpSchwartzReal := expSchwartzPosRealEquiv φ
  have hagree : ∀ t : ℝ, 0 < t → liftPosRealFun (φ : ℝ≥0ˣ → ℂ) t = f (Real.log t) := fun t ht ↦ by
    rw [liftPosRealFun_pos ht]
    change φ _ = φ (posRealExpEquiv (Multiplicative.ofAdd (Real.log t)))
    congr 1; apply Units.ext; apply NNReal.coe_injective
    rw [coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.exp_log ht]; rfl
  have hiter : ∀ j : ℕ, ∀ t : ℝ, 0 < t →
      iteratedEulerDeriv j (liftPosRealFun (φ : ℝ≥0ˣ → ℂ)) t =
        iteratedDeriv j f (Real.log t) := by
    intro j
    induction j with
    | zero => exact fun t ht ↦ by simpa using hagree t ht
    | succ j ih =>
      intro t ht
      rw [iteratedEulerDeriv_succ]
      have heq_nhds :
          iteratedEulerDeriv j (liftPosRealFun (φ : ℝ≥0ˣ → ℂ)) =ᶠ[𝓝 t]
            iteratedEulerDeriv j (fun y ↦ f (Real.log y)) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
        rw [ih x hx, iteratedEulerDeriv_comp_log j f.smooth hx]
      have hderiv : deriv (iteratedEulerDeriv j (liftPosRealFun (φ : ℝ≥0ˣ → ℂ))) t =
          deriv (iteratedEulerDeriv j (fun y ↦ f (Real.log y))) t := heq_nhds.deriv_eq
      change (t : ℂ) * deriv (iteratedEulerDeriv j (liftPosRealFun (φ : ℝ≥0ˣ → ℂ))) t = _
      rw [hderiv]; exact iteratedEulerDeriv_comp_log (j + 1) f.smooth ht
  rw [posRealExpSeminorm_apply, expSeminorm_apply, eulerSupSeminorm_def]
  let eExp : ℝ ≃ ℝ≥0ˣ :=
    (Multiplicative.ofAdd : ℝ ≃ Multiplicative ℝ).trans posRealExpEquiv.toEquiv
  rw [← eExp.iSup_comp]; refine iSup_congr fun u ↦ ?_
  have ht : (0 : ℝ) < ((eExp u : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.ne_zero _).bot_lt
  rw [hiter k _ ht]
  have hlog : Real.log ((eExp u : ℝ≥0) : ℝ) = u := by
    change Real.log ((posRealExpEquiv (Multiplicative.ofAdd u) : ℝ≥0) : ℝ) = u
    rw [coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp]
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul, hlog]; rfl

/-- Monotonicity of `posRealExpSeminorm` in the exponential decay order `N`. -/
theorem posRealExpSeminorm_mono {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (k : ℕ)
    (φ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse) :
    posRealExpSeminorm N₁ k φ ≤ posRealExpSeminorm N₂ k φ := by
  simp only [posRealExpSeminorm_apply, expSeminorm_apply]
  refine ciSup_mono ((expSchwartzPosRealEquiv φ).bddAbove_exp_mul_norm_iteratedDeriv N₂ k)
    fun u ↦ ?_
  have hN' : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN' (abs_nonneg u))) (norm_nonneg _)

/-- Zero-exponent domination: `posRealExpSeminorm 0 k φ ≤ posRealExpSeminorm N k φ`. -/
theorem posRealExpSeminorm_zero_le (N k : ℕ)
    (φ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse) :
    posRealExpSeminorm 0 k φ ≤ posRealExpSeminorm N k φ :=
  posRealExpSeminorm_mono (Nat.zero_le N) k φ

/-- Monotonicity of `posRealQuotientSeminorm hγ` in the exponential decay order `N`. -/
theorem posRealQuotientSeminorm_mono {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (k : ℕ)
    (φ : let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
         let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := borelSpace_posRealQuot hγ; CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    posRealQuotientSeminorm hγ N₁ k φ ≤ posRealQuotientSeminorm hγ N₂ k φ := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ
  rw [posRealQuotientSeminorm_apply, posRealQuotientSeminorm_apply]
  have hγ' : 1 < normVal (ContinuousMonoidHom.id ℝ≥0ˣ) γ := hγ
  have hne2 : { r : ℝ | ∃ ψ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ)
      (ContinuousMonoidHom.id ℝ≥0ˣ) posRealRightInverse,
      periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse hγ ψ = φ ∧
      expSeminorm N₂ k (expSchwartzPosRealEquiv ψ) = r }.Nonempty := by
    obtain ⟨ψ, hψ⟩ := periodizeCLM_surjective (ContinuousMonoidHom.id ℝ≥0ˣ)
      (ContinuousMonoidHom.id ℝ≥0ˣ) posRealRightInverse hγ' φ
    exact ⟨_, ψ, hψ, rfl⟩
  have hbdd : BddBelow { r : ℝ | ∃ ψ : ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ)
      (ContinuousMonoidHom.id ℝ≥0ˣ) posRealRightInverse,
      periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse hγ ψ = φ ∧
      expSeminorm N₁ k (expSchwartzPosRealEquiv ψ) = r } :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact apply_nonneg _ _⟩
  refine le_csInf hne2 ?_
  rintro r ⟨ψ, hψ, rfl⟩
  exact (csInf_le hbdd ⟨ψ, hψ, rfl⟩).trans (posRealExpSeminorm_mono hN k ψ)

/-- Zero-exponent quotient bound:
`posRealQuotientSeminorm hγ 0 k φ ≤ posRealQuotientSeminorm hγ N k φ`. -/
theorem posRealQuotientSeminorm_zero_le {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) (N k : ℕ)
    (φ : let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
         let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := borelSpace_posRealQuot hγ; CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    posRealQuotientSeminorm hγ 0 k φ ≤ posRealQuotientSeminorm hγ N k φ :=
  posRealQuotientSeminorm_mono hγ (Nat.zero_le N) k φ

private def mulPeriodicBump (L : ℝ) (η : ℝ → ℝ) (hη_sm : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_supp : HasCompactSupport η) (g : SmoothPeriodic L) : ExpSchwartzReal :=
  ExpSchwartzReal.ofCompactSupport
    ((Complex.ofRealCLM.contDiff.comp hη_sm).mul g.smooth_lift)
    ((hη_supp.comp_left Complex.ofReal_zero).mul_right)

private lemma mulPeriodicBump_apply (L : ℝ) (η : ℝ → ℝ) (hη_sm : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_supp : HasCompactSupport η) (g : SmoothPeriodic L) (u : ℝ) :
    mulPeriodicBump L η hη_sm hη_supp g u = (η u : ℂ) * g (u : AddCircle L) :=
  rfl

private def avgPeriodShift (L : ℝ) (h₀ : ExpSchwartzReal) (M : ℕ) (hL : 0 ≤ L)
    (R : ℝ) (hR : ∀ x : ℝ, R < |x| → h₀ x = 0) : ExpSchwartzReal :=
  ExpSchwartzReal.ofCompactSupport
    (contDiff_const.mul (ContDiff.sum fun j _ ↦ h₀.smooth.comp (contDiff_id.add contDiff_const)))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (R + M * L))
      fun u hu ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        by_contra hgt; push Not at hgt
        apply hu
        change ((M : ℝ)⁻¹ : ℂ) * ∑ j ∈ Finset.range M, h₀ (u + (j : ℝ) * L) = 0
        rw [Finset.sum_eq_zero fun j hj ↦ hR _ ?_, mul_zero]
        have hj_lt : (j : ℝ) < (M : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
        have htri : |u| ≤ |u + (j : ℝ) * L| + (j : ℝ) * L := by
          have := abs_sub_le (u + (j : ℝ) * L) 0 ((j : ℝ) * L)
          rw [sub_zero, add_sub_cancel_right, zero_sub, abs_neg,
            abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hL)] at this
          exact this
        have : (j : ℝ) * L ≤ (M : ℝ) * L := mul_le_mul_of_nonneg_right hj_lt.le hL
        linarith)

private lemma avgPeriodShift_apply (L : ℝ) (h₀ : ExpSchwartzReal) (M : ℕ) (hL : 0 ≤ L)
    (R : ℝ) (hR : ∀ x : ℝ, R < |x| → h₀ x = 0) (u : ℝ) :
    avgPeriodShift L h₀ M hL R hR u =
      ((M : ℝ)⁻¹ : ℂ) * ∑ j ∈ Finset.range M, h₀ (u + (j : ℝ) * L) :=
  rfl

private lemma avgPeriodShift_iteratedDeriv (L : ℝ) (h₀ : ExpSchwartzReal) (M : ℕ) (hL : 0 ≤ L)
    (R : ℝ) (hR : ∀ x : ℝ, R < |x| → h₀ x = 0) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (avgPeriodShift L h₀ M hL R hR) u =
      ((M : ℝ)⁻¹ : ℂ) * ∑ j ∈ Finset.range M, iteratedDeriv k h₀ (u + (j : ℝ) * L) := by
  have hf_eq : (avgPeriodShift L h₀ M hL R hR : ℝ → ℂ) = fun x ↦
      ((M : ℝ)⁻¹ : ℂ) * ∑ j ∈ Finset.range M, h₀ (x + (j : ℝ) * L) := rfl
  rw [hf_eq, iteratedDeriv_const_mul, iteratedDeriv_fun_sum]
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦
      congrFun (iteratedDeriv_comp_add_const k h₀ ((j : ℝ) * L)) u
  · intro j _
    exact ((h₀.smooth.comp (contDiff_id.add contDiff_const)).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  · exact (ContDiff.sum fun j _ ↦ h₀.smooth.comp (contDiff_id.add contDiff_const)).of_le
      (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt

private lemma periodizeCLM_avgPeriodShift_eq {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    (φ : let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
         let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := borelSpace_posRealQuot hγ; CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ))
    (h₀ : ExpSchwartzReal) (R : ℝ) (hh0_zero : ∀ x : ℝ, R < |x| → h₀ x = 0)
    (hsum_h0 : ∀ u : ℝ, Summable fun m : ℤ ↦ h₀ (u + (m : ℝ) * Real.log ((γ : ℝ≥0) : ℝ)))
    (htsum_h0 : ∀ u : ℝ, ∑' m : ℤ, h₀ (u + (m : ℝ) * Real.log ((γ : ℝ≥0) : ℝ)) =
      let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
      let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
      let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
      let _ := borelSpace_posRealQuot hγ
      posRealQuotSchwartzCLE hγ φ (u : AddCircle (Real.log ((γ : ℝ≥0) : ℝ))))
    {M : ℕ} (hM1 : 1 ≤ M) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    periodizeCLM (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
      posRealRightInverse hγ
      (expSchwartzPosRealEquiv.symm
        (avgPeriodShift (Real.log ((γ : ℝ≥0) : ℝ)) h₀ M (Real.log_pos hγ).le R hh0_zero)) =
      φ := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
  set L : ℝ := Real.log ((γ : ℝ≥0) : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  apply (posRealQuotSchwartzCLE hγ).injective
  rw [posRealQuotSchwartzCLE_periodizeCLM hγ _, ContinuousLinearEquiv.apply_symm_apply]
  refine SmoothPeriodic.ext_of_forall (QuotientAddGroup.mk_surjective.forall.mpr fun u ↦ ?_)
  rw [periodizeReal_apply_coe]
  have hshift_sum : ∀ j : ℕ, Summable (fun m : ℤ ↦ h₀ (u + ((m + (j : ℤ) : ℤ) : ℝ) * L)) :=
    fun j ↦ (hsum_h0 u).comp_injective (add_left_injective (j : ℤ))
  have hterm : ∀ m : ℤ,
      avgPeriodShift L h₀ M (Real.log_pos hγ).le R hh0_zero (u + (m : ℝ) * L) =
        ((M : ℝ)⁻¹ : ℂ) * ∑ j ∈ Finset.range M, h₀ (u + ((m + (j : ℤ) : ℤ) : ℝ) * L) :=
    fun m ↦ by
      rw [avgPeriodShift_apply]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; push_cast; ring
  rw [tsum_congr hterm, tsum_mul_left]
  rw [Summable.tsum_finsetSum (s := Finset.range M) fun j _ ↦ hshift_sum j]
  have hval : ∑ j ∈ Finset.range M, ∑' m : ℤ, h₀ (u + ((m + (j : ℤ) : ℤ) : ℝ) * L) =
      (M : ℂ) * posRealQuotSchwartzCLE hγ φ (u : AddCircle L) := by
    calc ∑ j ∈ Finset.range M, ∑' m : ℤ, h₀ (u + ((m + (j : ℤ) : ℤ) : ℝ) * L)
        = ∑ _j ∈ Finset.range M, ∑' m : ℤ, h₀ (u + m * L) :=
          Finset.sum_congr rfl fun j _ ↦
            Equiv.tsum_eq (Equiv.addRight (j : ℤ)) (fun m : ℤ ↦ h₀ (u + m * L))
      _ = ∑ _j ∈ Finset.range M, posRealQuotSchwartzCLE hγ φ (u : AddCircle L) :=
          Finset.sum_congr rfl fun _ _ ↦ htsum_h0 u
      _ = (M : ℂ) * posRealQuotSchwartzCLE hγ φ (u : AddCircle L) := by simp [nsmul_eq_mul]
  rw [hval, ← mul_assoc, Complex.ofReal_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

private lemma posRealQuotientSeminorm_zero_le_avg {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    (k : ℕ) (φ : let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
         let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := borelSpace_posRealQuot hγ; CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ))
    (h₀ : ExpSchwartzReal) (R : ℝ)
    (hh0_zero : ∀ x : ℝ, R < |x| → h₀ x = 0)
    (hh0_deriv_zero : ∀ x : ℝ, R < |x| → iteratedDeriv k h₀ x = 0)
    (hsum_h0 : ∀ u : ℝ, Summable fun m : ℤ ↦ h₀ (u + (m : ℝ) * Real.log ((γ : ℝ≥0) : ℝ)))
    (htsum_h0 : ∀ u : ℝ, ∑' m : ℤ, h₀ (u + (m : ℝ) * Real.log ((γ : ℝ≥0) : ℝ)) =
      let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
      let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
      let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
      let _ := borelSpace_posRealQuot hγ
      posRealQuotSchwartzCLE hγ φ (u : AddCircle (Real.log ((γ : ℝ≥0) : ℝ))))
    {M : ℕ} (hM1 : 1 ≤ M) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    posRealQuotientSeminorm hγ 0 k φ ≤
      ((Nat.floor (2 * R / Real.log ((γ : ℝ≥0) : ℝ)) + 1 : ℕ) : ℝ) *
        expSeminorm 0 k h₀ / (M : ℝ) := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ
  set L : ℝ := Real.log ((γ : ℝ≥0) : ℝ)
  have hL : 0 < L := Real.log_pos hγ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  let K₀ : ℕ := Nat.floor (2 * R / L) + 1
  let fM : ExpSchwartzReal := avgPeriodShift L h₀ M hL.le R hh0_zero
  let ψM := expSchwartzPosRealEquiv.symm fM
  have hper_eq := periodizeCLM_avgPeriodShift_eq hγ φ h₀ R hh0_zero hsum_h0 htsum_h0 hM1
  have hq_le : posRealQuotientSeminorm hγ 0 k φ ≤ expSeminorm 0 k fM := by
    rw [posRealQuotientSeminorm_apply]
    refine csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact apply_nonneg _ _⟩ ⟨ψM, hper_eq, ?_⟩
    rw [expSchwartzPosRealEquiv.apply_symm_apply]
  refine hq_le.trans ?_
  rw [expSeminorm_apply]
  refine ciSup_le fun u ↦ ?_
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
  rw [avgPeriodShift_iteratedDeriv, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hMpos]
  let S : Finset ℕ := (Finset.range M).filter fun j ↦ |u + (j : ℝ) * L| ≤ R
  have hsum_filter : ∑ j ∈ Finset.range M, iteratedDeriv k h₀ (u + (j : ℝ) * L) =
      ∑ j ∈ S, iteratedDeriv k h₀ (u + (j : ℝ) * L) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn ↦ ?_).symm
    rw [Finset.mem_filter] at hjn; push Not at hjn
    exact hh0_deriv_zero _ (hjn hj)
  have hS_card : S.card ≤ K₀ := by
    by_cases hSne : S.Nonempty
    · let j₀ := S.min' hSne
      have hj₀ : j₀ ∈ S := S.min'_mem hSne
      have hj₀_bound : |u + (j₀ : ℝ) * L| ≤ R := (Finset.mem_filter.mp hj₀).2
      have hsub : S ⊆ Finset.Ico j₀ (j₀ + K₀) := fun j hj ↦ by
        have hj_le : j₀ ≤ j := S.min'_le j hj
        have hj_bound : |u + (j : ℝ) * L| ≤ R := (Finset.mem_filter.mp hj).2
        have hdiff : ((j - j₀ : ℕ) : ℝ) * L ≤ 2 * R := by
          have hcast : ((j - j₀ : ℕ) : ℝ) * L = (u + (j : ℝ) * L) - (u + (j₀ : ℝ) * L) := by
            rw [Nat.cast_sub hj_le]; ring
          calc ((j - j₀ : ℕ) : ℝ) * L
              ≤ |((j - j₀ : ℕ) : ℝ) * L| := le_abs_self _
            _ = |(u + (j : ℝ) * L) - (u + (j₀ : ℝ) * L)| := by rw [hcast]
            _ ≤ |u + (j : ℝ) * L| + |u + (j₀ : ℝ) * L| := abs_sub _ _
            _ ≤ 2 * R := by linarith
        have hdiv : ((j - j₀ : ℕ) : ℝ) ≤ 2 * R / L := (le_div_iff₀ hL).mpr hdiff
        have hfl : j - j₀ ≤ Nat.floor (2 * R / L) := Nat.le_floor hdiv
        exact Finset.mem_Ico.mpr ⟨hj_le, by omega⟩
      exact (Finset.card_le_card hsub).trans_eq (by simp [K₀])
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]; exact Nat.zero_le _
  rw [hsum_filter]
  calc (M : ℝ)⁻¹ * ‖∑ j ∈ S, iteratedDeriv k h₀ (u + (j : ℝ) * L)‖
      ≤ (M : ℝ)⁻¹ * ∑ j ∈ S, ‖iteratedDeriv k h₀ (u + (j : ℝ) * L)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (M : ℝ)⁻¹ * ∑ _j ∈ S, expSeminorm 0 k h₀ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        simpa using exp_mul_norm_iteratedDeriv_le_expSeminorm h₀ 0 k (u + (j : ℝ) * L)
    _ = (M : ℝ)⁻¹ * ((S.card : ℝ) * expSeminorm 0 k h₀) := by simp [nsmul_eq_mul]
    _ ≤ (M : ℝ)⁻¹ * ((K₀ : ℝ) * expSeminorm 0 k h₀) := by
        have : (S.card : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hS_card
        gcongr
    _ = ((K₀ : ℝ) * expSeminorm 0 k h₀) / (M : ℝ) := by ring

/-- **Sharpness of `N ≥ 1` on $S(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$**: at exponential decay
order `N = 0`, averaging period translates of a compactly supported smooth partition of unity
forces every quotient seminorm `posRealQuotientSeminorm hγ 0 k φ` to vanish identically. -/
theorem posRealQuotientSeminorm_zero_eq_zero {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ)) (k : ℕ)
    (φ : let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
         let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
         let _ := borelSpace_posRealQuot hγ; CompactSchwartz (ℝ≥0ˣ ⧸ gammaSubgroup γ)) :
    let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
    let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
    let _ := borelSpace_posRealQuot hγ
    posRealQuotientSeminorm hγ 0 k φ = 0 := by
  let _ := borelSpace_posReal; let _ := secondCountableTopology_posReal
  let _ := t2Space_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := compactSpace_gammaQuotient (ContinuousMonoidHom.id ℝ≥0ˣ) hγ
  let _ := borelSpace_posRealQuot hγ; let _ := fact_log_pos hγ
  set L : ℝ := Real.log ((γ : ℝ≥0) : ℝ)
  have hL : 0 < L := Real.log_pos hγ
  set g : SmoothPeriodic L := posRealQuotSchwartzCLE hγ φ
  obtain ⟨η, hη_sm, hη_supp, _, hη_sum, hη_fin⟩ := exists_smooth_compactSupport_periodSum_eq_one hL
  obtain ⟨R, hR⟩ := hη_supp.isBounded.subset_closedBall (0 : ℝ)
  let h₀ : ExpSchwartzReal := mulPeriodicBump L η hη_sm hη_supp g
  have hh0_zero : ∀ x : ℝ, R < |x| → h₀ x = 0 := fun x hx ↦ by
    have hx_not : x ∉ tsupport η := fun hmem ↦ by
      have hxb := hR hmem; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxb
      linarith
    have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx_not
    rw [mulPeriodicBump_apply, hη0, Complex.ofReal_zero, zero_mul]
  have hh0_deriv_zero : ∀ x : ℝ, R < |x| → iteratedDeriv k h₀ x = 0 := fun x hx ↦ by
    have hx_not : x ∉ tsupport η := fun hmem ↦ by
      have hxb := hR hmem; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hxb
      linarith
    have hev : (h₀ : ℝ → ℂ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx_not] with y hy
      rw [mulPeriodicBump_apply, image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero,
        zero_mul]
      rfl
    rw [hev.iteratedDeriv_eq k]; simp
  have hh0_per : ∀ u : ℝ, ∀ m : ℤ,
      h₀ (u + (m : ℝ) * L) = (η (u + (m : ℝ) * L) : ℂ) * g (u : AddCircle L) := fun u m ↦ by
    rw [mulPeriodicBump_apply]
    have hadd : ((u + (m : ℝ) * L : ℝ) : AddCircle L) = (u : AddCircle L) := by simp
    rw [hadd]
  have hsum_h0 : ∀ u : ℝ, Summable fun m : ℤ ↦ h₀ (u + (m : ℝ) * L) := fun u ↦ by
    have hfin0 : (Function.support fun m : ℤ ↦ η (u + (m : ℝ) * L)).Finite :=
      (hη_fin {u} isCompact_singleton).subset fun m hm ↦ ⟨u, rfl, hm⟩
    have hsum_η : Summable (fun m : ℤ ↦ η (u + (m : ℝ) * L)) :=
      summable_of_ne_finset_zero (s := hfin0.toFinset) fun m hm ↦ by
        by_contra hne; exact hm (hfin0.mem_toFinset.mpr hne)
    simp_rw [hh0_per u]
    exact (Complex.ofRealCLM.summable hsum_η).mul_right (g (u : AddCircle L))
  have htsum_h0 : ∀ u : ℝ, ∑' m : ℤ, h₀ (u + (m : ℝ) * L) = g (u : AddCircle L) := fun u ↦ by
    simp_rw [hh0_per u, tsum_mul_right, ← Complex.ofReal_tsum, hη_sum u,
      Complex.ofReal_one, one_mul]
  let C₀ : ℝ := ((Nat.floor (2 * R / L) + 1 : ℕ) : ℝ) * expSeminorm 0 k h₀
  have hC₀0 : 0 ≤ C₀ := mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  refine le_antisymm ?_ (apply_nonneg _ _)
  by_contra hpos; push Not at hpos
  obtain ⟨M, hM⟩ := exists_nat_gt (C₀ / posRealQuotientSeminorm hγ 0 k φ)
  have hM0 : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (div_nonneg hC₀0 hpos.le) hM
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (Nat.cast_pos.mp hM0)
  have hle := posRealQuotientSeminorm_zero_le_avg hγ k φ h₀ R hh0_zero hh0_deriv_zero
    hsum_h0 htsum_h0 hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  rw [div_lt_iff₀ hpos] at hM
  have : posRealQuotientSeminorm hγ 0 k φ * (M : ℝ) ≤ C₀ := (le_div_iff₀ hMpos).mp hle
  linarith

end EulerSharpness

end LocallyConvex.PeriodicSchauder

end

end
