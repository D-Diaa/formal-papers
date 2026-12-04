/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.ModulatedGroup
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.QuotientMeasure
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.SmoothPeriodic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pointwise, $C^0$, and Fourier-Analytic Theory of $\Phi_\gamma$ and $\Phi_{\gamma,\chi}$

This module develops the pointwise, continuous, integrability, and Fourier-analytic foundations
for the $\gamma^{\mathbb{Z}}$-periodization operator $\Phi_\gamma$ (`periodizeFun`,
`periodizeQuot`), the norm-one character projection `normOneProj`, and the $\chi|_{G^1}$-homogeneous
$\gamma^{\mathbb{Z}}$-periodization operator $\Phi_{\gamma,\chi}$ (`periodizeCharFun`,
`periodizeCharQuot`) on an $\mathbb{R}_{>0}$-modulated locally compact abelian group $G$.

## Main declarations

- `HasExpDecay`, `HasExpDecay.norm_le`, `HasExpDecay.summable_zpow`,
  `HasExpDecay.exists_summable_bound_on_compact`, `HasExpDecay.summable_sup_normOne`,
  `HasExpDecay.integrable`: exponential decay along `log ∘ normVal mod`, uniform Weierstrass
  $M$-test bounds over compacts and `normOneSubgroup mod`, and integrability against
  `modulatedHaarMeasure`.
- `periodizeFun`, `periodizeFun_def`, `periodizeFun_zero`, `periodizeFun_add`, `periodizeFun_smul`,
  `periodizeFun_mul_gamma`, `periodizeFun_mul_zpow_gamma`, `continuous_periodizeFun`,
  `periodizeQuot`, `periodizeQuot_mk`, `continuous_periodizeQuot`,
  `integral_periodizeQuot_mul_star`: $\gamma^{\mathbb{Z}}$-periodization $\Phi_\gamma$, its
  continuity, descent to $G / \gamma^{\mathbb{Z}}$, and Fourier coefficient / Weil unfolding
  identity.
- `normOneProj`, `periodizeCharFun`, `periodizeCharFun_eq_normOneProj_periodizeFun`,
  `periodizeCharFun_mul_gamma`, `periodizeCharFun_mul_zpow_gamma`,
  `periodizeCharFun_mul_normOne`, `periodizeCharFun_inv_mul_normOne`,
  `periodizeCharFun_eq_of_restrictNormOne_eq`, `continuous_periodizeCharFun`,
  `periodizeCharQuot`, `periodizeCharQuot_mk`, `continuous_periodizeCharQuot`,
  `normOneProj_comp_normOneProj_same`, `normOneProj_comp_normOneProj_ne`,
  `integral_periodizeCharQuot_mul_star_eq_zero`,
  `integral_periodizeCharQuot_mul_star_eq`: the $\chi|_{G^1}$-homogeneous periodization
  $\Phi_{\gamma,\chi}$, section and extension independence, idempotence/orthogonality of
  `normOneProj`, and the Fourier coefficient selection formula.
- `hasExpDecay_comp_log_posReal`, `periodizeFun_comp_log_posReal`: slice-wise identification of
  `periodizeFun` on $\mathbb{R}_{>0}$ with 1D `periodizeReal`.
-/

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

@[expose] public section

noncomputable section

namespace LocallyConvex.PeriodicSchauder

/-! ### Exponentially decaying functions on a modulated group -/

section ExpDecay

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Exponential decay along `log (normVal mod x)`: for every `N : ℕ`, the weighted norm
`exp (N * |log (normVal mod x)|) * ‖φ x‖` is uniformly bounded on `G`. -/
def HasExpDecay (mod : G →ₜ* ℝ≥0ˣ) (φ : G → ℂ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ x : G, Real.exp ((N : ℝ) * |Real.log (normVal mod x)|) * ‖φ x‖ ≤ C

/-- Pointwise exponential upper bound extracted from `HasExpDecay`. -/
theorem HasExpDecay.norm_le {mod : G →ₜ* ℝ≥0ˣ} {φ : G → ℂ} (hφ : HasExpDecay mod φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, ‖φ x‖ ≤ C * Real.exp (-(N : ℝ) * |Real.log (normVal mod x)|) := by
  obtain ⟨C, hC⟩ := hφ N
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  have hexp_pos : 0 < Real.exp ((N : ℝ) * |Real.log (normVal mod x)|) := Real.exp_pos _
  have h1 : ‖φ x‖ = Real.exp (-(N : ℝ) * |Real.log (normVal mod x)|) *
      (Real.exp ((N : ℝ) * |Real.log (normVal mod x)|) * ‖φ x‖) := by
    rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  rw [h1, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (Real.exp_nonneg _)

/-- Bilateral geometric decay series `k ↦ (exp (-1)) ^ k.natAbs` is summable over `ℤ`. -/
private lemma summable_exp_neg_one_zpow :
    Summable (fun k : ℤ ↦ (Real.exp (-1)) ^ k.natAbs) := by
  have hnat : Summable (fun n : ℕ ↦ (Real.exp (-1)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n ↦ by simp, hnat.congr fun n ↦ by simp⟩

/-- Auxiliary logarithmic shift bound for `|log (normVal mod (γ ^ k * g * x))|` when
`g ∈ normOneSubgroup mod` and `|log (normVal mod x)| ≤ R`. -/
private lemma abs_log_normVal_zpow_mul_normOne_ge {mod : G →ₜ* ℝ≥0ˣ} {γ : G}
    (hγ : 1 < normVal mod γ) (g : normOneSubgroup mod) {x : G} {R : ℝ}
    (hR : |Real.log (normVal mod x)| ≤ R) (k : ℤ) :
    (k.natAbs : ℝ) * Real.log (normVal mod γ) - R ≤
      |Real.log (normVal mod (γ ^ k * (g : G) * x))| := by
  have hlogγ : 0 < Real.log (normVal mod γ) := Real.log_pos hγ
  have hlog_eq : Real.log (normVal mod (γ ^ k * (g : G) * x)) =
      (k : ℝ) * Real.log (normVal mod γ) + Real.log (normVal mod x) := by
    rw [normVal_mul, normVal_mul, normVal_zpow,
      normVal_eq_one_of_mem_normOneSubgroup mod g.2, mul_one,
      Real.log_mul (zpow_ne_zero _ (normVal_ne_zero mod γ)) (normVal_ne_zero mod x),
      Real.log_zpow]
  rw [hlog_eq]
  have htri : |(k : ℝ) * Real.log (normVal mod γ)| ≤
      |(k : ℝ) * Real.log (normVal mod γ) + Real.log (normVal mod x)| +
        |Real.log (normVal mod x)| := by
    have h := abs_sub_le ((k : ℝ) * Real.log (normVal mod γ) + Real.log (normVal mod x)) 0
      (Real.log (normVal mod x))
    simpa [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] using h
  have habs : |(k : ℝ) * Real.log (normVal mod γ)| = (k.natAbs : ℝ) * Real.log (normVal mod γ) := by
    rw [abs_mul, abs_of_pos hlogγ, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  linarith

/-- Uniform geometric bound on `‖φ (γ ^ k * g * x)‖` for `g ∈ normOneSubgroup mod` and `x` in any
region where `|log (normVal mod x)| ≤ R`. -/
private lemma hasExpDecay_shift_bound {mod : G →ₜ* ℝ≥0ˣ} {φ : G → ℂ} (hφ : HasExpDecay mod φ)
    {γ : G} (hγ : 1 < normVal mod γ) (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : ℤ) (g : normOneSubgroup mod) (x : G),
      |Real.log (normVal mod x)| ≤ R →
        ‖φ (γ ^ k * (g : G) * x)‖ ≤ A * (Real.exp (-1)) ^ k.natAbs := by
  have hlogγ : 0 < Real.log (normVal mod γ) := Real.log_pos hγ
  let N : ℕ := ⌈(Real.log (normVal mod γ))⁻¹⌉₊ + 1
  obtain ⟨C, hC0, hC⟩ := hφ.norm_le N
  have hNL : (1 : ℝ) ≤ (N : ℝ) * Real.log (normVal mod γ) := by
    have hceil : (Real.log (normVal mod γ))⁻¹ ≤ (N : ℝ) := by
      have h1 : (Real.log (normVal mod γ))⁻¹ ≤ (⌈(Real.log (normVal mod γ))⁻¹⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : (⌈(Real.log (normVal mod γ))⁻¹⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    calc (1 : ℝ) = (Real.log (normVal mod γ))⁻¹ * Real.log (normVal mod γ) :=
          (inv_mul_cancel₀ hlogγ.ne').symm
      _ ≤ (N : ℝ) * Real.log (normVal mod γ) :=
          mul_le_mul_of_nonneg_right hceil hlogγ.le
  refine ⟨C * Real.exp ((N : ℝ) * R), mul_nonneg hC0 (Real.exp_nonneg _), fun k g x hR ↦ ?_⟩
  have hge := abs_log_normVal_zpow_mul_normOne_ge hγ g hR k
  have hexp_le : Real.exp (-(N : ℝ) * |Real.log (normVal mod (γ ^ k * (g : G) * x))|) ≤
      Real.exp ((N : ℝ) * R) * (Real.exp (-1)) ^ k.natAbs := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (k.natAbs : ℝ) ≤ (N : ℝ) * ((k.natAbs : ℝ) * Real.log (normVal mod γ)) := by
      have := mul_le_mul_of_nonneg_right hNL (Nat.cast_nonneg (α := ℝ) k.natAbs)
      linarith
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  calc ‖φ (γ ^ k * (g : G) * x)‖
      ≤ C * Real.exp (-(N : ℝ) * |Real.log (normVal mod (γ ^ k * (g : G) * x))|) := hC _
    _ ≤ C * (Real.exp ((N : ℝ) * R) * (Real.exp (-1)) ^ k.natAbs) :=
        mul_le_mul_of_nonneg_left hexp_le hC0
    _ = C * Real.exp ((N : ℝ) * R) * (Real.exp (-1)) ^ k.natAbs := by ring

/-- Uniform Weierstrass $M$-test bound on `‖φ (γ ^ k * g * x)‖` over any compact set `K ⊆ G` and
all `g : normOneSubgroup mod`. -/
theorem HasExpDecay.exists_summable_bound_on_compact {mod : G →ₜ* ℝ≥0ˣ} {φ : G → ℂ}
    (hφ : HasExpDecay mod φ) {γ : G} (hγ : 1 < normVal mod γ) {K : Set G} (hK : IsCompact K) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ (k : ℤ) (g : normOneSubgroup mod), ∀ x ∈ K,
      ‖φ (γ ^ k * (g : G) * x)‖ ≤ M k := by
  have hcont : Continuous (fun x : G ↦ |Real.log (normVal mod x)|) :=
    (Real.continuousOn_log.comp_continuous (continuous_normVal mod) (normVal_ne_zero mod)).abs
  obtain ⟨R, hR⟩ := hK.bddAbove_image hcont.continuousOn
  obtain ⟨A, _, hA⟩ := hasExpDecay_shift_bound hφ hγ R
  exact ⟨fun k ↦ A * (Real.exp (-1)) ^ k.natAbs, summable_exp_neg_one_zpow.mul_left A,
    fun k g x hx ↦ hA k g x (hR ⟨x, hx, rfl⟩)⟩

/-- For `φ` with `HasExpDecay mod φ`, the supremum over `normOneSubgroup mod` of
`‖φ (γ ^ k * g * x)‖` is summable over `k : ℤ`. -/
theorem HasExpDecay.summable_sup_normOne {mod : G →ₜ* ℝ≥0ˣ} {φ : G → ℂ}
    (hφ : HasExpDecay mod φ) {γ : G} (hγ : 1 < normVal mod γ) (x : G) :
    Summable (fun k : ℤ ↦ ⨆ g : normOneSubgroup mod, ‖φ (γ ^ k * (g : G) * x)‖) := by
  obtain ⟨M, hM, hbd⟩ := hφ.exists_summable_bound_on_compact hγ isCompact_singleton
  refine hM.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ciSup_le fun g ↦ hbd k g x rfl)
  exact le_ciSup_of_le ⟨M k, by rintro _ ⟨g, rfl⟩; exact hbd k g x rfl⟩ (1 : normOneSubgroup mod)
    (norm_nonneg _)

/-- For `φ` with `HasExpDecay mod φ`, `k ↦ ‖φ (γ ^ k * x)‖` is summable over `ℤ`. -/
theorem HasExpDecay.summable_zpow {mod : G →ₜ* ℝ≥0ˣ} {φ : G → ℂ}
    (hφ : HasExpDecay mod φ) {γ : G} (hγ : 1 < normVal mod γ) (x : G) :
    Summable (fun k : ℤ ↦ ‖φ (γ ^ k * x)‖) := by
  obtain ⟨M, hM, hbd⟩ := hφ.exists_summable_bound_on_compact hγ isCompact_singleton
  exact hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
    simpa using hbd k 1 x rfl

/-- Auxiliary lemma: `u ↦ exp (-|u|)` is Lebesgue integrable on `ℝ`. -/
private lemma integrable_exp_neg_abs : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).congr_fun (fun u hu ↦ ?_)
      measurableSet_Ioi
    simp [abs_of_pos (mem_Ioi.mp hu)]
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Iic (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Iic (a := (1 : ℝ)) (by norm_num) 0).congr_fun (fun u hu ↦ ?_)
      measurableSet_Iic
    simp [abs_of_nonpos (mem_Iic.mp hu)]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- Auxiliary lemma: `ℝ≥0ˣ` is a Borel space. -/
private lemma borelSpace_posReal_aux : BorelSpace ℝ≥0ˣ := by
  refine ⟨?_⟩
  rw [Units.isEmbedding_val₀.eq_induced, borel_comap, ← BorelSpace.measurable_eq]
  rfl

/-- Every continuous function on `G` with `HasExpDecay mod φ` is integrable against
`modulatedHaarMeasure mod τ hτ μ₁`. -/
theorem HasExpDecay.integrable [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : HasExpDecay mod φ) :
    Integrable φ (modulatedHaarMeasure mod τ hτ μ₁) := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_posReal_aux
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : BorelSpace (normOneSubgroup mod × ℝ≥0ˣ) := inferInstance
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  let e := (splittingEquiv mod τ hτ).symm.toHomeomorph.toMeasurableEquiv
  change Integrable φ (Measure.map e (μ₁.prod posRealHaarMeasure))
  rw [integrable_map_equiv]
  obtain ⟨C, hC0, hC⟩ := hφ.norm_le 1
  have hdom_posReal : Integrable (fun t : ℝ≥0ˣ ↦ C * Real.exp (-|Real.log ((t : ℝ≥0) : ℝ)|))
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
    exact (integrable_exp_neg_abs.const_mul C).congr
      (Eventually.of_forall fun u : Multiplicative ℝ ↦ by
        change C * Real.exp (-|u.toAdd|) =
          C * Real.exp (-|Real.log ((posRealExpEquiv u : ℝ≥0) : ℝ)|)
        rw [coe_posRealExpEquiv_apply, Real.log_exp])
  have hdom_prod : Integrable
      (fun p : normOneSubgroup mod × ℝ≥0ˣ ↦ C * Real.exp (-|Real.log ((p.2 : ℝ≥0) : ℝ)|))
      (μ₁.prod posRealHaarMeasure) := by
    have hmeas : AEStronglyMeasurable
        (fun p : normOneSubgroup mod × ℝ≥0ˣ ↦ C * Real.exp (-|Real.log ((p.2 : ℝ≥0) : ℝ)|))
        (μ₁.prod posRealHaarMeasure) :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((Real.continuousOn_log.comp_continuous
          (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_snd))
          fun p ↦ (NNReal.coe_pos.mpr
            (Units.ne_zero p.2).bot_lt).ne').abs.neg))).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    exact ⟨Eventually.of_forall fun _ ↦ hdom_posReal, by simp⟩
  refine hdom_prod.mono'
    (hφ_cont.comp (splittingEquiv mod τ hτ).symm.continuous).aestronglyMeasurable
    (Eventually.of_forall fun ⟨g, t⟩ ↦ ?_)
  have hmod : normVal mod ((g : G) * τ t) = ((t : ℝ≥0) : ℝ) := by
    rw [normVal_mul, normVal_eq_one_of_mem_normOneSubgroup mod g.2, one_mul, normVal_def, hτ t]
  simpa [e, splittingEquiv_symm_apply, hmod] using hC ((g : G) * τ t)

end ExpDecay

/-! ### $\gamma^{\mathbb{Z}}$-periodization $\Phi_\gamma$ -/

section PeriodizeGamma

variable {G : Type*} [CommGroup G]

/-- The $\gamma^{\mathbb{Z}}$-periodization $\Phi_\gamma \varphi(x) = \sum_{k \in \mathbb{Z}}
\varphi(\gamma^k x)$. -/
def periodizeFun (γ : G) (φ : G → ℂ) (x : G) : ℂ :=
  ∑' k : ℤ, φ (γ ^ k * x)

/-- Definitional unfolding of `periodizeFun`. -/
theorem periodizeFun_def (γ : G) (φ : G → ℂ) (x : G) :
    periodizeFun γ φ x = ∑' k : ℤ, φ (γ ^ k * x) :=
  rfl

/-- Periodization of the zero function is zero. -/
@[simp]
theorem periodizeFun_zero (γ : G) (x : G) : periodizeFun γ 0 x = 0 := by
  simp [periodizeFun]

/-- Periodization is additive on exponentially decaying functions. -/
theorem periodizeFun_add [TopologicalSpace G] {mod : G →ₜ* ℝ≥0ˣ} {γ : G} (hγ : 1 < normVal mod γ)
    {φ₁ φ₂ : G → ℂ} (h₁ : HasExpDecay mod φ₁) (h₂ : HasExpDecay mod φ₂) (x : G) :
    periodizeFun γ (φ₁ + φ₂) x = periodizeFun γ φ₁ x + periodizeFun γ φ₂ x :=
  (Summable.of_norm (h₁.summable_zpow hγ x)).tsum_add (Summable.of_norm (h₂.summable_zpow hγ x))

/-- Periodization is `ℂ`-homogeneous. -/
@[simp]
theorem periodizeFun_smul (γ : G) (c : ℂ) (φ : G → ℂ) (x : G) :
    periodizeFun γ (c • φ) x = c * periodizeFun γ φ x := by
  simp only [periodizeFun, Pi.smul_apply, smul_eq_mul, tsum_mul_left]

/-- `periodizeFun γ φ` is invariant under multiplication by `γ`. -/
theorem periodizeFun_mul_gamma (γ : G) (φ : G → ℂ) (x : G) :
    periodizeFun γ φ (γ * x) = periodizeFun γ φ x := by
  have hshift : ∀ k : ℤ, φ (γ ^ k * (γ * x)) = φ (γ ^ (k + 1) * x) := fun k ↦ by
    rw [← mul_assoc, ← zpow_add_one]
  simp only [periodizeFun, hshift]
  exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun k : ℤ ↦ φ (γ ^ k * x))

/-- `periodizeFun γ φ` is invariant under multiplication by any integer power `γ ^ n`. -/
theorem periodizeFun_mul_zpow_gamma (γ : G) (φ : G → ℂ) (n : ℤ) (x : G) :
    periodizeFun γ φ (γ ^ n * x) = periodizeFun γ φ x := by
  have hshift : ∀ k : ℤ, φ (γ ^ k * (γ ^ n * x)) = φ (γ ^ (k + n) * x) := fun k ↦ by
    rw [← mul_assoc, ← zpow_add]
  simp only [periodizeFun, hshift]
  exact Equiv.tsum_eq (Equiv.addRight n) (fun k : ℤ ↦ φ (γ ^ k * x))

/-- For continuous `φ` with `HasExpDecay mod φ`, `periodizeFun γ φ` is continuous on `G`. -/
theorem continuous_periodizeFun [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    {mod : G →ₜ* ℝ≥0ˣ} {γ : G} (hγ : 1 < normVal mod γ)
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : HasExpDecay mod φ) :
    Continuous (periodizeFun γ φ) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨M, hM, hbd⟩ := hφ.exists_summable_bound_on_compact hγ hKc
  have hOn : ContinuousOn (periodizeFun γ φ) K :=
    continuousOn_tsum (fun k ↦ (hφ_cont.comp (continuous_const.mul continuous_id)).continuousOn)
      hM (fun k y hy ↦ by simpa using hbd k 1 y hy)
  exact hOn.continuousAt hKx

/-- Descent of `periodizeFun γ φ` to a function on the compact quotient `G ⧸ gammaSubgroup γ`. -/
def periodizeQuot (γ : G) (φ : G → ℂ) : G ⧸ gammaSubgroup γ → ℂ :=
  fun q ↦ Quotient.liftOn' q (periodizeFun γ φ) fun x y hxy ↦ by
    obtain ⟨n, hn⟩ := (mem_gammaSubgroup_iff γ (x⁻¹ * y)).mp (QuotientGroup.leftRel_apply.mp hxy)
    have hy : y = γ ^ n * x := by
      calc y = x * (x⁻¹ * y) := by group
        _ = γ ^ n * x := by rw [← hn, mul_comm]
    rw [hy, periodizeFun_mul_zpow_gamma]

/-- Evaluation of `periodizeQuot γ φ` on cosets recovers `periodizeFun γ φ`. -/
@[simp]
theorem periodizeQuot_mk (γ : G) (φ : G → ℂ) (x : G) :
    periodizeQuot γ φ (x : G ⧸ gammaSubgroup γ) = periodizeFun γ φ x :=
  rfl

/-- `periodizeQuot γ φ` is continuous on `G ⧸ gammaSubgroup γ` for continuous exponentially
decaying `φ`. -/
theorem continuous_periodizeQuot [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    {mod : G →ₜ* ℝ≥0ˣ} {γ : G} (hγ : 1 < normVal mod γ)
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : HasExpDecay mod φ) :
    Continuous (periodizeQuot γ φ) :=
  (QuotientGroup.isQuotientMap_mk (gammaSubgroup γ)).continuous_iff.mpr
    (continuous_periodizeFun hγ hφ_cont hφ)

/-- **Fourier coefficient / Weil unfolding identity for $\Phi_\gamma$**: for every character
`ψ : PontryaginDual (G ⧸ gammaSubgroup γ)` and every continuous `φ` with `HasExpDecay mod φ`,
the `ψ`-th Fourier coefficient of `periodizeQuot γ φ` against `quotientHaarMeasure` equals the
Fourier integral of `φ` against `ψ ∘ mk` over `G`. -/
theorem integral_periodizeQuot_mul_star [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {γ : G} (hγ : 1 < normVal mod γ)
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : HasExpDecay mod φ)
    (ψ : PontryaginDual (G ⧸ gammaSubgroup γ)) :
    ∫ q, periodizeQuot γ φ q * star (ψ q : ℂ) ∂(quotientHaarMeasure mod τ hτ μ₁ γ) =
      ∫ x, φ x * star (ψ (x : G ⧸ gammaSubgroup γ) : ℂ)
        ∂(modulatedHaarMeasure mod τ hτ μ₁) := by
  have : BorelSpace (G ⧸ gammaSubgroup γ) := borelSpace_gammaQuotient mod hγ
  have hF_cont : Continuous (fun q : G ⧸ gammaSubgroup γ ↦ periodizeQuot γ φ q * star (ψ q : ℂ)) :=
    (continuous_periodizeQuot hγ hφ_cont hφ).mul
      (continuous_star.comp (continuous_subtype_val.comp ψ.continuous))
  rw [integral_quotientHaarMeasure mod τ hτ μ₁ γ hF_cont.aestronglyMeasurable]
  have hψ_cont : Continuous (fun x : G ↦ φ x * star (ψ (x : G ⧸ gammaSubgroup γ) : ℂ)) :=
    hφ_cont.mul (continuous_star.comp
      (continuous_subtype_val.comp (ψ.continuous.comp QuotientGroup.continuous_mk)))
  have hψ_decay : HasExpDecay mod (fun x : G ↦ φ x * star (ψ (x : G ⧸ gammaSubgroup γ) : ℂ)) := by
    intro N
    obtain ⟨C, hC⟩ := hφ N
    refine ⟨C, fun x ↦ ?_⟩
    rw [norm_mul, norm_star, Circle.norm_coe, mul_one]
    exact hC x
  have hint := hψ_decay.integrable τ hτ μ₁ hψ_cont
  rw [integral_modulatedHaarMeasure_eq_integral_tsum mod τ hτ μ₁ hγ hint]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_fundamentalDomain mod γ) fun x _ ↦ ?_
  have hmk : ∀ k : ℤ, ((γ ^ k * x : G) : G ⧸ gammaSubgroup γ) = (x : G ⧸ gammaSubgroup γ) :=
    fun k ↦ by
      rw [QuotientGroup.eq]
      have hinv : (γ ^ k * x)⁻¹ * x = γ ^ (-k) := by
        rw [mul_inv_rev, mul_comm x⁻¹, mul_assoc, inv_mul_cancel, mul_one, zpow_neg]
      rw [hinv, mem_gammaSubgroup_iff]
      exact ⟨-k, rfl⟩
  simp only [periodizeQuot_mk, periodizeFun, hmk, tsum_mul_right]

end PeriodizeGamma

/-! ### $\chi|_{G^1}$-homogeneous periodization $\Phi_{\gamma,\chi}$ -/

section PeriodizeChar

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Auxiliary character integral on a compact commutative group with any Haar measure:
`∫ g : K, (η g : ℂ) dμ = μ.real univ` if `η = 1` and `0` if `η ≠ 1`. -/
private lemma integral_pontryaginDual_eq_ite {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsHaarMeasure] (η : PontryaginDual K) :
    ∫ g : K, (η g : ℂ) ∂μ = by
      classical exact if η = 1 then (μ.real Set.univ : ℂ) else 0 := by
  classical
  have : IsFiniteMeasure μ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  split_ifs with h
  · subst h
    have h1 : (fun g : K ↦ ((1 : PontryaginDual K) g : ℂ)) = fun _ ↦ (1 : ℂ) := rfl
    rw [h1, MeasureTheory.integral_const, Complex.real_smul, mul_one]
  · have hne : ∃ a : K, (η a : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      exact h (PontryaginDual.ext fun a ↦ Circle.ext (hall a))
    obtain ⟨a, ha⟩ := hne
    set I : ℂ := ∫ g : K, (η g : ℂ) ∂μ
    have hshift : (η a : ℂ) * I = I := by
      dsimp only [I]
      rw [← MeasureTheory.integral_const_mul]
      calc ∫ g : K, (η a : ℂ) * (η g : ℂ) ∂μ
          = ∫ g : K, (η (a * g) : ℂ) ∂μ := by
              refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
              dsimp only
              rw [map_mul]; exact (Circle.coe_mul (η a) (η g)).symm
        _ = ∫ g : K, (η g : ℂ) ∂μ := MeasureTheory.integral_mul_left_eq_self (fun g ↦ (η g : ℂ)) a
    have hzero : ((η a : ℂ) - 1) * I = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)

/-- Norm-one character projection operator along `μ₁` on `normOneSubgroup mod`:
`f ↦ (x ↦ ∫ g : normOneSubgroup mod, χ(g) * f(g * x) dμ₁(g))`. -/
def normOneProj (mod : G →ₜ* ℝ≥0ˣ) [MeasurableSpace G] (μ₁ : Measure (normOneSubgroup mod))
    (χ : PontryaginDual G) (f : G → ℂ) (x : G) : ℂ :=
  ∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * f ((g : G) * x) ∂μ₁

/-- The $\chi|_{G^1}$-homogeneous $\gamma^{\mathbb{Z}}$-periodization operator
$\Phi_{\gamma,\chi}$:
`x ↦ ∑' k : ℤ, ∫ g : normOneSubgroup mod, χ(g) * φ(γ ^ k * g * x) dμ₁(g)`. -/
def periodizeCharFun (mod : G →ₜ* ℝ≥0ˣ) [MeasurableSpace G] (μ₁ : Measure (normOneSubgroup mod))
    (γ : G) (χ : PontryaginDual G) (φ : G → ℂ) (x : G) : ℂ :=
  ∑' k : ℤ, ∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * x) ∂μ₁

/-- Definitional unfolding of `periodizeCharFun`. -/
theorem periodizeCharFun_def (mod : G →ₜ* ℝ≥0ˣ) [MeasurableSpace G]
    (μ₁ : Measure (normOneSubgroup mod)) (γ : G) (χ : PontryaginDual G) (φ : G → ℂ) (x : G) :
    periodizeCharFun mod μ₁ γ χ φ x =
      ∑' k : ℤ, ∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * x) ∂μ₁ :=
  rfl

/-- **Commutation / factorization**: `periodizeCharFun` factors as `normOneProj` applied to
`periodizeFun`. -/
theorem periodizeCharFun_eq_normOneProj_periodizeFun [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G)
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : HasExpDecay mod φ) (x : G) :
    periodizeCharFun mod μ₁ γ χ φ x = normOneProj mod μ₁ χ (periodizeFun γ φ) x := by
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  rw [periodizeCharFun, normOneProj]
  have hterm : ∀ g : normOneSubgroup mod,
      (χ (g : G) : ℂ) * periodizeFun γ φ ((g : G) * x) =
        ∑' k : ℤ, (χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * x) := fun g ↦ by
    simp only [periodizeFun, ← mul_assoc, tsum_mul_left]
  simp_rw [hterm]
  symm
  refine MeasureTheory.integral_tsum (fun k ↦ ?_) ?_
  · exact ((continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val)).mul
      (hφ_cont.comp ((continuous_const.mul continuous_subtype_val).mul
        continuous_const))).aestronglyMeasurable
  · obtain ⟨M, hM, hbd⟩ := hφ.exists_summable_bound_on_compact hγ isCompact_singleton
    have hM0 : ∀ k : ℤ, 0 ≤ M k := fun k ↦ (norm_nonneg _).trans (hbd k 1 x rfl)
    have hterm_le : ∀ k : ℤ,
        ∫⁻ g : normOneSubgroup mod, ‖(χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * x)‖ₑ ∂μ₁ ≤
          ENNReal.ofReal (M k) * μ₁ Set.univ := fun k ↦ by
      calc ∫⁻ g : normOneSubgroup mod, ‖(χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * x)‖ₑ ∂μ₁
          ≤ ∫⁻ _ : normOneSubgroup mod, ENNReal.ofReal (M k) ∂μ₁ := by
              refine lintegral_mono fun g ↦ ?_
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [norm_mul, Circle.norm_coe, one_mul]
              exact hbd k g x rfl
        _ = ENNReal.ofReal (M k) * μ₁ Set.univ := lintegral_const _
    refine ne_of_lt ((tsum_le_tsum hterm_le).trans_lt ?_)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ (measure_lt_top μ₁ Set.univ)
    rw [← ENNReal.ofReal_tsum_of_nonneg hM0 hM]
    exact ENNReal.ofReal_lt_top

/-- `periodizeCharFun` is invariant under multiplication by `γ`. -/
theorem periodizeCharFun_mul_gamma (mod : G →ₜ* ℝ≥0ˣ) [MeasurableSpace G]
    (μ₁ : Measure (normOneSubgroup mod)) (γ : G) (χ : PontryaginDual G) (φ : G → ℂ) (x : G) :
    periodizeCharFun mod μ₁ γ χ φ (γ * x) = periodizeCharFun mod μ₁ γ χ φ x := by
  have hshift : ∀ k : ℤ,
      (∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * (γ * x)) ∂μ₁) =
        ∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * φ (γ ^ (k + 1) * (g : G) * x) ∂μ₁ :=
    fun k ↦ by
      congr 1; ext g; congr 2
      rw [zpow_add_one]; ac_rfl
  simp only [periodizeCharFun, hshift]
  exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ))
    (fun k : ℤ ↦ ∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * x) ∂μ₁)

/-- `periodizeCharFun` is invariant under multiplication by any integer power `γ ^ n`. -/
theorem periodizeCharFun_mul_zpow_gamma (mod : G →ₜ* ℝ≥0ˣ) [MeasurableSpace G]
    (μ₁ : Measure (normOneSubgroup mod)) (γ : G) (χ : PontryaginDual G) (φ : G → ℂ)
    (n : ℤ) (x : G) :
    periodizeCharFun mod μ₁ γ χ φ (γ ^ n * x) = periodizeCharFun mod μ₁ γ χ φ x := by
  have hshift : ∀ k : ℤ,
      (∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * (γ ^ n * x)) ∂μ₁) =
        ∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * φ (γ ^ (k + n) * (g : G) * x) ∂μ₁ :=
    fun k ↦ by
      congr 1; ext g; congr 2
      rw [zpow_add]; ac_rfl
  simp only [periodizeCharFun, hshift]
  exact Equiv.tsum_eq (Equiv.addRight n)
    (fun k : ℤ ↦ ∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * x) ∂μ₁)

/-- Auxiliary identity: `star (z : ℂ) * (z : ℂ) = 1` for `z : Circle`. -/
private lemma star_coe_mul_coe_circle (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  change (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

/-- `normOneProj` transforms by `star (χ h)` under left translation by `h ∈ normOneSubgroup mod`. -/
theorem normOneProj_mul_normOne [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    (χ : PontryaginDual G) (f : G → ℂ) (h : normOneSubgroup mod) (x : G) :
    normOneProj mod μ₁ χ f ((h : G) * x) = star (χ (h : G) : ℂ) * normOneProj mod μ₁ χ f x := by
  rw [normOneProj, normOneProj, ← MeasureTheory.integral_const_mul]
  have hshift := MeasureTheory.integral_mul_left_eq_self (μ := μ₁)
    (fun g : normOneSubgroup mod ↦ star (χ (h : G) : ℂ) * ((χ (g : G) : ℂ) * f ((g : G) * x))) h
  rw [← hshift]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  have hmul : (χ ((h * g : normOneSubgroup mod) : G) : ℂ) = (χ (h : G) : ℂ) * (χ (g : G) : ℂ) := by
    change (χ ((h : G) * (g : G)) : ℂ) = _; rw [map_mul]; exact Circle.coe_mul _ _
  have hg : ((h * g : normOneSubgroup mod) : G) * x = (g : G) * ((h : G) * x) := by
    change (h : G) * (g : G) * x = _; rw [mul_comm (h : G) (g : G), mul_assoc]
  rw [hmul, hg, ← mul_assoc, ← mul_assoc, ← mul_assoc, star_coe_mul_coe_circle, one_mul]

/-- **$\chi|_{G^1}$-homogeneity of $\Phi_{\gamma,\chi}$**: left translation by
`h ∈ normOneSubgroup mod` multiplies `periodizeCharFun` by `star (χ h)`. -/
theorem periodizeCharFun_mul_normOne [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    (γ : G) (χ : PontryaginDual G) (φ : G → ℂ) (h : normOneSubgroup mod) (x : G) :
    periodizeCharFun mod μ₁ γ χ φ ((h : G) * x) =
      star (χ (h : G) : ℂ) * periodizeCharFun mod μ₁ γ χ φ x := by
  rw [periodizeCharFun, periodizeCharFun, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hEq :
      (∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * ((h : G) * x)) ∂μ₁) =
        normOneProj mod μ₁ χ (fun y ↦ φ (γ ^ k * y)) ((h : G) * x) := by
    simp only [normOneProj, mul_assoc]
  have hEq0 : (∫ g : normOneSubgroup mod, (χ (g : G) : ℂ) * φ (γ ^ k * (g : G) * x) ∂μ₁) =
      normOneProj mod μ₁ χ (fun y ↦ φ (γ ^ k * y)) x := by
    simp only [normOneProj, mul_assoc]
  rw [hEq, hEq0, normOneProj_mul_normOne]

/-- Left translation by `h⁻¹` for `h ∈ normOneSubgroup mod` multiplies `periodizeCharFun` by
`χ h`. -/
theorem periodizeCharFun_inv_mul_normOne [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    (γ : G) (χ : PontryaginDual G) (φ : G → ℂ) (h : normOneSubgroup mod) (x : G) :
    periodizeCharFun mod μ₁ γ χ φ ((h : G)⁻¹ * x) =
      (χ (h : G) : ℂ) * periodizeCharFun mod μ₁ γ χ φ x := by
  have hinv := periodizeCharFun_mul_normOne mod μ₁ γ χ φ h⁻¹ x
  change periodizeCharFun mod μ₁ γ χ φ ((h : G)⁻¹ * x) =
    star (χ (h : G)⁻¹ : ℂ) * periodizeCharFun mod μ₁ γ χ φ x at hinv
  have hstar : star (χ (h : G)⁻¹ : ℂ) = (χ (h : G) : ℂ) := by
    rw [map_inv, Circle.coe_inv_eq_conj]; exact Complex.conj_conj _
  rwa [hstar] at hinv

/-- **Extension independence**: `periodizeCharFun` depends on `χ` only through
its restriction `restrictNormOne mod χ` to `normOneSubgroup mod` (and is manifestly independent
of any choice of section `τ`). -/
theorem periodizeCharFun_eq_of_restrictNormOne_eq (mod : G →ₜ* ℝ≥0ˣ) [MeasurableSpace G]
    (μ₁ : Measure (normOneSubgroup mod)) (γ : G) {χ₁ χ₂ : PontryaginDual G}
    (hχ : restrictNormOne mod χ₁ = restrictNormOne mod χ₂) (φ : G → ℂ) :
    periodizeCharFun mod μ₁ γ χ₁ φ = periodizeCharFun mod μ₁ γ χ₂ φ := by
  ext x
  simp only [periodizeCharFun]
  refine tsum_congr fun k ↦ MeasureTheory.integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  have hg : χ₁ (g : G) = χ₂ (g : G) := by
    have := congrArg (fun η : PontryaginDual (normOneSubgroup mod) ↦ η g) hχ
    simpa [restrictNormOne_apply] using this
  rw [hg]

/-- Continuity of `normOneProj mod μ₁ χ f` for any continuous function `f : G → ℂ`. -/
theorem continuous_normOneProj [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    (χ : PontryaginDual G) {f : G → ℂ} (hf : Continuous f) :
    Continuous (normOneProj mod μ₁ χ f) := by
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let Cμ : ℝ := μ₁.real Set.univ
  have hCμ_nonneg : 0 ≤ Cμ := measureReal_nonneg
  let δ : ℝ := ε / (2 * (Cμ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hcont_mul : Continuous (fun p : normOneSubgroup mod × G ↦ f ((p.1 : G) * p.2)) :=
    hf.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)
  have hopen : IsOpen {p : normOneSubgroup mod × G |
      dist (f ((p.1 : G) * p.2)) (f ((p.1 : G) * x₀)) < δ} :=
    isOpen_lt (hcont_mul.dist (hf.comp ((continuous_subtype_val.comp continuous_fst).mul
      continuous_const))) continuous_const
  have hsub : (Set.univ : Set (normOneSubgroup mod)) ×ˢ {x₀} ⊆
      {p : normOneSubgroup mod × G | dist (f ((p.1 : G) * p.2)) (f ((p.1 : G) * x₀)) < δ} := by
    rintro ⟨g, x⟩ ⟨_, rfl⟩
    simp [hδ]
  obtain ⟨U, V, _, hVopen, hUuniv, hx₀V, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  refine Filter.mem_of_superset (hVopen.mem_nhds (hx₀V rfl)) fun x hxV ↦ ?_
  change dist (normOneProj mod μ₁ χ f x) (normOneProj mod μ₁ χ f x₀) < ε
  rw [dist_eq_norm, normOneProj, normOneProj]
  have hint : ∀ y : G,
      Integrable (fun g : normOneSubgroup mod ↦ (χ (g : G) : ℂ) * f ((g : G) * y)) μ₁ := fun y ↦
    ((continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val)).mul
      (hf.comp (continuous_subtype_val.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.integral_sub (hint x) (hint x₀)]
  have hbound : ∀ g : normOneSubgroup mod,
      ‖(χ (g : G) : ℂ) * f ((g : G) * x) - (χ (g : G) : ℂ) * f ((g : G) * x₀)‖ ≤ δ := fun g ↦ by
    rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul, ← dist_eq_norm]
    exact (hUV (a := (g, x)) ⟨hUuniv (mem_univ g), hxV⟩).le
  have hle := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ₁)
    (Eventually.of_forall hbound)
  calc ‖∫ g : normOneSubgroup mod,
          ((χ (g : G) : ℂ) * f ((g : G) * x) - (χ (g : G) : ℂ) * f ((g : G) * x₀)) ∂μ₁‖
      ≤ δ * Cμ := hle
    _ < ε := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (Cμ + 1))]
        nlinarith

/-- Continuity of `periodizeCharFun mod μ₁ γ χ φ` for continuous exponentially decaying `φ`. -/
theorem continuous_periodizeCharFun [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G)
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : HasExpDecay mod φ) :
    Continuous (periodizeCharFun mod μ₁ γ χ φ) := by
  have hEq : periodizeCharFun mod μ₁ γ χ φ = normOneProj mod μ₁ χ (periodizeFun γ φ) :=
    funext fun x ↦ periodizeCharFun_eq_normOneProj_periodizeFun μ₁ hγ χ hφ_cont hφ x
  rw [hEq]
  exact continuous_normOneProj μ₁ χ (continuous_periodizeFun hγ hφ_cont hφ)

/-- Descent of `periodizeCharFun mod μ₁ γ χ φ` to the compact quotient `G ⧸ gammaSubgroup γ`. -/
def periodizeCharQuot (mod : G →ₜ* ℝ≥0ˣ) [MeasurableSpace G] (μ₁ : Measure (normOneSubgroup mod))
    (γ : G) (χ : PontryaginDual G) (φ : G → ℂ) : G ⧸ gammaSubgroup γ → ℂ :=
  fun q ↦ Quotient.liftOn' q (periodizeCharFun mod μ₁ γ χ φ) fun x y hxy ↦ by
    obtain ⟨n, hn⟩ := (mem_gammaSubgroup_iff γ (x⁻¹ * y)).mp (QuotientGroup.leftRel_apply.mp hxy)
    have hy : y = γ ^ n * x := by
      calc y = x * (x⁻¹ * y) := by group
        _ = γ ^ n * x := by rw [← hn, mul_comm]
    rw [hy, periodizeCharFun_mul_zpow_gamma]

/-- Evaluation of `periodizeCharQuot` on cosets recovers `periodizeCharFun`. -/
@[simp]
theorem periodizeCharQuot_mk (mod : G →ₜ* ℝ≥0ˣ) [MeasurableSpace G]
    (μ₁ : Measure (normOneSubgroup mod)) (γ : G) (χ : PontryaginDual G) (φ : G → ℂ) (x : G) :
    periodizeCharQuot mod μ₁ γ χ φ (x : G ⧸ gammaSubgroup γ) =
      periodizeCharFun mod μ₁ γ χ φ x :=
  rfl

/-- `periodizeCharQuot` is continuous on `G ⧸ gammaSubgroup γ` for continuous exponentially
decaying `φ`. -/
theorem continuous_periodizeCharQuot [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G)
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : HasExpDecay mod φ) :
    Continuous (periodizeCharQuot mod μ₁ γ χ φ) :=
  (QuotientGroup.isQuotientMap_mk (gammaSubgroup γ)).continuous_iff.mpr
    (continuous_periodizeCharFun μ₁ hγ χ hφ_cont hφ)

/-- **Idempotence of `normOneProj`** (scaled by `μ₁.real univ`) on any function `f`:
`normOneProj χ (normOneProj χ f) = μ₁(G¹) • normOneProj χ f`. -/
theorem normOneProj_comp_normOneProj_same [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    (χ : PontryaginDual G) (f : G → ℂ) (x : G) :
    normOneProj mod μ₁ χ (normOneProj mod μ₁ χ f) x =
      (μ₁.real Set.univ : ℂ) * normOneProj mod μ₁ χ f x := by
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  rw [normOneProj]
  have hterm : ∀ g : normOneSubgroup mod,
      (χ (g : G) : ℂ) * normOneProj mod μ₁ χ f ((g : G) * x) = normOneProj mod μ₁ χ f x :=
    fun g ↦ by
      rw [normOneProj_mul_normOne, ← mul_assoc, mul_comm (χ (g : G) : ℂ),
        star_coe_mul_coe_circle, one_mul]
  simp_rw [hterm]
  rw [MeasureTheory.integral_const, Complex.real_smul]

/-- **Orthogonality of `normOneProj`** for characters with distinct restrictions to
`normOneSubgroup mod`: `normOneProj χ₁ (normOneProj χ₂ f) = 0`. -/
theorem normOneProj_comp_normOneProj_ne [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod]
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {χ₁ χ₂ : PontryaginDual G} (hne : restrictNormOne mod χ₁ ≠ restrictNormOne mod χ₂)
    (f : G → ℂ) (x : G) :
    normOneProj mod μ₁ χ₁ (normOneProj mod μ₁ χ₂ f) x = 0 := by
  classical
  rw [normOneProj]
  have hterm : ∀ g : normOneSubgroup mod,
      (χ₁ (g : G) : ℂ) * normOneProj mod μ₁ χ₂ f ((g : G) * x) =
        ((restrictNormOne mod χ₁ * (restrictNormOne mod χ₂)⁻¹) g : ℂ) *
          normOneProj mod μ₁ χ₂ f x := fun g ↦ by
    rw [normOneProj_mul_normOne, ← mul_assoc]
    congr 1
    rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply, restrictNormOne_apply,
      restrictNormOne_apply, Circle.coe_mul, Circle.coe_inv_eq_conj]; rfl
  simp_rw [hterm]
  rw [MeasureTheory.integral_mul_const, integral_pontryaginDual_eq_ite μ₁]
  have hne1 : restrictNormOne mod χ₁ * (restrictNormOne mod χ₂)⁻¹ ≠ 1 :=
    fun h ↦ hne (mul_inv_eq_one.mp h)
  simp [hne1]

/-- Master Fourier-coefficient identity for `periodizeCharQuot`:
`∫ q, Φ_{γ,χ}(φ)(q) * star (ψ q) dμ_γ = (∫ g : G¹, (χ * ψ)(g) dμ₁) * ∫ x, φ(x) * star (ψ x) dμ`. -/
private lemma integral_periodizeCharQuot_mul_star_eq_mul [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G)
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : HasExpDecay mod φ)
    (ψ : PontryaginDual (G ⧸ gammaSubgroup γ)) :
    ∫ q, periodizeCharQuot mod μ₁ γ χ φ q * star (ψ q : ℂ)
        ∂(quotientHaarMeasure mod τ hτ μ₁ γ) =
      (∫ g : normOneSubgroup mod,
        ((restrictNormOne mod χ *
          restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1) g : ℂ) ∂μ₁) *
        ∫ x, φ x * star (ψ (x : G ⧸ gammaSubgroup γ) : ℂ)
          ∂(modulatedHaarMeasure mod τ hτ μ₁) := by
  have : BorelSpace (G ⧸ gammaSubgroup γ) := borelSpace_gammaQuotient mod hγ
  have : T2Space (G ⧸ gammaSubgroup γ) := t2Space_gammaQuotient mod hγ
  have : CompactSpace (G ⧸ gammaSubgroup γ) := compactSpace_gammaQuotient mod hγ
  have : IsFiniteMeasure μ₁ := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  have : IsFiniteMeasure (quotientHaarMeasure mod τ hτ μ₁ γ) :=
    isFiniteMeasure_quotientHaarMeasure mod τ hτ μ₁ hγ
  have : (quotientHaarMeasure mod τ hτ μ₁ γ).IsHaarMeasure :=
    isHaarMeasure_quotientHaarMeasure mod τ hτ μ₁ hγ
  have : SecondCountableTopology (G ⧸ gammaSubgroup γ) :=
    (QuotientGroup.isOpenQuotientMap_mk (N := gammaSubgroup γ)).secondCountableTopology
  have : BorelSpace ((G ⧸ gammaSubgroup γ) × normOneSubgroup mod) := inferInstance
  set μγ := quotientHaarMeasure mod τ hτ μ₁ γ
  have hquot_eq : ∀ q : G ⧸ gammaSubgroup γ,
      periodizeCharQuot mod μ₁ γ χ φ q * star (ψ q : ℂ) =
        ∫ g : normOneSubgroup mod,
          (χ (g : G) : ℂ) * periodizeQuot γ φ ((g : G) * q) * star (ψ q : ℂ) ∂μ₁ := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [periodizeCharQuot_mk, periodizeCharFun_eq_normOneProj_periodizeFun μ₁ hγ χ hφ_cont hφ x,
      normOneProj, ← MeasureTheory.integral_mul_const]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    dsimp only
    have hmk : ((g : G) : G ⧸ gammaSubgroup γ) * (x : G ⧸ gammaSubgroup γ) =
        (((g : G) * x : G) : G ⧸ gammaSubgroup γ) :=
      (QuotientGroup.mk_mul (N := gammaSubgroup γ) (g : G) x).symm
    rw [hmk, periodizeQuot_mk]
  simp_rw [hquot_eq]
  let F : (G ⧸ gammaSubgroup γ) × normOneSubgroup mod → ℂ := fun p ↦
    (χ (p.2 : G) : ℂ) * periodizeQuot γ φ (((p.2 : G) : G ⧸ gammaSubgroup γ) * p.1) *
      star (ψ p.1 : ℂ)
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun p : (G ⧸ gammaSubgroup γ) × normOneSubgroup mod ↦
        (χ (p.2 : G) : ℂ)) :=
      continuous_subtype_val.comp (χ.continuous.comp (continuous_subtype_val.comp continuous_snd))
    have h2 : Continuous (fun p : (G ⧸ gammaSubgroup γ) × normOneSubgroup mod ↦
        periodizeQuot γ φ (((p.2 : G) : G ⧸ gammaSubgroup γ) * p.1)) :=
      (continuous_periodizeQuot hγ hφ_cont hφ).comp
        ((QuotientGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_snd)).mul
          continuous_fst)
    have h3 : Continuous (fun p : (G ⧸ gammaSubgroup γ) × normOneSubgroup mod ↦
        star (ψ p.1 : ℂ)) :=
      continuous_star.comp (continuous_subtype_val.comp (ψ.continuous.comp continuous_fst))
    exact (h1.mul h2).mul h3
  have hF_int : Integrable F (μγ.prod μ₁) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  change ∫ q, (∫ g, F (q, g) ∂μ₁) ∂μγ = _
  rw [MeasureTheory.integral_integral_swap hF_int]
  have hinner : ∀ g : normOneSubgroup mod,
      ∫ q, F (q, g) ∂μγ =
        ((restrictNormOne mod χ *
          restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1) g : ℂ) *
          ∫ q, periodizeQuot γ φ q * star (ψ q : ℂ) ∂μγ := fun g ↦ by
    let gq : G ⧸ gammaSubgroup γ := ((g : G) : G ⧸ gammaSubgroup γ)
    have htrans := MeasureTheory.integral_mul_left_eq_self (μ := μγ)
      (fun q : G ⧸ gammaSubgroup γ ↦ periodizeQuot γ φ q * star (ψ (gq⁻¹ * q) : ℂ)) gq
    have hsimp_lhs : (fun q : G ⧸ gammaSubgroup γ ↦ F (q, g)) =
        fun q ↦ (χ (g : G) : ℂ) * (periodizeQuot γ φ (gq * q) * star (ψ (gq⁻¹ * (gq * q)) : ℂ)) :=
      funext fun q ↦ by simp only [F, gq, inv_mul_cancel_left, mul_assoc]
    rw [hsimp_lhs, MeasureTheory.integral_const_mul, htrans]
    have hψ_mul : ∀ q : G ⧸ gammaSubgroup γ,
        star (ψ (gq⁻¹ * q) : ℂ) = (ψ gq : ℂ) * star (ψ q : ℂ) := fun q ↦ by
      rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, star_mul']
      congr 1; exact Complex.conj_conj _
    simp_rw [hψ_mul]
    have hrearr : (fun q : G ⧸ gammaSubgroup γ ↦
        periodizeQuot γ φ q * ((ψ gq : ℂ) * star (ψ q : ℂ))) =
        fun q ↦ (ψ gq : ℂ) * (periodizeQuot γ φ q * star (ψ q : ℂ)) :=
      funext fun q ↦ by ring
    rw [hrearr, MeasureTheory.integral_const_mul, ← mul_assoc]
    congr 1
    rw [PontryaginDual.mul_apply, restrictNormOne_apply, restrictNormOne_apply,
      quotientDualEquivGammaPerp_apply, Circle.coe_mul]
  simp_rw [hinner]
  rw [MeasureTheory.integral_mul_const,
    integral_periodizeQuot_mul_star mod τ hτ μ₁ hγ hφ_cont hφ ψ]

/-- **Fourier coefficient vanishing for $\Phi_{\gamma,\chi}$**: if the restriction of `ψ` to
`normOneSubgroup mod` does not equal `(restrictNormOne mod χ)⁻¹`, then the `ψ`-th Fourier
coefficient of `periodizeCharQuot mod μ₁ γ χ φ` vanishes. -/
theorem integral_periodizeCharQuot_mul_star_eq_zero [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G)
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : HasExpDecay mod φ)
    (ψ : PontryaginDual (G ⧸ gammaSubgroup γ))
    (hne : restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1 ≠
      (restrictNormOne mod χ)⁻¹) :
    ∫ q, periodizeCharQuot mod μ₁ γ χ φ q * star (ψ q : ℂ)
        ∂(quotientHaarMeasure mod τ hτ μ₁ γ) = 0 := by
  classical
  rw [integral_periodizeCharQuot_mul_star_eq_mul mod τ hτ μ₁ hγ χ hφ_cont hφ ψ,
    integral_pontryaginDual_eq_ite μ₁]
  have hne1 : restrictNormOne mod χ *
      restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1 ≠ 1 := fun h ↦
    hne (eq_inv_of_mul_eq_one_right h)
  simp [hne1]

/-- **Fourier coefficient selection formula for $\Phi_{\gamma,\chi}$**: if the restriction of `ψ`
to `normOneSubgroup mod` equals `(restrictNormOne mod χ)⁻¹`, then the `ψ`-th Fourier coefficient
of `periodizeCharQuot mod μ₁ γ χ φ` equals `μ₁(G¹)` times the Fourier integral of `φ` against
`ψ ∘ mk` over `G`. -/
theorem integral_periodizeCharQuot_mul_star_eq [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mod : G →ₜ* ℝ≥0ˣ) [IsModulation mod]
    (τ : ℝ≥0ˣ →ₜ* G) (hτ : Function.RightInverse τ mod)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure]
    {γ : G} (hγ : 1 < normVal mod γ) (χ : PontryaginDual G)
    {φ : G → ℂ} (hφ_cont : Continuous φ) (hφ : HasExpDecay mod φ)
    (ψ : PontryaginDual (G ⧸ gammaSubgroup γ))
    (heq : restrictNormOne mod (quotientDualEquivGammaPerp γ ψ).1 =
      (restrictNormOne mod χ)⁻¹) :
    ∫ q, periodizeCharQuot mod μ₁ γ χ φ q * star (ψ q : ℂ)
        ∂(quotientHaarMeasure mod τ hτ μ₁ γ) =
      (μ₁.real Set.univ : ℂ) *
        ∫ x, φ x * star (ψ (x : G ⧸ gammaSubgroup γ) : ℂ)
          ∂(modulatedHaarMeasure mod τ hτ μ₁) := by
  classical
  rw [integral_periodizeCharQuot_mul_star_eq_mul mod τ hτ μ₁ hγ χ hφ_cont hφ ψ,
    integral_pontryaginDual_eq_ite μ₁, heq, mul_inv_cancel]
  simp

end PeriodizeChar

/-! ### Slice-wise identification with 1D `periodizeReal` on $\mathbb{R}_{>0}$ -/

section PosRealSlice

/-- Pulling back an exponentially decaying Schwartz function `f : ExpSchwartzReal` along
`t ↦ Real.log (t : ℝ)` produces a function on `ℝ≥0ˣ` satisfying `HasExpDecay` for the identity
modulation `ContinuousMonoidHom.id ℝ≥0ˣ`. -/
theorem hasExpDecay_comp_log_posReal (f : ExpSchwartzReal) :
    HasExpDecay (ContinuousMonoidHom.id ℝ≥0ˣ) (fun t : ℝ≥0ˣ ↦ f (Real.log ((t : ℝ≥0) : ℝ))) := by
  intro N
  obtain ⟨C, hC⟩ := f.expDecay N 0
  refine ⟨C, fun t ↦ ?_⟩
  simpa [normVal_def] using hC (Real.log ((t : ℝ≥0) : ℝ))

/-- **Slice-wise connection with 1D periodization**: for `γ : ℝ≥0ˣ` with `1 < (γ : ℝ)` and
`f : ExpSchwartzReal`, the `γ^ℤ`-periodization of `t ↦ f (log t)` evaluated at `exp u` agrees
identically with `periodizeReal (log γ) f (u : AddCircle (log γ))`. -/
theorem periodizeFun_comp_log_posReal {γ : ℝ≥0ˣ} (hγ : 1 < ((γ : ℝ≥0) : ℝ))
    (f : ExpSchwartzReal) (u : ℝ) :
    let : Fact (0 < Real.log ((γ : ℝ≥0) : ℝ)) := ⟨Real.log_pos hγ⟩
    periodizeFun γ (fun t : ℝ≥0ˣ ↦ f (Real.log ((t : ℝ≥0) : ℝ)))
        (posRealExpEquiv (Multiplicative.ofAdd u)) =
      periodizeReal (Real.log ((γ : ℝ≥0) : ℝ)) f (u : AddCircle (Real.log ((γ : ℝ≥0) : ℝ))) := by
  dsimp only
  let : Fact (0 < Real.log ((γ : ℝ≥0) : ℝ)) := ⟨Real.log_pos hγ⟩
  rw [periodizeFun, periodizeReal_apply_coe]
  refine tsum_congr fun k ↦ ?_
  congr 1
  have hγ_pos : 0 < ((γ : ℝ≥0) : ℝ) := zero_lt_one.trans hγ
  have hmul : (((γ ^ k * posRealExpEquiv (Multiplicative.ofAdd u) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      ((γ : ℝ≥0) : ℝ) ^ k * Real.exp u := by
    simp [coe_posRealExpEquiv_apply]
  rw [hmul, Real.log_mul (zpow_ne_zero k hγ_pos.ne') (Real.exp_pos u).ne',
    Real.log_zpow, Real.log_exp, add_comm]

end PosRealSlice

end LocallyConvex.PeriodicSchauder
