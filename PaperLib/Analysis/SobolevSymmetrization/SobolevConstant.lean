module

public import PaperLib.Analysis.EllipticBoundaryContinuity.ContinuousRepresentative
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Morrey

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sharp Sobolev Constants and Complex-Pair Sobolev Modulus

Sharp Sobolev embedding constants on `W^{1,p}_0(Ω, μ)` (`TauCeti.W1p0`) over a finite-dimensional
real inner product space `E` with additive Haar measure `μ`, together with the complex-pair
Sobolev modulus `W1p0.absPair`:

## Main declarations

* `TauCeti.esobolevConstant`, `TauCeti.sobolevConstant`: extended-real and real sharp Sobolev
  constants `K_{q,p}(Ω)` on `W^{1,p}_0(Ω, μ)`, with sharpness characterization
  (`esobolevConstant_le_iff`), positivity (`esobolevConstant_pos`, `sobolevConstant_pos`),
  finiteness in critical, subcritical, and Morrey supercritical regimes, domain monotonicity
  (`esobolevConstant_mono`), translation/dilation scaling (`esobolevConstant_vadd`,
  `esobolevConstant_smul`), and critical domain invariance
  (`esobolevConstant_eq_top_of_critical`).
* `TauCeti.W1p0.isContinuousRepresentative_morreyRepresentative`: canonical continuous
  zero-boundary representative in the Morrey regime `finrank ℝ E < p < ∞`.
* `TauCeti.W1p0.absPair`: complex-pair Sobolev modulus representing `√(uRe² + uIm²)` in
  `W^{1,p}_0(Ω, μ)` (`1 < p < ∞`), with pointwise gradient inequality
  `W1p0.norm_gradient_absPair_le_ae`, integrated `p`-energy bound
  `W1p0.integral_norm_gradient_absPair_rpow_le`, commutativity, and reduction to `W1p.abs`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise Topology

namespace TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup

/-! ### Sharp Sobolev constants: definitions, monotonicity, positivity, and finiteness -/

section Defs

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Sharp extended-real Sobolev constant `K_{q,p}(Ω)` on `W^{1,p}_0(Ω, μ)`. -/
def esobolevConstant (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (q p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ℝ≥0∞ :=
  ⨆ (u : W1p0 mu Omega p) (_ : ‖W1p.gradient (u : W1p mu Omega p)‖ₑ ≠ 0),
    eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) /
      ‖W1p.gradient (u : W1p mu Omega p)‖ₑ

/-- Definitional unfolding of `TauCeti.esobolevConstant`. -/
theorem esobolevConstant_def (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (q p : ℝ≥0∞) [Fact (1 ≤ p)] :
    esobolevConstant mu Omega q p =
      ⨆ (u : W1p0 mu Omega p) (_ : ‖W1p.gradient (u : W1p mu Omega p)‖ₑ ≠ 0),
        eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) /
          ‖W1p.gradient (u : W1p mu Omega p)‖ₑ := by rfl

/-- Real-valued sharp Sobolev constant `K_{q,p}(Ω) = (esobolevConstant mu Omega q p).toReal`. -/
def sobolevConstant (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (q p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ℝ := (esobolevConstant mu Omega q p).toReal

/-- Definitional unfolding of `TauCeti.sobolevConstant`. -/
theorem sobolevConstant_def (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (q p : ℝ≥0∞) [Fact (1 ≤ p)] :
    sobolevConstant mu Omega q p = (esobolevConstant mu Omega q p).toReal := by rfl

end Defs

section SobolevConstant

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega Omega₁ Omega₂ : Opens E} {q p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem w1p0_eq_zero_of_value_ae {u : W1p0 mu Omega p}
    (h : (W1p.value (u : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict Omega] 0) : u = 0 :=
  Subtype.ext <| W1p.ext_value <|
    (Lp.ext (h.trans (Lp.coeFn_zero ℝ p (mu.restrict Omega)).symm)).trans
      (by rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero])

/-- The real-valued sharp Sobolev constant is nonnegative. -/
theorem sobolevConstant_nonneg : 0 ≤ sobolevConstant mu Omega q p := ENNReal.toReal_nonneg

/-- Core Sobolev inequality for `u ∈ W^{1,p}_0(Ω, μ)` with nonzero weak gradient:
`‖u‖_{L^q(Ω)} ≤ K_{q,p}(Ω) ‖∇u‖_{L^p(Ω)}`. -/
theorem eLpNorm_value_le_esobolevConstant_mul {u : W1p0 mu Omega p}
    (hu : ‖W1p.gradient (u : W1p mu Omega p)‖ₑ ≠ 0) :
    eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) ≤
      esobolevConstant mu Omega q p * ‖W1p.gradient (u : W1p mu Omega p)‖ₑ :=
  (ENNReal.div_le_iff hu eNorm_ne_top).1 <| le_iSup₂ (f := fun (v : W1p0 mu Omega p)
    (_ : ‖W1p.gradient (v : W1p mu Omega p)‖ₑ ≠ 0) ↦
      eLpNorm (W1p.value (v : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) /
        ‖W1p.gradient (v : W1p mu Omega p)‖ₑ) u hu

/-- Sharpness characterization: `K_{q,p}(Ω) ≤ C` iff `‖u‖_{L^q(Ω)} ≤ C ‖∇u‖_{L^p(Ω)}` for all
`u ∈ W^{1,p}_0(Ω, μ)` with nonzero weak gradient. -/
theorem esobolevConstant_le_iff {C : ℝ≥0∞} :
    esobolevConstant mu Omega q p ≤ C ↔
      ∀ u : W1p0 mu Omega p, ‖W1p.gradient (u : W1p mu Omega p)‖ₑ ≠ 0 →
        eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) ≤
          C * ‖W1p.gradient (u : W1p mu Omega p)‖ₑ := by
  rw [esobolevConstant_def, iSup₂_le_iff]
  exact ⟨fun h u hu ↦ (ENNReal.div_le_iff hu eNorm_ne_top).1 (h u hu),
    fun h u hu ↦ (ENNReal.div_le_iff hu eNorm_ne_top).2 (h u hu)⟩

/-- On a finite-measure open set in positive dimension, a `W^{1,p}_0(Ω, μ)` function (`1 ≤ p < ∞`)
with zero weak gradient vanishes identically. -/
theorem eq_zero_of_gradient_eq_zero_of_measure_ne_top [Nontrivial E] (hp : p ≠ ∞)
    (hOmega : mu (Omega : Set E) ≠ ∞) {u : W1p0 mu Omega p}
    (hgrad : W1p.gradient (u : W1p mu Omega p) = 0) : u = 0 := by
  have hp_coe : ((p.toNNReal : ℝ≥0) : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp
  have hle := W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (q := p.toNNReal)
    (δ := 0) hp hOmega (le_of_eq hp_coe.symm) (by rw [ENNReal.coe_toNNReal_eq_toReal, sub_self])
    (inv_pos.2 (Nat.cast_pos.2 finrank_pos)) ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)
  rw [hp_coe, hgrad, eNorm_zero, mul_zero, nonpos_iff_eq_zero] at hle
  exact w1p0_eq_zero_of_value_ae <|
    (eLpNorm_eq_zero_iff (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').1 hle

/-- Unconditional sharp Sobolev inequality on finite-measure open sets (`1 ≤ p < ∞`). -/
theorem eLpNorm_value_le_esobolevConstant_mul_of_measure_ne_top [Nontrivial E] (hp : p ≠ ∞)
    (hOmega : mu (Omega : Set E) ≠ ∞) (u : W1p0 mu Omega p) :
    eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) ≤
      esobolevConstant mu Omega q p * ‖W1p.gradient (u : W1p mu Omega p)‖ₑ := by
  by_cases hgrad : ‖W1p.gradient (u : W1p mu Omega p)‖ₑ = 0
  · obtain rfl := eq_zero_of_gradient_eq_zero_of_measure_ne_top hp hOmega (eNorm_eq_zero.1 hgrad)
    have hv : W1p.value ((0 : W1p0 mu Omega p) : W1p mu Omega p) = 0 := by
      rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
    rw [hv, eLpNorm_congr_ae (Lp.coeFn_zero ℝ p (mu.restrict Omega)), eLpNorm_zero]; exact bot_le
  · exact eLpNorm_value_le_esobolevConstant_mul hgrad

/-- **Positivity**: `0 < K_{q,p}(Ω)` on every nonempty open set `Ω` in positive dimension (`q ≠ 0`).
-/
theorem esobolevConstant_pos [Nontrivial E] (hOmega : (Omega : Set E).Nonempty) (hq : q ≠ 0) :
    0 < esobolevConstant mu Omega q p := by
  obtain ⟨x₀, hx₀⟩ := hOmega
  obtain ⟨g, hgs, hgc, hg, -, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Omega.isOpen.mem_nhds hx₀)
  let phi : 𝓓(Omega, ℝ) := ⟨g, hg, hgc, hgs⟩
  let u : W1p0 mu Omega p :=
    ⟨W1p.ofTestFunctionₗ mu Omega p phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
  have hval_ne : eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) ≠ 0 := by
    intro h0
    have heq := Measure.eqOn_open_of_ae_eq ((W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p)
      phi).symm.trans ((eLpNorm_eq_zero_iff hq).1 h0)) Omega.isOpen hg.continuous.continuousOn
        continuousOn_const
    linarith [show g x₀ = 0 from heq hx₀]
  have hgrad_ne : ‖W1p.gradient (u : W1p mu Omega p)‖ₑ ≠ 0 := by
    intro h0
    have hconst := is_const_of_fderiv_eq_zero (hg.differentiable (by simp))
      (congrFun ((Continuous.ae_eq_iff_eq mu (hg.continuous_fderiv (by simp)) continuous_const).1 <|
        (eLpNorm_eq_zero_iff (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').1 <| by
          simpa [u, phi, W1p.gradient_ofTestFunctionₗ,
            enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv] using h0))
    obtain ⟨y, hy⟩ : ∃ y : E, y ∉ tsupport g := by
      by_contra hall; push Not at hall
      exact NormedSpace.unbounded_univ ℝ E (hgc.isBounded.subset fun y _ ↦ hall y)
    linarith [hconst x₀ y, image_eq_zero_of_notMem_tsupport hy]
  exact (ENNReal.div_pos hval_ne eNorm_ne_top).trans_le (le_iSup₂ (f := fun (v : W1p0 mu Omega p)
    (_ : ‖W1p.gradient (v : W1p mu Omega p)‖ₑ ≠ 0) ↦
      eLpNorm (W1p.value (v : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) /
        ‖W1p.gradient (v : W1p mu Omega p)‖ₑ) u hgrad_ne)

/-- Positivity of `sobolevConstant` when finite on a nonempty open set (`q ≠ 0`). -/
theorem sobolevConstant_pos [Nontrivial E] (hOmega : (Omega : Set E).Nonempty) (hq : q ≠ 0)
    (hfin : esobolevConstant mu Omega q p ≠ ∞) : 0 < sobolevConstant mu Omega q p :=
  ENNReal.toReal_pos (esobolevConstant_pos hOmega hq).ne' hfin

/-- **Finiteness at the critical Sobolev exponent** on arbitrary open sets. -/
theorem esobolevConstant_ne_top_critical (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) : esobolevConstant mu Omega q p ≠ ∞ :=
  ne_top_of_le_ne_top (b := (SNormLESNormFDerivOfEqConst ℝ mu p.toReal : ℝ≥0∞)) ENNReal.coe_ne_top
    (esobolevConstant_le_iff.2 fun u _ ↦ W1p.eLpNorm_value_le_mul_enorm_gradient hq hexp
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2))

/-- **Finiteness for `1 ≤ p < n` and `q ≤ p⋆`** on bounded open sets. -/
theorem esobolevConstant_ne_top_of_le_critical (hpn : p < (finrank ℝ E : ℝ≥0∞))
    (hq : q ≠ ∞) (hpq : p.toReal⁻¹ - (finrank ℝ E : ℝ)⁻¹ ≤ q.toReal⁻¹)
    (hOmega : IsBounded (Omega : Set E)) : esobolevConstant mu Omega q p ≠ ∞ := by
  lift q to ℝ≥0 using hq; rw [ENNReal.coe_toReal] at hpq
  exact ne_top_of_le_ne_top
    (b := (eLpNormLESNormFDerivOfLeConst ℝ mu (Omega : Set E) p.toNNReal q : ℝ≥0∞))
    ENNReal.coe_ne_top (esobolevConstant_le_iff.2 fun u _ ↦
      W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded hpn hpq hOmega
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2))

/-- **Finiteness in the subcritical/borderline range** (`1 ≤ p < ∞`, `q < ∞`,
`p⁻¹ < q⁻¹ + (finrank ℝ E)⁻¹`) on finite-measure open sets in positive dimension. -/
theorem esobolevConstant_ne_top_of_subcritical [Nontrivial E] (hp : p ≠ ∞)
    (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹)
    (hOmega : mu (Omega : Set E) ≠ ∞) : esobolevConstant mu Omega q p ≠ ∞ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ne_top_of_le_ne_top (b := (0 : ℝ≥0∞)) ENNReal.zero_ne_top <|
      esobolevConstant_le_iff.2 fun _ _ ↦ by
        rw [eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]; exact bot_le
  rcases le_total q p with hqp | hpq'
  · have hp_coe : ((p.toNNReal : ℝ≥0) : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp
    have hpoin (u : W1p0 mu Omega p) :=
      W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (q := p.toNNReal)
        (δ := 0) hp hOmega (le_of_eq hp_coe.symm)
        (by rw [ENNReal.coe_toNNReal_eq_toReal, sub_self])
        (inv_pos.2 (Nat.cast_pos.2 finrank_pos)) ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)
    have hle := esobolevConstant_le_iff.2 fun u _ ↦
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp (Lp.aestronglyMeasurable _)).trans <| by
        have hp_u := hpoin u; rw [hp_coe] at hp_u
        rw [mul_comm, Measure.restrict_apply_univ, one_div, one_div, mul_assoc]
        exact mul_le_mul_right hp_u _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.2 (inv_anti₀ (ENNReal.toReal_pos hq0 hq) (ENNReal.toReal_mono hp hqp))) hOmega)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by rw [sub_zero]; positivity) hOmega))) hle
  · have hgap : p.toReal⁻¹ - q.toReal⁻¹ < (finrank ℝ E : ℝ)⁻¹ := by
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      have hn0 : (finrank ℝ E : ℝ≥0∞) ≠ 0 := by exact_mod_cast finrank_pos.ne'
      have h := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.2 hp0)
        (ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hq0, ENNReal.inv_ne_top.2 hn0⟩)).2 hpq
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hq0) (ENNReal.inv_ne_top.2 hn0)] at h
      simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast] at h; linarith
    lift q to ℝ≥0 using hq; rw [ENNReal.coe_toReal] at hgap
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hgap.le) hOmega)) (esobolevConstant_le_iff.2
        fun u _ ↦ W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt hp hOmega hpq' rfl
          hgap ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2))

/-- **Domain monotonicity**: `Ω₁ ⊆ Ω₂ → K_{q,p}(Ω₁) ≤ K_{q,p}(Ω₂)`. -/
theorem esobolevConstant_mono (hsub : Omega₁ ≤ Omega₂) :
    esobolevConstant mu Omega₁ q p ≤ esobolevConstant mu Omega₂ q p := by
  rw [esobolevConstant_le_iff]; intro u hu
  let u' : W1p0 mu Omega₂ p := W1p0.extendByZeroL hsub u
  have hgrad_eq : ‖W1p.gradient (u' : W1p mu Omega₂ p)‖ₑ =
      ‖W1p.gradient (u : W1p mu Omega₁ p)‖ₑ := by
    rw [eNorm_eq_iff_norm_eq, W1p0.norm_gradient_extendByZeroL]
  have hval_eq : eLpNorm (W1p.value (u' : W1p mu Omega₂ p) : E → ℝ) q (mu.restrict Omega₂) =
      eLpNorm (W1p.value (u : W1p mu Omega₁ p) : E → ℝ) q (mu.restrict Omega₁) := by
    rw [eLpNorm_congr_ae (W1p0.value_extendByZeroL hsub u ▸
        coeFn_extendByZeroLpₗᵢ ℝ Omega₁.isOpen.nullMeasurableSet
          (SetLike.coe_subset_coe.2 hsub) _),
      eLpNorm_indicator_eq_eLpNorm_restrict Omega₁.isOpen.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.2 hsub)]
  rw [← hval_eq, ← hgrad_eq]; exact eLpNorm_value_le_esobolevConstant_mul (hgrad_eq.symm ▸ hu)

private theorem eLpNorm_comp_affine_restrict {F : Type*} [NormedAddCommGroup F] {Omega' : Opens E}
    (x₀ : E) {r : ℝ} (hr : 0 < r) (h : (Omega' : Set E) = x₀ +ᵥ (r • (Omega : Set E)))
    {f : E → F} (hf : AEStronglyMeasurable f (mu.restrict Omega)) (s : ℝ≥0∞) :
    eLpNorm (fun y ↦ f (r⁻¹ • (y - x₀))) s (mu.restrict Omega') =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / s.toReal)) * eLpNorm f s (mu.restrict Omega) := by
  have hpre : (Omega' : Set E) = (fun y ↦ r⁻¹ • (y - x₀)) ⁻¹' (Omega : Set E) := by
    ext y; rw [h, Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem,
      Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', vadd_eq_add, neg_add_eq_sub]
  let g : E → F := fun z ↦ (Omega : Set E).indicator f (z - r⁻¹ • x₀)
  have hind : (Omega' : Set E).indicator (fun y ↦ f (r⁻¹ • (y - x₀))) = fun y ↦ g (r⁻¹ • y) := by
    ext y; by_cases hy : r⁻¹ • y - r⁻¹ • x₀ ∈ (Omega : Set E) <;> simp [g, hpre, smul_sub, hy]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict Omega'.isOpen.measurableSet.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict Omega.isOpen.measurableSet.nullMeasurableSet,
    hind, Measure.eLpNorm_comp_inv_smul mu g hr.ne' s, abs_of_pos hr]
  exact congrArg (_ * ·) <| eLpNorm_comp_measurePreserving
    ((aestronglyMeasurable_indicator_iff Omega.isOpen.measurableSet).2 hf)
    (measurePreserving_sub_right mu (r⁻¹ • x₀))

private theorem esobolevConstant_affine_le {Omega' : Opens E} (x₀ : E) {r : ℝ} (hr : 0 < r)
    (h : (Omega' : Set E) = x₀ +ᵥ (r • (Omega : Set E))) (hp : p ≠ ∞) :
    ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / q.toReal - (finrank ℝ E : ℝ) / p.toReal + 1)) *
        esobolevConstant mu Omega q p ≤ esobolevConstant mu Omega' q p := by
  let Φ : E → E := fun y ↦ r⁻¹ • (y - x₀)
  have hΦ_diff : DifferentiableOn ℝ Φ Omega' :=
    ((differentiable_id.sub (differentiable_const x₀)).const_smul r⁻¹).differentiableOn
  have hΦ_fd (y : E) : fderiv ℝ Φ y = r⁻¹ • ContinuousLinearMap.id ℝ E :=
    (((hasFDerivAt_id y).sub_const x₀).const_smul r⁻¹).fderiv
  have hΦ_inj : InjOn Φ Omega' := fun _ _ _ _ heq ↦
    sub_left_inj.1 (smul_right_injective E (inv_ne_zero hr.ne') heq)
  have hΦ_pre : (Omega' : Set E) = Φ ⁻¹' (Omega : Set E) := by
    ext y; rw [h, Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem,
      Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', vadd_eq_add, neg_add_eq_sub]
  have hΦ_maps : MapsTo Φ Omega' Omega := fun _ hy ↦ by rwa [hΦ_pre] at hy
  have hΦ_L : ∀ y ∈ (Omega' : Set E), ‖fderiv ℝ Φ y‖ ≤ r⁻¹ := fun y _ ↦ by
    rw [hΦ_fd y, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) ContinuousLinearMap.norm_id_le
  have hc_pos : 0 < (r⁻¹) ^ finrank ℝ E := pow_pos (inv_pos.2 hr) _
  have hΦ_det : ∀ y ∈ (Omega' : Set E), (r⁻¹) ^ finrank ℝ E ≤ |(fderiv ℝ Φ y).det| := fun y _ ↦ by
    simp [hΦ_fd y, ContinuousLinearMap.det, LinearMap.det_smul, abs_of_pos hr]
  set s := ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / q.toReal - (finrank ℝ E : ℝ) / p.toReal + 1))
  set sq := ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / q.toReal))
  set sp := ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - 1))
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2
    (Real.rpow_pos_of_pos hr _)).ne') (Or.inl ENNReal.ofReal_ne_top), ENNReal.div_eq_inv_mul,
    esobolevConstant_le_iff]; intro u hu
  let u' : W1p0 mu Omega' p :=
    ⟨W1p.compL Φ hp hΦ_diff hΦ_inj hΦ_maps hΦ_L hc_pos hΦ_det (u : W1p mu Omega p),
     W1p.compL_mem_w1p0Submodule Φ hp hΦ_diff hΦ_inj hΦ_maps hΦ_L hc_pos hΦ_det
       ((Homeomorph.subRight x₀).trans
         (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))).isProperMap hΦ_pre u.2⟩
  have hval_eq : eLpNorm (W1p.value (u' : W1p mu Omega' p) : E → ℝ) q (mu.restrict Omega') =
      sq * eLpNorm (W1p.value (u : W1p mu Omega p) : E → ℝ) q (mu.restrict Omega) :=
    (eLpNorm_congr_ae (W1p.value_compL_ae Φ hp hΦ_diff hΦ_inj hΦ_maps hΦ_L hc_pos hΦ_det _)).trans
      (eLpNorm_comp_affine_restrict x₀ hr h (Lp.aestronglyMeasurable _) q)
  have hgrad_eq : ‖W1p.gradient (u' : W1p mu Omega' p)‖ₑ =
      sp * ‖W1p.gradient (u : W1p mu Omega p)‖ₑ := by
    rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (g := r⁻¹ • fun y ↦
      W1p.gradient (u : W1p mu Omega p) (Φ y)) ((W1p.gradient_compL_ae Φ hp hΦ_diff hΦ_inj
        hΦ_maps hΦ_L hc_pos hΦ_det _).mono fun y hy ↦ by
          rw [hy]; dsimp only; rw [hΦ_fd y, map_smul, ContinuousLinearMap.adjoint_id, smul_apply,
            ContinuousLinearMap.id_apply, Pi.smul_apply]),
      eLpNorm_const_smul, eLpNorm_comp_affine_restrict x₀ hr h (Lp.aestronglyMeasurable _) p,
      ← mul_assoc, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hr),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le)]
    dsimp only [sp]; rw [Real.rpow_sub hr, Real.rpow_one, mul_comm r⁻¹, ← div_eq_mul_inv]
  have hmain := eLpNorm_value_le_esobolevConstant_mul (q := q)
    (hgrad_eq.symm ▸ mul_ne_zero (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne' hu)
  rw [hval_eq, hgrad_eq, mul_comm sq] at hmain
  have hcomb : sq⁻¹ * sp = s⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _),
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr _),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le,
      ← Real.rpow_add hr]; congr 2; ring
  have hle := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2
    (Real.rpow_pos_of_pos hr _)).ne') (Or.inl ENNReal.ofReal_ne_top)).2 hmain
  rw [ENNReal.div_eq_inv_mul] at hle; exact hle.trans_eq (by rw [← hcomb]; ring)

/-- **Translation invariance of the sharp Sobolev constant** (`1 ≤ p < ∞`). -/
theorem esobolevConstant_vadd {Omega' : Opens E} (x₀ : E)
    (h : (Omega' : Set E) = x₀ +ᵥ (Omega : Set E)) (hp : p ≠ ∞) :
    esobolevConstant mu Omega' q p = esobolevConstant mu Omega q p := by
  have h1 := esobolevConstant_affine_le (mu := mu) (Omega := Omega') (Omega' := Omega) (q := q)
    (-x₀) (zero_lt_one (α := ℝ)) (by rw [one_smul, h, neg_vadd_vadd]) hp
  have h2 := esobolevConstant_affine_le (mu := mu) (Omega := Omega) (Omega' := Omega') (q := q)
    x₀ (zero_lt_one (α := ℝ)) (by rw [one_smul, h]) hp
  simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1 h2; exact le_antisymm h1 h2

/-- **Dilation scaling**: `K_{q,p}(r • Ω) = r ^ (n / q - n / p + 1) * K_{q,p}(Ω)` (`r > 0`,
`1 ≤ p < ∞`, with `n / ∞ = 0`). -/
theorem esobolevConstant_smul {Omega' : Opens E} {r : ℝ} (hr : 0 < r)
    (h : (Omega' : Set E) = r • (Omega : Set E)) (hp : p ≠ ∞) :
    esobolevConstant mu Omega' q p =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / q.toReal - (finrank ℝ E : ℝ) / p.toReal + 1)) *
        esobolevConstant mu Omega q p := by
  set e : ℝ := (finrank ℝ E : ℝ) / q.toReal - (finrank ℝ E : ℝ) / p.toReal + 1
  have hmul : ENNReal.ofReal (r ^ e) * ENNReal.ofReal ((r⁻¹) ^ e) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le e), Real.inv_rpow hr.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hr e).ne', ENNReal.ofReal_one]
  refine le_antisymm ?_ (esobolevConstant_affine_le (mu := mu) (q := q) 0 hr
    (by rw [zero_vadd, h]) hp)
  calc esobolevConstant mu Omega' q p
      = ENNReal.ofReal (r ^ e) * (ENNReal.ofReal ((r⁻¹) ^ e) * esobolevConstant mu Omega' q p) := by
          rw [← mul_assoc, hmul, one_mul]
    _ ≤ _ := mul_le_mul_right (esobolevConstant_affine_le (mu := mu) (q := q) 0 (inv_pos.2 hr)
          (by rw [zero_vadd, h, inv_smul_smul₀ hr.ne']) hp) _

/-- **Dilation scaling for `q = ∞`**: `K_{∞,p}(r • Ω) = r ^ (1 - n / p) * K_{∞,p}(Ω)`. -/
theorem esobolevConstant_smul_top {Omega' : Opens E} {r : ℝ} (hr : 0 < r)
    (h : (Omega' : Set E) = r • (Omega : Set E)) (hp : p ≠ ∞) :
    esobolevConstant mu Omega' ∞ p =
      ENNReal.ofReal (r ^ (1 - (finrank ℝ E : ℝ) / p.toReal)) * esobolevConstant mu Omega ∞ p := by
  simpa [sub_eq_add_neg, add_comm] using esobolevConstant_smul (q := ∞) hr h hp

/-- **Critical scale invariance**: `K_{q,p}(r • Ω) = K_{q,p}(Ω)` at `q⁻¹ + n⁻¹ = p⁻¹`. -/
theorem esobolevConstant_smul_critical {Omega' : Opens E} {r : ℝ} (hr : 0 < r)
    (h : (Omega' : Set E) = r • (Omega : Set E)) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    esobolevConstant mu Omega' q p = esobolevConstant mu Omega q p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [esobolevConstant_smul hr h (ne_top_of_inv_add_inv_eq_inv hexp),
    show (finrank ℝ E : ℝ) / q.toReal - (finrank ℝ E : ℝ) / p.toReal + 1 = 0 by
      linarith [natCast_div_toReal_add_one_of_inv_add_inv_eq_inv hp0 hexp],
    Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- **Critical domain invariance**: `K_{q,p}(Ω) = K_{q,p}(E)` for every nonempty open `Ω` at
`q⁻¹ + n⁻¹ = p⁻¹` (`q < ∞`). -/
theorem esobolevConstant_eq_top_of_critical (hOmega : (Omega : Set E).Nonempty) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    esobolevConstant mu Omega q p = esobolevConstant mu ⊤ q p := by
  refine le_antisymm (esobolevConstant_mono le_top) ?_
  have hp_top : p ≠ ∞ := ne_top_of_inv_add_inv_eq_inv hexp
  have : Nontrivial E := nontrivial_of_finrank_pos <| Nat.pos_of_ne_zero <|
    ne_zero_of_inv_add_inv_eq_inv (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hexp
  set C : ℝ≥0 := (esobolevConstant mu Omega q p).toNNReal
  have hC : (C : ℝ≥0∞) = esobolevConstant mu Omega q p :=
    ENNReal.coe_toNNReal (esobolevConstant_ne_top_critical hq hexp)
  refine esobolevConstant_le_iff.2 fun u _ ↦ hC ▸ W1p.eLpNorm_value_le_of_forall_testFunction
    (fun phi ↦ ?_) ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)
  rw [hC]; obtain ⟨x₀, hx₀⟩ := hOmega
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  obtain ⟨R, hR⟩ := phi.hasCompactSupport.isCompact.isBounded.subset_ball (0 : E)
  set R' : ℝ := max R 1; have hR'_pos : 0 < R' := zero_lt_one.trans_le (le_max_right R 1)
  let B_R : Opens E := ⟨ball (0 : E) R', isOpen_ball⟩
  let B_δ : Opens E := ⟨ball x₀ δ, isOpen_ball⟩
  have htsupp : tsupport (phi : E → ℝ) ⊆ (B_R : Set E) :=
    hR.trans (ball_subset_ball (le_max_left R 1))
  let phi_R : 𝓓(B_R, ℝ) := ⟨phi, phi.contDiff, phi.hasCompactSupport, htsupp⟩
  let w : W1p0 mu B_R p :=
    ⟨W1p.ofTestFunctionₗ mu B_R p phi_R, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi_R⟩
  have hK_le : esobolevConstant mu B_R q p ≤ esobolevConstant mu Omega q p := by
    have haff : (B_δ : Set E) = x₀ +ᵥ ((δ / R') • (B_R : Set E)) := by
      rw [show (δ / R') • (B_R : Set E) = ball (0 : E) δ by
        change (δ / R') • ball (0 : E) R' = ball (0 : E) δ
        rw [smul_ball (div_pos hδ hR'_pos).ne', smul_zero,
          Real.norm_of_nonneg (div_pos hδ hR'_pos).le, div_mul_cancel₀ _ hR'_pos.ne']]
      ext y; simp [B_δ, dist_eq_norm]
    have hle1 := esobolevConstant_affine_le (mu := mu) (q := q) x₀ (div_pos hδ hR'_pos) haff hp_top
    rw [show (finrank ℝ E : ℝ) / q.toReal - (finrank ℝ E : ℝ) / p.toReal + 1 = 0 by
      linarith [natCast_div_toReal_add_one_of_inv_add_inv_eq_inv
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hexp],
      Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hle1
    exact hle1.trans (esobolevConstant_mono (mu := mu) hball_sub)
  have hval_w : eLpNorm (W1p.value (w : W1p mu B_R p) : E → ℝ) q (mu.restrict B_R) =
      eLpNorm (phi : E → ℝ) q mu := by
    rw [W1p.value_ofTestFunctionₗ, eLpNorm_congr_ae (testFunctionLp_apply_ae p phi_R)]
    exact eLpNorm_restrict_eq_of_support_subset phi.aestronglyMeasurable
      ((subset_tsupport _).trans htsupp)
  have hgrad_w : ‖W1p.gradient (w : W1p mu B_R p)‖ₑ = eLpNorm (fderiv ℝ (phi : E → ℝ)) p mu := by
    rw [W1p.gradient_ofTestFunctionₗ, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]; rfl
  exact hval_w ▸ (eLpNorm_value_le_esobolevConstant_mul_of_measure_ne_top (mu := mu) hp_top
    measure_ball_lt_top.ne w).trans (hgrad_w ▸ mul_le_mul_left hK_le _)

end SobolevConstant

/-! ### Morrey zero-boundary representative and supercritical finiteness -/

section Morrey

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- **Canonical zero-boundary Morrey representative on `W^{1,p}_0(Ω, μ)`** (`finrank ℝ E < p < ∞`).
-/
theorem W1p0.isContinuousRepresentative_morreyRepresentative {p₀ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))]
    (hpn : (finrank ℝ E : ℝ≥0) < p₀) (u : W1p0 mu Omega (p₀ : ℝ≥0∞)) :
    W1p0.IsContinuousRepresentative u
      (W1p.morreyRepresentative (W1p0.extendByZeroL le_top u : W1p mu ⊤ (p₀ : ℝ≥0∞)) hpn) := by
  rw [W1p0.isContinuousRepresentative_iff]
  refine ⟨(W1p.continuous_morreyRepresentative _ hpn).continuousOn, fun x hx ↦ ?_, ?_⟩
  · let evalMap : W1p0 mu Omega (p₀ : ℝ≥0∞) →L[ℝ] ℝ := (HolderSpace.evalCLM x).comp <|
      (W1p.morreyEmbedding (mu := mu) hpn).comp <|
        (w1p0Submodule mu ⊤ (p₀ : ℝ≥0∞)).toSubmodule.subtypeL.comp (W1p0.extendByZeroL le_top)
    have hclosed : IsClosed (Subtype.val '' {w : W1p0 mu Omega (p₀ : ℝ≥0∞) | evalMap w = 0}) :=
      (w1p0Submodule mu Omega (p₀ : ℝ≥0∞)).isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_eq evalMap.continuous continuous_const)
    obtain ⟨w, hw, hwu⟩ := w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ by
      let uphi : W1p0 mu Omega (p₀ : ℝ≥0∞) :=
        ⟨W1p.ofTestFunctionₗ mu Omega (p₀ : ℝ≥0∞) phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩
      have hphi_eq : W1p.morreyRepresentative
          (W1p0.extendByZeroL le_top uphi : W1p mu ⊤ (p₀ : ℝ≥0∞)) hpn = (phi : E → ℝ) := by
        refine (Continuous.ae_eq_iff_eq mu (W1p.continuous_morreyRepresentative _ hpn)
          phi.continuous).1 <| (W1p.value_ae_eq_morreyRepresentative
            (W1p0.extendByZeroL le_top uphi : W1p mu ⊤ (p₀ : ℝ≥0∞)) hpn).symm.trans ?_
        have hext_ae : (W1p.value (W1p0.extendByZeroL le_top uphi :
            W1p mu ⊤ (p₀ : ℝ≥0∞)) : E → ℝ) =ᵐ[mu]
            (Omega : Set E).indicator (W1p.value (uphi : W1p mu Omega (p₀ : ℝ≥0∞)) : E → ℝ) := by
          rw [W1p0.value_extendByZeroL]
          simpa only [Opens.coe_top, Measure.restrict_univ] using
            coeFn_extendByZeroLpₗᵢ ℝ Omega.isOpen.nullMeasurableSet
              (SetLike.coe_subset_coe.mpr (le_top : Omega ≤ ⊤))
              (W1p.value (uphi : W1p mu Omega (p₀ : ℝ≥0∞)))
        filter_upwards [hext_ae, (ae_restrict_iff' Omega.isOpen.measurableSet).1
          (W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := (p₀ : ℝ≥0∞)) phi)] with y hy1 hy2
        rw [hy1]; by_cases hyO : y ∈ (Omega : Set E)
        · rw [Set.indicator_of_mem hyO]; exact hy2 hyO
        · rw [Set.indicator_of_notMem hyO]
          exact (image_eq_zero_of_notMem_tsupport fun ht ↦ hyO (phi.tsupport_subset ht)).symm
      refine ⟨uphi, show evalMap uphi = 0 by
        simpa only [evalMap, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          HolderSpace.evalCLM_apply, W1p.morreyEmbedding_apply_apply, hphi_eq] using
            image_eq_zero_of_notMem_tsupport fun ht ↦ hx (phi.tsupport_subset ht), rfl⟩) u.2
    simpa only [evalMap, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      HolderSpace.evalCLM_apply, W1p.morreyEmbedding_apply_apply] using
        (Subtype.ext hwu ▸ hw : evalMap u = 0)
  · have hmor : W1p.morreyRepresentative
        (W1p0.extendByZeroL le_top u : W1p mu ⊤ (p₀ : ℝ≥0∞)) hpn =ᵐ[mu.restrict Omega]
        (W1p.value (W1p0.extendByZeroL le_top u : W1p mu ⊤ (p₀ : ℝ≥0∞)) : E → ℝ) :=
      ae_restrict_of_ae (W1p.value_ae_eq_morreyRepresentative
        (W1p0.extendByZeroL le_top u : W1p mu ⊤ (p₀ : ℝ≥0∞)) hpn).symm
    refine hmor.trans ?_
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ_restrict ℝ Omega.isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Omega ≤ ⊤)) _

private abbrev morreyRep {p₀ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))] (hp_nn : (finrank ℝ E : ℝ≥0) < p₀)
    (w : W1p0 mu Omega (p₀ : ℝ≥0∞)) : E → ℝ :=
  W1p.morreyRepresentative (W1p0.extendByZeroL le_top w : W1p mu ⊤ (p₀ : ℝ≥0∞)) hp_nn

private abbrev morreyConst (mu : Measure E) (p₀ : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (2 ^ (finrank ℝ E + 1) / (finrank ℝ E * mu.real (ball 0 1)) *
    (finrank ℝ E * mu.real (ball 0 1) * (p₀ - 1) / (p₀ - finrank ℝ E)) ^ (1 - 1 / (p₀ : ℝ)) *
    2 ^ (1 - finrank ℝ E / (p₀ : ℝ)))

private theorem morrey_edist_le {p₀ : ℝ≥0} [Fact (1 ≤ (p₀ : ℝ≥0∞))]
    (hp_nn : (finrank ℝ E : ℝ≥0) < p₀) (w : W1p0 mu Omega (p₀ : ℝ≥0∞)) (x y : E) :
    edist (morreyRep hp_nn w x) (morreyRep hp_nn w y) ≤
      (morreyConst mu p₀ : ℝ≥0∞) * ‖W1p.gradient (w : W1p mu Omega (p₀ : ℝ≥0∞))‖ₑ *
        edist x y ^ ((1 - (finrank ℝ E : ℝ≥0) / p₀ : ℝ≥0) : ℝ) := by
  have hgn : ‖W1p.gradient (W1p0.extendByZeroL le_top w : W1p mu ⊤ (p₀ : ℝ≥0∞))‖₊ =
      ‖W1p.gradient (w : W1p mu Omega (p₀ : ℝ≥0∞))‖₊ := by
    rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, W1p0.norm_gradient_extendByZeroL]
  simpa only [morreyRep, morreyConst, ENNReal.coe_mul, hgn, eNorm_eq_nnNorm] using
    W1p.holderWith_morreyRepresentative
      (W1p0.extendByZeroL le_top w : W1p mu ⊤ (p₀ : ℝ≥0∞)) hp_nn x y

private theorem esobolevConstant_top_ne_top_of_finrank_lt_nnreal [Nontrivial E] {p₀ : ℝ≥0}
    [Fact (1 ≤ (p₀ : ℝ≥0∞))] (hp_nn : (finrank ℝ E : ℝ≥0) < p₀)
    (hOmega : IsBounded (Omega : Set E)) : esobolevConstant mu Omega ∞ (p₀ : ℝ≥0∞) ≠ ∞ := by
  obtain ⟨R, hR⟩ := hOmega.subset_ball (0 : E); set R' : ℝ := max R 1
  have hO : (Omega : Set E) ⊆ ball (0 : E) R' := hR.trans (ball_subset_ball (le_max_left R 1))
  obtain ⟨v, hv⟩ := exists_ne (0 : E); set y₀ : E := (R' / ‖v‖) • v
  have hy₀_norm : ‖y₀‖ = R' := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (zero_le_one.trans (le_max_right R 1))
      (norm_nonneg v)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
  set α : ℝ≥0 := 1 - finrank ℝ E / p₀
  refine ne_top_of_le_ne_top (b := (morreyConst mu p₀ : ℝ≥0∞) * ENNReal.ofReal (2 * R') ^ (α : ℝ))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg α.coe_nonneg ENNReal.ofReal_ne_top))
    (esobolevConstant_le_iff.2 fun u _ ↦ ?_)
  have hrep := W1p0.isContinuousRepresentative_iff.1
    (W1p0.isContinuousRepresentative_morreyRepresentative (mu := mu) (Omega := Omega) hp_nn u)
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [hrep.2.2.symm, ae_restrict_mem Omega.isOpen.measurableSet] with x hgx hxO
  rw [hgx, ← edist_zero_right, ← hrep.2.1 y₀ fun h ↦ by linarith [mem_ball_zero_iff.1 (hO h)]]
  refine (morrey_edist_le hp_nn u x y₀).trans ?_; rw [mul_right_comm]; gcongr
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (by linarith [norm_sub_le x y₀, mem_ball_zero_iff.1 (hO hxO)])

/-- **Finiteness in the supercritical Morrey regime** (`finrank ℝ E < p < ∞`) for every `q ≤ ∞`. -/
theorem esobolevConstant_ne_top_of_finrank_lt [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpn : (finrank ℝ E : ℝ≥0∞) < p) (hp : p ≠ ∞) (hOmega : IsBounded (Omega : Set E))
    (q : ℝ≥0∞) : esobolevConstant mu Omega q p ≠ ∞ := by
  have htop : esobolevConstant mu Omega ∞ p ≠ ∞ := by
    obtain ⟨p₀, rfl⟩ : ∃ p₀ : ℝ≥0, (p₀ : ℝ≥0∞) = p := ⟨p.toNNReal, ENNReal.coe_toNNReal hp⟩
    exact esobolevConstant_top_ne_top_of_finrank_lt_nnreal (by exact_mod_cast hpn) hOmega
  rcases eq_or_ne q ∞ with rfl | _
  · exact htop
  · refine ne_top_of_le_ne_top
      (b := mu (Omega : Set E) ^ (1 / q.toReal) * esobolevConstant mu Omega ∞ p)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one
        ENNReal.toReal_nonneg) (hOmega.measure_lt_top (μ := mu)).ne) htop)
      (esobolevConstant_le_iff.2 fun u hu ↦
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top (Lp.aestronglyMeasurable _)).trans <| by
          rw [Measure.restrict_apply_univ, ENNReal.toReal_top, div_zero, sub_zero,
            mul_comm (mu _ ^ _), mul_right_comm]
          gcongr; exact eLpNorm_value_le_esobolevConstant_mul hu)

end Morrey

/-! ### Complex-pair Sobolev modulus `W1p0.absPair` -/

section AbsPair

private theorem sqrt_sq_add_sq_le_add_abs (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]⟩

private theorem sqrt_sq_add_sq_diff_le (a b c d : ℝ) :
    |Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (c ^ 2 + d ^ 2)| ≤ |a - c| + |b - d| := by
  have hle (x y u v : ℝ) :
      Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt (u ^ 2 + v ^ 2) + (|x - u| + |y - v|) := by
    have hsq : Real.sqrt (x ^ 2 + y ^ 2) ≤
        Real.sqrt (u ^ 2 + v ^ 2) + Real.sqrt ((x - u) ^ 2 + (y - v) ^ 2) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        have hcs : u * (x - u) + v * (y - v) ≤
            Real.sqrt (u ^ 2 + v ^ 2) * Real.sqrt ((x - u) ^ 2 + (y - v) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (u * (y - v) - v * (x - u))])
        nlinarith [Real.sq_sqrt (show 0 ≤ u ^ 2 + v ^ 2 by positivity),
          Real.sq_sqrt (show 0 ≤ (x - u) ^ 2 + (y - v) ^ 2 by positivity)]⟩
    linarith [sqrt_sq_add_sq_le_add_abs (x - u) (y - v)]
  exact abs_le.2 ⟨by have h := hle c d a b; rw [abs_sub_comm c a, abs_sub_comm d b] at h; linarith,
    by linarith [hle a b c d]⟩

private theorem eq_of_tendsto_toWeakSpace_of_tendsto {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y)
    {u : ℕ → X} {x₀ : X} {y : Y}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x₀)))
    (hs : Tendsto (fun k ↦ T (u k)) atTop (𝓝 y)) : y = T x₀ := by
  by_contra hne; obtain ⟨f, -, hfx⟩ := exists_dual_vector'' ℝ (y - T x₀)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hfx
  have h1 : Tendsto (fun k ↦ f (T (u k))) atTop (𝓝 (f (T x₀))) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip (f.comp T)).tendsto _).comp hw
  exact hne <| sub_eq_zero.1 <| norm_eq_zero.1 <| by
    rw [← hfx, map_sub, tendsto_nhds_unique ((f.continuous.tendsto y).comp hs) h1, sub_self]

private theorem memLp_sqrt_sq_add_sq {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {ν : Measure E} {p : ℝ≥0∞} {f g : E → F} (hf : MemLp f p ν) (hg : MemLp g p ν) :
    MemLp (fun x ↦ Real.sqrt (‖f x‖ ^ 2 + ‖g x‖ ^ 2)) p ν :=
  (hf.norm.add hg.norm).mono (Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hf.aestronglyMeasurable.norm.pow 2).add (hg.aestronglyMeasurable.norm.pow 2)))
    (Eventually.of_forall fun x ↦ by
      rw [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (by positivity)]
      simpa only [abs_of_nonneg (norm_nonneg _)] using sqrt_sq_add_sq_le_add_abs ‖f x‖ ‖g x‖)

private theorem lp_norm_le_add_of_ae_le {E F G : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {ν : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp F p ν)
    (g₁ g₂ : Lp G p ν) (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ ‖g₁ x‖ + ‖g₂ x‖) : ‖f‖ ≤ ‖g₁‖ + ‖g₂‖ := by
  have h1 : ‖f‖ ≤ ‖(Lp.memLp g₁).norm.toLp _ + (Lp.memLp g₂).norm.toLp _‖ :=
    Lp.norm_le_norm_of_ae_le <| by
      filter_upwards [h, Lp.coeFn_add ((Lp.memLp g₁).norm.toLp _) ((Lp.memLp g₂).norm.toLp _),
        (Lp.memLp g₁).norm.coeFn_toLp, (Lp.memLp g₂).norm.coeFn_toLp] with _ hx ha h1 h2
      rw [ha, Pi.add_apply, h1, h2, Real.norm_of_nonneg (by positivity)]; exact hx
  refine h1.trans ((norm_add_le _ _).trans_eq ?_)
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable g₁),
    eLpNorm_norm _ (Lp.aestronglyMeasurable g₂), ← Lp.norm_def, ← Lp.norm_def]

private theorem integrable_indicator_of_memLp {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] {mu : Measure E} {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Set E} (hS : MeasurableSet S) (hS_fin : mu.restrict Omega S ≠ ∞) {f : E → ℝ}
    (hf : MemLp f p (mu.restrict Omega)) : Integrable (S.indicator f) (mu.restrict Omega) :=
  ((memLp_indicator_const (ENNReal.conjExponent p) hS.nullMeasurableSet (1 : ℝ)
    (Or.inr hS_fin)).integrable_mul hf).congr
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

private theorem norm_gradient_smooth_absPair_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Omega : Opens E}
    (a b : 𝓓(Omega, ℝ)) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖∇ (fun y ↦ Real.sqrt ((a y) ^ 2 + (b y) ^ 2 + ε ^ 2) - ε) x‖ ≤
      Real.sqrt (‖∇ (a : E → ℝ) x‖ ^ 2 + ‖∇ (b : E → ℝ) x‖ ^ 2) := by
  let r (y : E) := (a y) ^ 2 + (b y) ^ 2 + ε ^ 2
  have hr_pos : 0 < r x := by dsimp [r]; positivity
  have hd_sq (f : 𝓓(Omega, ℝ)) :
      HasFDerivAt (fun y ↦ (f y) ^ 2) ((2 * f x) • fderiv ℝ (f : E → ℝ) x) x := by
    simpa [mul_comm, smul_smul] using
      (((f.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)).pow 2)
  have hd_f : HasFDerivAt (fun y ↦ Real.sqrt (r y) - ε)
      ((a x / Real.sqrt (r x)) • fderiv ℝ (a : E → ℝ) x +
        (b x / Real.sqrt (r x)) • fderiv ℝ (b : E → ℝ) x) x := by
    refine ((((hd_sq a).add (hd_sq b)).add_const _).sqrt hr_pos.ne' |>.sub_const ε).congr_fderiv ?_
    ext v; simp only [smul_apply, add_apply, smul_eq_mul, r, Pi.add_apply]
    field_simp [(Real.sqrt_pos.2 hr_pos).ne']
  rw [norm_gradient_eq_norm_fderiv _ x, hd_f.fderiv]
  calc ‖(a x / Real.sqrt (r x)) • fderiv ℝ (a : E → ℝ) x +
          (b x / Real.sqrt (r x)) • fderiv ℝ (b : E → ℝ) x‖
      ≤ (|a x| * ‖∇ (a : E → ℝ) x‖ + |b x| * ‖∇ (b : E → ℝ) x‖) / Real.sqrt (r x) :=
        (norm_add_le _ _).trans_eq <| by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
            abs_of_pos (Real.sqrt_pos.2 hr_pos), ← norm_gradient_eq_norm_fderiv a x,
            ← norm_gradient_eq_norm_fderiv b x, div_mul_eq_mul_div, div_mul_eq_mul_div, add_div]
    _ ≤ _ := by
        rw [div_le_iff₀ (Real.sqrt_pos.2 hr_pos), ← Real.sqrt_mul (by positivity)]
        refine Real.le_sqrt_of_sq_le ?_; dsimp [r]
        nlinarith [sq_nonneg (|a x| * ‖∇ (b : E → ℝ) x‖ - |b x| * ‖∇ (a : E → ℝ) x‖), sq_abs (a x),
          sq_abs (b x), sq_nonneg ε, sq_nonneg ‖∇ (a : E → ℝ) x‖, sq_nonneg ‖∇ (b : E → ℝ) x‖]

private theorem abs_smooth_absPair_sub_le (a b u v ε : ℝ) (hε : 0 < ε) :
    |Real.sqrt (a ^ 2 + b ^ 2 + ε ^ 2) - ε - Real.sqrt (u ^ 2 + v ^ 2)| ≤
      min ε (Real.sqrt (u ^ 2 + v ^ 2)) + 2 * (|a - u| + |b - v|) := by
  set s := Real.sqrt (a ^ 2 + b ^ 2)
  set t := Real.sqrt (u ^ 2 + v ^ 2)
  set f := Real.sqrt (a ^ 2 + b ^ 2 + ε ^ 2) - ε
  have hnn : 0 ≤ f := sub_nonneg.2 (Real.le_sqrt_of_sq_le (by nlinarith))
  have hle1 : f ≤ s := by
    have hsq : Real.sqrt (a ^ 2 + b ^ 2 + ε ^ 2) ≤ s + ε := Real.sqrt_le_iff.2 ⟨by positivity, by
      nlinarith [Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity),
        Real.sqrt_nonneg (a ^ 2 + b ^ 2)]⟩
    dsimp [f]; linarith
  have hge1 : s - ε ≤ f := by
    have := Real.sqrt_le_sqrt (show a ^ 2 + b ^ 2 ≤ a ^ 2 + b ^ 2 + ε ^ 2 by nlinarith)
    dsimp [f]; linarith
  have hff_le : |f - s| ≤ min ε s := by
    rw [abs_of_nonpos (sub_nonpos.2 hle1), neg_sub]; exact le_min (by linarith) (by linarith)
  have hmin : min ε s ≤ min ε t + |s - t| := by
    rcases le_total ε t with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [min_eq_right h]; linarith [min_le_right ε s, le_abs_self (s - t)]
  have hdiff : |s - t| ≤ |a - u| + |b - v| := sqrt_sq_add_sq_diff_le a b u v
  linarith [abs_sub_le f s t]

private theorem tendsto_toLp_min_inv_zero {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) {f₀ : E → ℝ} (hf₀_nn : ∀ x, 0 ≤ f₀ x)
    (hf₀_mem : MemLp f₀ p ν) :
    let mk (k : ℕ) (x : E) := min (((k : ℝ) + 1)⁻¹) (f₀ x)
    have hmk (k : ℕ) : MemLp (mk k) p ν :=
      hf₀_mem.mono ((continuous_const.min continuous_id).comp_aestronglyMeasurable
        hf₀_mem.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (le_min (inv_nonneg.2 (Nat.cast_add_one_pos k).le) (hf₀_nn x)),
            Real.norm_of_nonneg (hf₀_nn x)]; exact min_le_right _ _)
    Tendsto (fun k ↦ ‖(hmk k).toLp (mk k)‖) atTop (𝓝 0) := by
  intro mk hmk
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmk_nn (k : ℕ) (x : E) : 0 ≤ mk k x :=
    le_min (inv_nonneg.2 (Nat.cast_add_one_pos k).le) (hf₀_nn x)
  have hpow : Tendsto (fun k ↦ ‖(hmk k).toLp (mk k)‖ ^ p.toReal) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (F := fun k x ↦ (mk k x) ^ p.toReal)
      (f := fun _ ↦ (0 : ℝ)) (bound := fun x ↦ (f₀ x) ^ p.toReal)
      (fun k ↦ (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
        (hmk k).aestronglyMeasurable)
      ((hf₀_mem.integrable_norm_rpow hp0 hp).congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_of_nonneg (hf₀_nn x)]))
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hmk_nn k x) _)]
        exact Real.rpow_le_rpow (hmk_nn k x) (min_le_right _ _) hp_pos.le)
      (Eventually.of_forall fun x ↦ by
        have hε_t : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have hmt := (hε_t.min (tendsto_const_nhds (x := f₀ x))).rpow_const (p := p.toReal)
          (Or.inr hp_pos.le)
        simpa only [mk, min_eq_left (hf₀_nn x), Real.zero_rpow hp_pos.ne'] using hmt)
    rw [integral_zero] at hdom
    refine hdom.congr fun k ↦ (integral_congr_ae ((hmk k).coeFn_toLp.symm.mono fun x hx ↦ by
      rw [← hx, Real.norm_of_nonneg (hmk_nn k x)])).trans
      (Lp.integral_norm_rpow_eq_norm_rpow hp0 hp _)
  simpa only [Real.zero_rpow (inv_ne_zero hp_pos.ne')] using
    (hpow.rpow_const (p := p.toReal⁻¹) (Or.inr (inv_nonneg.2 hp_pos.le))).congr fun k ↦ by
      rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem exists_testFunction_seq_tendsto (u : W1p0 mu Omega p) :
    ∃ phi : ℕ → 𝓓(Omega, ℝ),
      Tendsto (fun k ↦ W1p.ofTestFunctionₗ mu Omega p (phi k)) atTop (𝓝 (u : W1p mu Omega p)) := by
  have hu_cl : (u : W1p mu Omega p) ∈ closure (range (W1p.ofTestFunctionₗ mu Omega p)) :=
    coe_w1p0Submodule (mu := mu) (Omega := Omega) (p := p) ▸
      (ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2
  have hstep (k : ℕ) : ∃ phi : 𝓓(Omega, ℝ),
      dist (W1p.ofTestFunctionₗ mu Omega p phi) (u : W1p mu Omega p) < ((k : ℝ) + 1)⁻¹ :=
    (Metric.mem_closure_range_iff.1 hu_cl _ (inv_pos.2 (Nat.cast_add_one_pos k))).imp
      fun _ h ↦ dist_comm (u : W1p mu Omega p) _ ▸ h
  choose phi hphi using hstep
  refine ⟨phi, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  exact ⟨N, fun k hk ↦ (hphi k).trans ((inv_lt_comm₀ hε (Nat.cast_add_one_pos k)).1
    (hN.trans_le (by exact_mod_cast hk.trans (Nat.le_succ k))))⟩

private theorem ae_le_of_integral_indicator_le {a b : E → ℝ}
    (ha_m : Measurable a) (hb_m : Measurable b)
    (ha : MemLp a p (mu.restrict Omega)) (hb : MemLp b p (mu.restrict Omega))
    (hint : ∀ S : Set E, MeasurableSet S → mu.restrict Omega S ≠ ∞ →
      ∫ x in Omega, S.indicator a x ∂mu ≤ ∫ x in Omega, S.indicator b x ∂mu) :
    ∀ᵐ x ∂mu.restrict Omega, a x ≤ b x := by
  have hball (m : ℕ) : ∀ᵐ x ∂mu.restrict Omega, x ∉ {y : E | b y < a y} ∩ ball (0 : E) m := by
    let S : Set E := {y : E | b y < a y} ∩ ball (0 : E) m
    have hS : MeasurableSet S := (measurableSet_lt hb_m ha_m).inter measurableSet_ball
    have hS_fin : mu.restrict Omega S ≠ ∞ := ((Measure.restrict_apply_le _ _).trans_lt
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top)).ne
    have hdiff_le : ∫ x in Omega, S.indicator (fun x ↦ a x - b x) x ∂mu ≤ 0 := by
      rw [show S.indicator (fun x ↦ a x - b x) = fun x ↦ S.indicator a x - S.indicator b x from
        funext fun x ↦ by by_cases hx : x ∈ S <;> simp [hx],
        integral_sub (integrable_indicator_of_memLp hS hS_fin ha)
          (integrable_indicator_of_memLp hS hS_fin hb)]
      linarith [hint S hS hS_fin]
    have hnn : 0 ≤ᵐ[mu.restrict Omega] S.indicator (fun x ↦ a x - b x) :=
      Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx]; exact sub_nonneg.2 hx.1.le
        · simp [hx]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn
      (integrable_indicator_of_memLp hS hS_fin (ha.sub hb))).1
        (le_antisymm hdiff_le (integral_nonneg_of_ae hnn))] with x hx hmem
    have hlt : b x < a x := hmem.1; rw [Pi.zero_apply, Set.indicator_of_mem hmem] at hx; linarith
  filter_upwards [ae_all_iff.2 hball] with x hx
  by_contra hgt; push Not at hgt; obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  exact hx m ⟨hgt, by simpa [mem_ball_zero_iff] using hm⟩

private theorem norm_gradient_le_of_weak_grad_bound {w : ℕ → W1p0 mu Omega p}
    {w₀ uRe uIm : W1p0 mu Omega p} {gRe gIm : ℕ → Lp E p (mu.restrict Omega)}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p0 mu Omega p) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0 mu Omega p) w₀)))
    (hgRe : Tendsto gRe atTop (𝓝 (W1p.gradient (uRe : W1p mu Omega p))))
    (hgIm : Tendsto gIm atTop (𝓝 (W1p.gradient (uIm : W1p mu Omega p))))
    (hbound : ∀ k, ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.gradient (w k : W1p mu Omega p) x‖ ≤ Real.sqrt (‖gRe k x‖ ^ 2 + ‖gIm k x‖ ^ 2)) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.gradient (w₀ : W1p mu Omega p) x‖ ≤
        Real.sqrt (‖W1p.gradient (uRe : W1p mu Omega p) x‖ ^ 2 +
          ‖W1p.gradient (uIm : W1p mu Omega p) x‖ ^ 2) := by
  classical
  let G (x : E) := Real.sqrt (‖W1p.gradient (uRe : W1p mu Omega p) x‖ ^ 2 +
    ‖W1p.gradient (uIm : W1p mu Omega p) x‖ ^ 2)
  have hw₀g_m : Measurable (fun x ↦ ‖W1p.gradient (w₀ : W1p mu Omega p) x‖) :=
    (Lp.stronglyMeasurable _).measurable.norm
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  have hG_mem : MemLp G p (mu.restrict Omega) := memLp_sqrt_sq_add_sq (Lp.memLp _) (Lp.memLp _)
  refine ae_le_of_integral_indicator_le hw₀g_m
    ((((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).add
      ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2)).sqrt)
    (Lp.memLp _).norm hG_mem fun S hS hS_fin ↦ ?_
  have h1m : MemLp (S.indicator fun _ ↦ (1 : ℝ)) (ENNReal.conjExponent p) (mu.restrict Omega) :=
    memLp_indicator_const _ hS.nullMeasurableSet (1 : ℝ) (Or.inr hS_fin)
  let H : E → E := S.indicator fun x ↦
    if W1p.gradient (w₀ : W1p mu Omega p) x = 0 then 0
    else ‖W1p.gradient (w₀ : W1p mu Omega p) x‖⁻¹ • W1p.gradient (w₀ : W1p mu Omega p) x
  have hH_meas : AEStronglyMeasurable H (mu.restrict Omega) :=
    ((Measurable.ite ((Lp.stronglyMeasurable _).measurable (measurableSet_singleton 0))
      measurable_const (hw₀g_m.inv.smul (Lp.stronglyMeasurable _).measurable)).indicator
      hS).aestronglyMeasurable
  have hH_norm (x : E) : ‖H x‖ ≤ S.indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hx : x ∈ S
    · simp only [H, Set.indicator_of_mem hx]; split_ifs with h0
      · simp
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    · simp [H, hx]
  have hH_mem : MemLp H (ENNReal.conjExponent p) (mu.restrict Omega) :=
    h1m.mono hH_meas (Eventually.of_forall fun x ↦ (hH_norm x).trans (le_abs_self _))
  let Λ := W1p0.divergencePairing (mu := mu) (Omega := Omega) p (ENNReal.conjExponent p)
    (0, hH_mem.toLp H)
  have hΛ_apply (v : W1p0 mu Omega p) :
      Λ v = ∫ x in Omega, ⟪H x, W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu := by
    rw [W1p0.divergencePairing_apply, integral_eq_zero_of_ae
      ((Lp.coeFn_zero ℝ (ENNReal.conjExponent p) (mu.restrict Omega)).mono
        fun _ hx ↦ by rw [hx, Pi.zero_apply, zero_mul]), zero_add]
    exact integral_congr_ae (hH_mem.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  let Gk (k : ℕ) (x : E) := Real.sqrt (‖gRe k x‖ ^ 2 + ‖gIm k x‖ ^ 2)
  have hGk_mem (k : ℕ) := memLp_sqrt_sq_add_sq (Lp.memLp (gRe k)) (Lp.memLp (gIm k))
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (mu.restrict Omega)
    (ENNReal.conjExponent p) p (h1m.toLp _)
  have hP_eq {f : E → ℝ} (hf : MemLp f p (mu.restrict Omega)) :
      P (hf.toLp f) = ∫ x in Omega, S.indicator f x ∂mu := by
    rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
    refine integral_congr_ae (h1m.coeFn_toLp.mp (hf.coeFn_toLp.mono fun x hfx h1x ↦ ?_))
    dsimp only; rw [h1x, hfx]; by_cases hx : x ∈ S <;> simp [hx]
  have hGk_tend : Tendsto (fun k ↦ (hGk_mem k).toLp (Gk k)) atTop (𝓝 (hG_mem.toLp G)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      lp_norm_le_add_of_ae_le _ (gRe k - W1p.gradient (uRe : W1p mu Omega p))
        (gIm k - W1p.gradient (uIm : W1p mu Omega p)) ?_) (by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hgRe).add
            (tendsto_iff_norm_sub_tendsto_zero.1 hgIm)))
    filter_upwards [Lp.coeFn_sub ((hGk_mem k).toLp (Gk k)) (hG_mem.toLp G), (hGk_mem k).coeFn_toLp,
      hG_mem.coeFn_toLp, Lp.coeFn_sub (gRe k) _, Lp.coeFn_sub (gIm k) _] with x hs h1 h2 h3 h4
    rw [hs, Pi.sub_apply, h1, h2, h3, h4, Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
    exact (sqrt_sq_add_sq_diff_le _ _ _ _).trans
      (add_le_add (abs_norm_sub_norm_le _ _) (abs_norm_sub_norm_le _ _))
  have hΛ_le (k : ℕ) : Λ (w k) ≤ ∫ x in Omega, S.indicator (Gk k) x ∂mu := by
    rw [hΛ_apply]
    refine integral_mono_ae ((hH_mem.norm.integrable_mul (Lp.memLp _).norm).mono'
      (hH_meas.inner (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _))
      (integrable_indicator_of_memLp hS hS_fin (hGk_mem k)) ((hbound k).mono fun x hbx ↦ by
        by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx, Gk]
          exact (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_right
            ((hH_norm x).trans_eq (Set.indicator_of_mem hx _)) (norm_nonneg _)).trans
              (by rw [one_mul]; exact hbx)
        · simp [H, hx])
  have hΛ_w₀ : Λ w₀ =
      ∫ x in Omega, S.indicator (fun x ↦ ‖W1p.gradient (w₀ : W1p mu Omega p) x‖) x ∂mu := by
    rw [hΛ_apply]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ S
    · simp only [H, Set.indicator_of_mem hx]; split_ifs with h0
      · simp [h0]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]
    · simp [H, hx]
  exact hΛ_w₀ ▸ hP_eq hG_mem ▸ le_of_tendsto_of_tendsto
    (((WeakBilin.eval_continuous (topDualPairing ℝ (W1p0 mu Omega p)).flip Λ).tendsto _).comp hweak)
    (((P.continuous.tendsto _).comp hGk_tend).congr fun k ↦ hP_eq (hGk_mem k))
    (Eventually.of_forall hΛ_le)

private theorem exists_absPair (hp1 : 1 < p) (hp : p ≠ ∞) (uRe uIm : W1p0 mu Omega p) :
    ∃ w : W1p0 mu Omega p,
      ((W1p.value (w : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict Omega]
        fun x ↦ Real.sqrt ((W1p.value (uRe : W1p mu Omega p) x) ^ 2 +
          (W1p.value (uIm : W1p mu Omega p) x) ^ 2)) ∧
      (∀ᵐ x ∂mu.restrict Omega,
        ‖W1p.gradient (w : W1p mu Omega p) x‖ ≤
          Real.sqrt (‖W1p.gradient (uRe : W1p mu Omega p) x‖ ^ 2 +
            ‖W1p.gradient (uIm : W1p mu Omega p) x‖ ^ 2)) := by
  obtain ⟨phi, hphi_tend⟩ := exists_testFunction_seq_tendsto uRe
  obtain ⟨psi, hpsi_tend⟩ := exists_testFunction_seq_tendsto uIm
  let uphi (k : ℕ) := W1p.ofTestFunctionₗ mu Omega p (phi k)
  let upsi (k : ℕ) := W1p.ofTestFunctionₗ mu Omega p (psi k)
  let ε (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hε_pos (k : ℕ) : 0 < ε k := inv_pos.2 (Nat.cast_add_one_pos k)
  let r (k : ℕ) (x : E) := (phi k x) ^ 2 + (psi k x) ^ 2 + (ε k) ^ 2
  let ffun (k : ℕ) (x : E) := Real.sqrt (r k x) - ε k
  have hffun_supp (k : ℕ) : tsupport (ffun k) ⊆ tsupport (phi k) ∪ tsupport (psi k) :=
    closure_minimal (fun _ hx ↦ by
      by_contra hnot
      exact hx (by simp [ffun, r, image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (Or.inl h)),
        image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (Or.inr h)), Real.sqrt_sq (hε_pos k).le]))
      ((isClosed_tsupport _).union (isClosed_tsupport _))
  let fk (k : ℕ) : 𝓓(Omega, ℝ) :=
    ⟨ffun k, (((((phi k).contDiff.pow 2).add ((psi k).contDiff.pow 2)).add contDiff_const).sqrt
        fun x ↦ (show 0 < r k x by dsimp [r]; positivity).ne').sub contDiff_const,
      HasCompactSupport.of_support_subset_isCompact
        ((phi k).hasCompactSupport.union (psi k).hasCompactSupport)
        (subset_closure.trans (hffun_supp k)),
      (hffun_supp k).trans (union_subset (phi k).tsupport_subset (psi k).tsupport_subset)⟩
  let w (k : ℕ) : W1p0 mu Omega p :=
    ⟨W1p.ofTestFunctionₗ mu Omega p (fk k), W1p.ofTestFunctionₗ_mem_w1p0Submodule (fk k)⟩
  have hw_bd : IsBounded (range w) := by
    obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hphi_tend.cauchySeq.isBounded_range
    obtain ⟨R₂, hR₂⟩ := isBounded_iff_forall_norm_le.1 hpsi_tend.cauchySeq.isBounded_range
    refine isBounded_iff_forall_norm_le.2 ⟨2 * (R₁ + R₂), ?_⟩; rintro _ ⟨k, rfl⟩
    have hv_le : ‖W1p.value (w k : W1p mu Omega p)‖ ≤
        ‖W1p.value (uphi k)‖ + ‖W1p.value (upsi k)‖ :=
      lp_norm_le_add_of_ae_le _ _ _ <| by
        filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) (fk k),
          W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) (phi k),
          W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) (psi k)] with x hfk hph hps
        change ‖W1p.value (W1p.ofTestFunctionₗ mu Omega p (fk k)) x‖ ≤ _
        rw [hfk, hph, hps]; change ‖ffun k x‖ ≤ ‖(phi k : E → ℝ) x‖ + ‖(psi k : E → ℝ) x‖
        have hnn : 0 ≤ ffun k x := sub_nonneg.2 (Real.sqrt_sq (hε_pos k).le ▸ Real.sqrt_le_sqrt
          (by dsimp [r]; linarith [sq_nonneg (phi k x), sq_nonneg (psi k x)]))
        rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs, Real.norm_eq_abs]
        have hle : Real.sqrt (r k x) ≤ |phi k x| + |psi k x| + ε k :=
          Real.sqrt_le_iff.2 ⟨by positivity, by
            dsimp [r]; nlinarith [sq_abs (phi k x), sq_abs (psi k x), abs_nonneg (phi k x),
              abs_nonneg (psi k x), hε_pos k]⟩
        dsimp [ffun]; linarith
    have hg_le : ‖W1p.gradient (w k : W1p mu Omega p)‖ ≤
        ‖W1p.gradient (uphi k)‖ + ‖W1p.gradient (upsi k)‖ :=
      lp_norm_le_add_of_ae_le _ _ _ <| by
        change ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega p (fk k)) x‖ ≤ _
        simp only [uphi, upsi, W1p.gradient_ofTestFunctionₗ]
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) p (fk k),
          gradientTestFunctionLp_apply_ae (mu := mu) p (phi k),
          gradientTestFunctionLp_apply_ae (mu := mu) p (psi k)] with x hfk hph hps
        rw [hfk, hph, hps]
        exact (norm_gradient_smooth_absPair_le (phi k) (psi k) (hε_pos k) x).trans (by
          simpa only [abs_of_nonneg (norm_nonneg _)] using
            sqrt_sq_add_sq_le_add_abs ‖∇ (phi k : E → ℝ) x‖ ‖∇ (psi k : E → ℝ) x‖)
    rw [← Submodule.norm_coe]
    linarith [W1p.norm_le_norm_value_add_norm_gradient (w k : W1p mu Omega p),
      W1p.norm_value_le (uphi k), W1p.norm_value_le (upsi k), W1p.norm_gradient_le (uphi k),
      W1p.norm_gradient_le (upsi k), hR₁ _ (mem_range_self k), hR₂ _ (mem_range_self k)]
  obtain ⟨w₀, η, hη, hweak⟩ := W1p0.exists_subseq_tendsto_toWeakSpace hp1 hp hw_bd
  let f₀ (x : E) := Real.sqrt ((W1p.value (uRe : W1p mu Omega p) x) ^ 2 +
    (W1p.value (uIm : W1p mu Omega p) x) ^ 2)
  have hf₀_mem : MemLp f₀ p (mu.restrict Omega) := by
    simpa only [f₀, Real.norm_eq_abs, sq_abs] using memLp_sqrt_sq_add_sq
      (Lp.memLp (W1p.value (uRe : W1p mu Omega p))) (Lp.memLp (W1p.value (uIm : W1p mu Omega p)))
  let mk (k : ℕ) (x : E) := min (ε k) (f₀ x)
  have hmk_mem (k : ℕ) : MemLp (mk k) p (mu.restrict Omega) :=
    hf₀_mem.mono ((continuous_const.min continuous_id).comp_aestronglyMeasurable
      hf₀_mem.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (hε_pos k).le (Real.sqrt_nonneg _)),
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact min_le_right _ _)
  have hmk_tend : Tendsto (fun k ↦ ‖(hmk_mem k).toLp (mk k)‖) atTop (𝓝 0) :=
    tendsto_toLp_min_inv_zero hp1 hp (fun _ ↦ Real.sqrt_nonneg _) hf₀_mem
  have hval_tend : Tendsto (fun k ↦ W1p0.valueL (w k)) atTop (𝓝 (hf₀_mem.toLp f₀)) := by
    let d₁ (k : ℕ) := W1p.value (uphi k) - W1p.value (uRe : W1p mu Omega p)
    let d₂ (k : ℕ) := W1p.value (upsi k) - W1p.value (uIm : W1p mu Omega p)
    have hbd (k : ℕ) : ‖W1p0.valueL (w k) - hf₀_mem.toLp f₀‖ ≤
        ‖(hmk_mem k).toLp (mk k)‖ + 2 * (‖d₁ k‖ + ‖d₂ k‖) := by
      let g₂ := (2 : ℝ) • ((Lp.memLp (d₁ k)).norm.toLp _ + (Lp.memLp (d₂ k)).norm.toLp _)
      have h1 : ‖W1p0.valueL (w k) - hf₀_mem.toLp f₀‖ ≤ ‖(hmk_mem k).toLp (mk k)‖ + ‖g₂‖ :=
        lp_norm_le_add_of_ae_le _ _ _ <| by
          filter_upwards [Lp.coeFn_sub (W1p0.valueL (w k)) (hf₀_mem.toLp f₀),
            W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) (fk k),
            W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) (phi k),
            W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) (psi k),
            hf₀_mem.coeFn_toLp, (hmk_mem k).coeFn_toLp,
            Lp.coeFn_smul (2 : ℝ) ((Lp.memLp (d₁ k)).norm.toLp _ + (Lp.memLp (d₂ k)).norm.toLp _),
            Lp.coeFn_add ((Lp.memLp (d₁ k)).norm.toLp _) ((Lp.memLp (d₂ k)).norm.toLp _),
            (Lp.memLp (d₁ k)).norm.coeFn_toLp, (Lp.memLp (d₂ k)).norm.coeFn_toLp,
            Lp.coeFn_sub (W1p.value (uphi k)) _, Lp.coeFn_sub (W1p.value (upsi k)) _] with
            x hsub hfk hph hps hf0 hmk hsm hadd hn1 hn2 hd1 hd2
          change ‖(W1p0.valueL (w k) - hf₀_mem.toLp f₀) x‖ ≤ _
          rw [hsub, Pi.sub_apply, W1p0.valueL_apply, hf0, hmk, hsm, Pi.smul_apply, hadd,
            Pi.add_apply, hn1, hn2, hd1, hd2, Pi.sub_apply, Pi.sub_apply, smul_eq_mul]
          simp only [Real.norm_eq_abs]
          rw [abs_of_nonneg (le_min (hε_pos k).le (Real.sqrt_nonneg _)),
            abs_of_nonneg (by positivity : 0 ≤ 2 * (|W1p.value (uphi k) x - _| +
              |W1p.value (upsi k) x - _|))]
          change |W1p.value (W1p.ofTestFunctionₗ mu Omega p (fk k)) x - f₀ x| ≤
            mk k x + 2 * (|W1p.value (W1p.ofTestFunctionₗ mu Omega p (phi k)) x - _| +
              |W1p.value (W1p.ofTestFunctionₗ mu Omega p (psi k)) x - _|)
          rw [hfk, hph, hps]
          exact abs_smooth_absPair_sub_le (phi k x) (psi k x)
            (W1p.value (uRe : W1p mu Omega p) x) (W1p.value (uIm : W1p mu Omega p) x)
            (ε k) (hε_pos k)
      refine h1.trans (by gcongr; calc
        ‖g₂‖ = 2 * ‖(Lp.memLp (d₁ k)).norm.toLp _ + (Lp.memLp (d₂ k)).norm.toLp _‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 2 * (‖d₁ k‖ + ‖d₂ k‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) (by positivity)
          rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _),
            eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def, ← Lp.norm_def])
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_)
    have hd1 : Tendsto (fun k ↦ ‖d₁ k‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 <| by
      simpa only [Function.comp_def, W1p.valueL_apply] using
        (W1p.valueL.continuous.tendsto _).comp hphi_tend
    have hd2 : Tendsto (fun k ↦ ‖d₂ k‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 <| by
      simpa only [Function.comp_def, W1p.valueL_apply] using
        (W1p.valueL.continuous.tendsto _).comp hpsi_tend
    simpa using hmk_tend.add ((hd1.add hd2).const_mul 2)
  have hw₀_eq := eq_of_tendsto_toWeakSpace_of_tendsto W1p0.valueL hweak
    (hval_tend.comp hη.tendsto_atTop)
  have hw₀_val : (W1p.value (w₀ : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict Omega] f₀ :=
    (W1p0.valueL_apply w₀ ▸ hw₀_eq.symm) ▸ hf₀_mem.coeFn_toLp
  refine ⟨w₀, hw₀_val,
    norm_gradient_le_of_weak_grad_bound hweak
      (by simpa only [Function.comp_def, W1p.gradientL_apply] using
        ((W1p.gradientL.continuous.tendsto _).comp hphi_tend).comp hη.tendsto_atTop)
      (by simpa only [Function.comp_def, W1p.gradientL_apply] using
        ((W1p.gradientL.continuous.tendsto _).comp hpsi_tend).comp hη.tendsto_atTop) fun k ↦ ?_⟩
  change ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient (W1p.ofTestFunctionₗ mu Omega p (fk (η k))) x‖ ≤ _
  simp only [W1p.gradient_ofTestFunctionₗ]
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) p (fk (η k)),
    gradientTestFunctionLp_apply_ae (mu := mu) p (phi (η k)),
    gradientTestFunctionLp_apply_ae (mu := mu) p (psi (η k))] with x h1 h2 h3
  rw [h1, h2, h3]; exact norm_gradient_smooth_absPair_le (phi (η k)) (psi (η k)) (hε_pos (η k)) x

/-- **Complex-pair Sobolev modulus**: for `1 < p < ∞` and `uRe, uIm ∈ W^{1,p}_0(Ω, μ)`,
`W1p0.absPair hp1 hp uRe uIm` represents `√(uRe² + uIm²)` in `W^{1,p}_0(Ω, μ)`. -/
def W1p0.absPair (hp1 : 1 < p) (hp : p ≠ ∞) (uRe uIm : W1p0 mu Omega p) : W1p0 mu Omega p :=
  (exists_absPair hp1 hp uRe uIm).choose

/-- Almost everywhere on `(Ω, μ)`, `W1p0.absPair` represents `√(uRe² + uIm²)`. -/
theorem W1p0.value_absPair_ae (hp1 : 1 < p) (hp : p ≠ ∞) (uRe uIm : W1p0 mu Omega p) :
    (W1p.value (W1p0.absPair hp1 hp uRe uIm : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ Real.sqrt ((W1p.value (uRe : W1p mu Omega p) x) ^ 2 +
        (W1p.value (uIm : W1p mu Omega p) x) ^ 2) :=
  (exists_absPair hp1 hp uRe uIm).choose_spec.1

/-- `W1p0.absPair hp1 hp uRe uIm` is nonnegative almost everywhere on `(Ω, μ)`. -/
theorem W1p0.value_absPair_nonneg_ae (hp1 : 1 < p) (hp : p ≠ ∞) (uRe uIm : W1p0 mu Omega p) :
    0 ≤ᵐ[mu.restrict Omega] (W1p.value (W1p0.absPair hp1 hp uRe uIm : W1p mu Omega p) : E → ℝ) :=
  (W1p0.value_absPair_ae hp1 hp uRe uIm).mono fun _ hx ↦ by
    rw [Pi.zero_apply, hx]; exact Real.sqrt_nonneg _

/-- Pointwise weak gradient inequality for the complex-pair modulus:
`‖∇√(uRe² + uIm²)‖ ≤ √(‖∇uRe‖² + ‖∇uIm‖²)` almost everywhere on `(Ω, μ)`. -/
theorem W1p0.norm_gradient_absPair_le_ae (hp1 : 1 < p) (hp : p ≠ ∞) (uRe uIm : W1p0 mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖W1p.gradient (W1p0.absPair hp1 hp uRe uIm : W1p mu Omega p) x‖ ≤
        Real.sqrt (‖W1p.gradient (uRe : W1p mu Omega p) x‖ ^ 2 +
          ‖W1p.gradient (uIm : W1p mu Omega p) x‖ ^ 2) :=
  (exists_absPair hp1 hp uRe uIm).choose_spec.2

/-- Integrated `p`-energy bound for `W1p0.absPair`:
`∫_Ω ‖∇√(uRe² + uIm²)‖^p dμ ≤ ∫_Ω (‖∇uRe‖² + ‖∇uIm‖²)^{p/2} dμ`. -/
theorem W1p0.integral_norm_gradient_absPair_rpow_le (hp1 : 1 < p) (hp : p ≠ ∞)
    (uRe uIm : W1p0 mu Omega p) :
    ∫ x in Omega, ‖W1p.gradient (W1p0.absPair hp1 hp uRe uIm : W1p mu Omega p) x‖ ^ p.toReal ∂mu ≤
      ∫ x in Omega, (‖W1p.gradient (uRe : W1p mu Omega p) x‖ ^ 2 +
        ‖W1p.gradient (uIm : W1p mu Omega p) x‖ ^ 2) ^ (p.toReal / 2) ∂mu := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  refine integral_mono_ae ((Lp.memLp _).integrable_norm_rpow hp0 hp)
    (((memLp_sqrt_sq_add_sq (Lp.memLp (W1p.gradient (uRe : W1p mu Omega p)))
      (Lp.memLp (W1p.gradient (uIm : W1p mu Omega p)))).integrable_norm_rpow hp0 hp).congr
        (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by positivity), one_div_mul_eq_div])) ?_
  filter_upwards [W1p0.norm_gradient_absPair_le_ae hp1 hp uRe uIm] with _ hx
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hx (ENNReal.toReal_pos hp0 hp).le
  rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div] at hpow

/-- Symmetry of `W1p0.absPair` in its two arguments. -/
theorem W1p0.absPair_comm (hp1 : 1 < p) (hp : p ≠ ∞) (uRe uIm : W1p0 mu Omega p) :
    W1p0.absPair hp1 hp uRe uIm = W1p0.absPair hp1 hp uIm uRe :=
  Subtype.ext <| W1p.ext_value <| Lp.ext <| (W1p0.value_absPair_ae hp1 hp uRe uIm).mp <|
    (W1p0.value_absPair_ae hp1 hp uIm uRe).mono fun _ h2 h1 ↦ by
      rw [h1, h2]; dsimp only; rw [add_comm]

/-- `W1p0.absPair` with vanishing imaginary part recovers the Sobolev modulus `|uRe|`. -/
@[simp]
theorem W1p0.absPair_zero_right (hp1 : 1 < p) (hp : p ≠ ∞) (uRe : W1p0 mu Omega p) :
    (W1p0.absPair hp1 hp uRe 0 : W1p mu Omega p) = W1p.abs hp (uRe : W1p mu Omega p) := by
  refine W1p.ext_value (Lp.ext ?_)
  have h0 : W1p.value ((0 : W1p0 mu Omega p) : W1p mu Omega p) = 0 := by
    rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  filter_upwards [W1p0.value_absPair_ae hp1 hp uRe 0, W1p.value_abs_ae hp (uRe : W1p mu Omega p),
    h0 ▸ Lp.coeFn_zero ℝ p (mu.restrict Omega)] with _ h1 h2 h3
  rw [h1, h2, h3, Pi.zero_apply]; simp [Real.sqrt_sq_eq_abs]

/-- `W1p0.absPair` with vanishing real part recovers the Sobolev modulus `|uIm|`. -/
@[simp]
theorem W1p0.absPair_zero_left (hp1 : 1 < p) (hp : p ≠ ∞) (uIm : W1p0 mu Omega p) :
    (W1p0.absPair hp1 hp 0 uIm : W1p mu Omega p) = W1p.abs hp (uIm : W1p mu Omega p) := by
  rw [W1p0.absPair_comm, W1p0.absPair_zero_right]

end AbsPair

end TauCeti

end
