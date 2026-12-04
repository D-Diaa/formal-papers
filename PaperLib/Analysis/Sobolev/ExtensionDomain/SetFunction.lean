module

public import PaperLib.Analysis.Sobolev.ExtensionDomain.Basic
public import PaperLib.Analysis.Sobolev.ExtensionDomain.ZeroOutside
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Extension Set Function and Infimal Dirichlet Energy

This module introduces the harmonic-difference exponent `Sobolev.sobolevSetFnExp p q` (`1 / k =
1 / q - 1 / p`), the infimal `q`-Dirichlet extension energy `Sobolev.gammaEnergy`, and the Sobolev
extension set function `Sobolev.extensionSetFn` attached to an open domain `Ω ⊆ E` and exponents
`1 ≤ q < p < ∞`, proving uniform upper bounds on `(p, q)`-extension domains and strict positivity
on open sets intersecting `Ω`.

## Main declarations

* `Sobolev.sobolevSetFnExp`, `Sobolev.sobolevSetFnExp_def`, `Sobolev.sobolevSetFnExp_nonneg`,
  `Sobolev.sobolevSetFnExp_pos`, `Sobolev.one_div_sobolevSetFnExp_eq`,
  `Sobolev.inv_toReal_add_one_div_sobolevSetFnExp`: harmonic-difference exponent `k` satisfying
  `1 / k = 1 / q - 1 / p`.
* `Sobolev.gammaEnergy`, `Sobolev.gammaEnergy_def`, `Sobolev.gammaEnergy_zero`,
  `Sobolev.gammaEnergy_smul`, `Sobolev.gammaEnergy_mono`: `q`-Dirichlet infimal extension energy
  `Γ_U^q(u)` on open sets `U`, zero/scaling/monotonicity laws.
* `Sobolev.extensionSetFn`, `Sobolev.extensionSetFn_def`, `Sobolev.extensionSetFn_of_isOpen`,
  `Sobolev.extensionSetFn_of_not_isOpen`, `Sobolev.extensionSetFn_eq_zero_of_disjoint`,
  `Sobolev.extensionSetFn_empty`, `Sobolev.extensionSetFn_mono`,
  `Sobolev.extensionSetFn_eq_iSup_div`, `Sobolev.gammaEnergy_le_extensionSetFn_mul_norm`:
  extension set function `Φ(U)` and fundamental quotient/energy domination bounds.
* `Sobolev.extensionSetFn_le_of_isExtensionDomain`,
  `Sobolev.extensionSetFn_lt_top_of_isExtensionDomain`,
  `Sobolev.extensionSetFn_pos_of_inter_nonempty`: uniform boundedness and finiteness of `Φ` on
  `(p, q)`-extension domains, and strict positivity on open sets meeting `Ω`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

namespace Sobolev

/-! ### Section 1: Harmonic-Difference Exponent and Definitions -/

section Definitions

section Exponent

/-- The harmonic-difference exponent `k` determined by `1 / k = 1 / q - 1 / p`. -/
def sobolevSetFnExp (p q : ℝ≥0∞) : ℝ :=
  1 / (1 / q.toReal - 1 / p.toReal)

/-- Definitional unfolding of `Sobolev.sobolevSetFnExp`. -/
theorem sobolevSetFnExp_def (p q : ℝ≥0∞) :
    sobolevSetFnExp p q = 1 / (1 / q.toReal - 1 / p.toReal) := by
  rfl

/-- `Sobolev.sobolevSetFnExp p q` is nonnegative whenever `1 ≤ q ≤ p`. -/
theorem sobolevSetFnExp_nonneg {p q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqp : q ≤ p) :
    0 ≤ sobolevSetFnExp p q := by
  rw [sobolevSetFnExp_def]
  rcases eq_or_ne p ∞ with rfl | hp
  · simp only [ENNReal.toReal_top, div_zero, sub_zero, one_div, inv_inv]
    exact ENNReal.toReal_nonneg
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 (ne_top_of_le_ne_top hp hqp)
    have hle : 1 / p.toReal ≤ 1 / q.toReal :=
      one_div_le_one_div_of_le hq_pos (ENNReal.toReal_mono hp hqp)
    exact div_nonneg zero_le_one (sub_nonneg.2 hle)

/-- `Sobolev.sobolevSetFnExp p q` is strictly positive when `1 ≤ q < p < ∞`. -/
theorem sobolevSetFnExp_pos {p q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqp : q < p) (hp : p ≠ ∞) :
    0 < sobolevSetFnExp p q := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqp.ne_top
  have hlt : 1 / p.toReal < 1 / q.toReal :=
    one_div_lt_one_div_of_lt hq_pos (ENNReal.toReal_strict_mono hp hqp)
  exact one_div_pos.2 (sub_pos.2 hlt)

/-- Reciprocal formula `1 / sobolevSetFnExp p q = 1 / q.toReal - 1 / p.toReal`. -/
theorem one_div_sobolevSetFnExp_eq (p q : ℝ≥0∞) :
    1 / sobolevSetFnExp p q = 1 / q.toReal - 1 / p.toReal := by
  simp [sobolevSetFnExp_def]

/-- Exponent addition identity `1 / p.toReal + 1 / sobolevSetFnExp p q = 1 / q.toReal`. -/
theorem inv_toReal_add_one_div_sobolevSetFnExp (p q : ℝ≥0∞) :
    1 / p.toReal + 1 / sobolevSetFnExp p q = 1 / q.toReal := by
  rw [one_div_sobolevSetFnExp_eq]
  ring

end Exponent

section EnergyAndSetFn

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E]

/-- The `q`-Dirichlet infimal extension energy `Γ_U^q(u)` of `u ∈ W^{1,p}(Omega, mu)` on an open
set `U`: the infimum of `‖∇v‖_{L^q(U)}` over all `v ∈ W^{1,q}(U, mu)` agreeing with `u`
`mu`-almost everywhere on `Omega ∩ U`. -/
def gammaEnergy (mu : Measure E) [mu.IsAddHaarMeasure] (U Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : W1p mu Omega p) : ℝ≥0∞ :=
  ⨅ (v : W1p mu U q) (_ : (W1p.value v : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ U)]
    W1p.value u), ‖W1p.gradient v‖ₑ

/-- Definitional unfolding of `Sobolev.gammaEnergy`. -/
theorem gammaEnergy_def (mu : Measure E) [mu.IsAddHaarMeasure] (U Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (u : W1p mu Omega p) :
    gammaEnergy mu U Omega p q u =
      ⨅ (v : W1p mu U q) (_ : (W1p.value v : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ U)]
        W1p.value u), ‖W1p.gradient v‖ₑ := by
  rfl

/-- The `q`-Dirichlet energy of `0` is `0`. -/
@[simp]
theorem gammaEnergy_zero (mu : Measure E) [mu.IsAddHaarMeasure] (U Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    gammaEnergy mu U Omega p q 0 = 0 := by
  refine le_antisymm ?_ zero_le
  refine iInf_le_of_le (0 : W1p mu U q) (iInf_le_of_le ?_ ?_)
  · have h0U : (W1p.value (0 : W1p mu U q) : E → ℝ) =ᵐ[mu.restrict (U : Set E)] 0 := by
      simpa only [← W1p.valueL_apply, map_zero] using Lp.coeFn_zero ℝ q (mu.restrict (U : Set E))
    have h0Ω : (W1p.value (0 : W1p mu Omega p) : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] 0 := by
      simpa only [← W1p.valueL_apply, map_zero] using
        Lp.coeFn_zero ℝ p (mu.restrict (Omega : Set E))
    exact Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right h0U)
      (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset inter_subset_left h0Ω))
  · simpa only [← W1p.gradientL_apply, map_zero, eNorm_zero] using le_rfl

/-- Positive homogeneity of `Sobolev.gammaEnergy` for `0 < c : ℝ`. -/
theorem gammaEnergy_smul {mu : Measure E} [mu.IsAddHaarMeasure] {U Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {c : ℝ} (hc : 0 < c) (u : W1p mu Omega p) :
    gammaEnergy mu U Omega p q (c • u) =
      ENNReal.ofReal c * gammaEnergy mu U Omega p q u := by
  have hle : ∀ {d : ℝ} (_ : 0 < d) (w : W1p mu Omega p),
      gammaEnergy mu U Omega p q (d • w) ≤
        ENNReal.ofReal d * gammaEnergy mu U Omega p q w := by
    intro d hd w
    have hd_pos : 0 < ENNReal.ofReal d := ENNReal.ofReal_pos.2 hd
    rw [mul_comm]
    refine (ENNReal.div_le_iff_le_mul (Or.inl hd_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).mp ?_
    refine le_iInf₂ fun v hv ↦ ?_
    refine (ENNReal.div_le_iff_le_mul (Or.inl hd_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    have hv_smul : (W1p.value (d • v) : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ U)]
        W1p.value (d • w) := by
      have hv1 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_right : (Omega : Set E) ∩ U ⊆ U) (W1p.value_smul_ae d v)
      have hv2 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left : (Omega : Set E) ∩ U ⊆ Omega) (W1p.value_smul_ae d w)
      exact Filter.EventuallyEq.trans hv1
        (Filter.EventuallyEq.trans (hv.fun_comp (d * ·)) (Filter.EventuallyEq.symm hv2))
    calc gammaEnergy mu U Omega p q (d • w)
        ≤ ‖W1p.gradient (d • v)‖ₑ := iInf_le_of_le (d • v) (iInf_le_of_le hv_smul le_rfl)
      _ = ENNReal.ofReal d * ‖W1p.gradient v‖ₑ := by
          rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, eNorm_smul,
            Real.eNorm_eq_ofReal_abs, abs_of_pos hd]
      _ = ‖W1p.gradient v‖ₑ * ENNReal.ofReal d := mul_comm _ _
  refine le_antisymm (hle hc u) ?_
  have hback := hle (inv_pos.2 hc) (c • u)
  rw [inv_smul_smul₀ hc.ne'] at hback
  calc ENNReal.ofReal c * gammaEnergy mu U Omega p q u
      ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * gammaEnergy mu U Omega p q (c • u)) := by
        gcongr
    _ = (ENNReal.ofReal c * ENNReal.ofReal c⁻¹) * gammaEnergy mu U Omega p q (c • u) :=
        (mul_assoc _ _ _).symm
    _ = gammaEnergy mu U Omega p q (c • u) := by
        rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- The Sobolev extension set function `Φ(U)` associated with `Omega` and exponents `p, q`,
defined on open `U` as the supremum of `(Γ_U^q(u)) ^ k` over unit-norm
`u ∈ zeroOutsideSubmodule mu U Omega p`, and `0` on non-open sets. -/
def extensionSetFn (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (U : Set E) : ℝ≥0∞ :=
  @dite ℝ≥0∞ (IsOpen U) (Classical.propDecidable _)
    (fun hU ↦ ⨆ (u : W1p mu Omega p) (_ : u ∈ zeroOutsideSubmodule mu U Omega p)
      (_ : ‖u‖ = 1), (gammaEnergy mu ⟨U, hU⟩ Omega p q u) ^ sobolevSetFnExp p q)
    (fun _ ↦ 0)

/-- Definitional unfolding of `Sobolev.extensionSetFn`. -/
theorem extensionSetFn_def (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (U : Set E) :
    extensionSetFn mu Omega p q U =
      @dite ℝ≥0∞ (IsOpen U) (Classical.propDecidable _)
        (fun hU ↦ ⨆ (u : W1p mu Omega p) (_ : u ∈ zeroOutsideSubmodule mu U Omega p)
          (_ : ‖u‖ = 1), (gammaEnergy mu ⟨U, hU⟩ Omega p q u) ^ sobolevSetFnExp p q)
        (fun _ ↦ 0) := by
  rfl

/-- Evaluation of `Sobolev.extensionSetFn` on open sets. -/
theorem extensionSetFn_of_isOpen (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {U : Set E} (hU : IsOpen U) :
    extensionSetFn mu Omega p q U =
      ⨆ (u : W1p mu Omega p) (_ : u ∈ zeroOutsideSubmodule mu U Omega p) (_ : ‖u‖ = 1),
        (gammaEnergy mu ⟨U, hU⟩ Omega p q u) ^ sobolevSetFnExp p q :=
  dite_eq_left hU

/-- On non-open sets, `Sobolev.extensionSetFn` vanishes. -/
@[simp]
theorem extensionSetFn_of_not_isOpen (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {U : Set E} (hU : ¬IsOpen U) :
    extensionSetFn mu Omega p q U = 0 :=
  dite_eq_right hU

end EnergyAndSetFn

section FiniteDimProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Monotonicity of `Sobolev.gammaEnergy` with respect to open sets `U ≤ V`. -/
theorem gammaEnergy_mono {mu : Measure E} [mu.IsAddHaarMeasure] {U V Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hUV : U ≤ V) (u : W1p mu Omega p) :
    gammaEnergy mu U Omega p q u ≤ gammaEnergy mu V Omega p q u := by
  refine le_iInf₂ fun v hv ↦ ?_
  let vU : W1p mu U q := W1p.restrictL hUV v
  have hvU : (W1p.value vU : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ U)] W1p.value u := by
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right : (Omega : Set E) ∩ U ⊆ U) (W1p.value_restrictL_ae hUV v)
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_right (Omega : Set E) hUV) hv
    exact Filter.EventuallyEq.trans h1 h2
  have hgrad : ‖W1p.gradient vU‖ₑ ≤ ‖W1p.gradient v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Lp.norm_def, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    calc eLpNorm (W1p.gradient vU) q (mu.restrict (U : Set E))
        = eLpNorm (W1p.gradient v) q (mu.restrict (U : Set E)) :=
          eLpNorm_congr_ae (W1p.gradient_restrictL_ae hUV v)
      _ ≤ eLpNorm (W1p.gradient v) q (mu.restrict (V : Set E)) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl)
  exact (iInf_le_of_le vU (iInf_le_of_le hvU le_rfl)).trans hgrad

/-- On any set disjoint from `Omega`, `Sobolev.extensionSetFn` vanishes. -/
theorem extensionSetFn_eq_zero_of_disjoint {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {U : Set E}
    (hdisj : Disjoint U (Omega : Set E)) :
    extensionSetFn mu Omega p q U = 0 := by
  by_cases hU : IsOpen U
  · rw [extensionSetFn_of_isOpen mu Omega p q hU]
    refine le_antisymm ?_ zero_le
    refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hu1 ↦ ?_
    exfalso
    have h0 : u = 0 := eq_zero_of_mem_zeroOutsideSubmodule_of_disjoint hdisj hu
    rw [h0, norm_zero] at hu1
    exact zero_ne_one hu1
  · exact extensionSetFn_of_not_isOpen mu Omega p q hU

/-- On the empty set, `Sobolev.extensionSetFn` vanishes. -/
@[simp]
theorem extensionSetFn_empty (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    extensionSetFn mu Omega p q ∅ = 0 :=
  extensionSetFn_eq_zero_of_disjoint (empty_disjoint (Omega : Set E))

/-- Monotonicity of `Sobolev.extensionSetFn` on open sets `U ⊆ V` when `1 ≤ q ≤ p`. -/
theorem extensionSetFn_mono {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) {U V : Set E}
    (hV : IsOpen V) (hUV : U ⊆ V) :
    extensionSetFn mu Omega p q U ≤ extensionSetFn mu Omega p q V := by
  by_cases hU : IsOpen U
  · rw [extensionSetFn_of_isOpen mu Omega p q hU, extensionSetFn_of_isOpen mu Omega p q hV]
    refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hu1 ↦ ?_
    have hle : gammaEnergy mu ⟨U, hU⟩ Omega p q u ≤ gammaEnergy mu ⟨V, hV⟩ Omega p q u :=
      gammaEnergy_mono hUV u
    have hexp : 0 ≤ sobolevSetFnExp p q := sobolevSetFnExp_nonneg Fact.out hqp
    exact (ENNReal.rpow_le_rpow hle hexp).trans
      (le_iSup_of_le u (le_iSup_of_le (zeroOutsideSubmodule_mono hUV hu)
        (le_iSup_of_le hu1 le_rfl)))
  · rw [extensionSetFn_of_not_isOpen mu Omega p q hU]
    exact zero_le

/-- Quotient representation of `Sobolev.extensionSetFn`: on open `U`, `Φ(U)` equals the
supremum of `(Γ_U^q(u) / ‖u|_{Ω ∩ U}‖) ^ k` over all nonzero
`u ∈ zeroOutsideSubmodule mu U Omega p`. -/
theorem extensionSetFn_eq_iSup_div {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) {U : Set E} (hU : IsOpen U) :
    extensionSetFn mu Omega p q U =
      ⨆ (u : W1p mu Omega p) (_ : u ∈ zeroOutsideSubmodule mu U Omega p) (_ : u ≠ 0),
        (gammaEnergy mu ⟨U, hU⟩ Omega p q u /
          ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
            inter_subset_left) u‖ₑ) ^ sobolevSetFnExp p q := by
  rw [extensionSetFn_of_isOpen mu Omega p q hU]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hu1 ↦ ?_
    have hne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu1
      exact zero_ne_one hu1
    have hnorm :
        ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
          inter_subset_left) u‖ₑ = 1 := by
      rw [enorm_restrictL_inter_of_mem_zeroOutsideSubmodule hU hp hu, ← ofReal_norm,
        hu1, ENNReal.ofReal_one]
    rw [← div_one (gammaEnergy mu ⟨U, hU⟩ Omega p q u), ← hnorm]
    exact le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hne le_rfl))
  · refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hu0 ↦ ?_
    have hc : 0 < ‖u‖ := norm_pos_iff.2 hu0
    let u₁ : W1p mu Omega p := ‖u‖⁻¹ • u
    have hu₁_mem : u₁ ∈ zeroOutsideSubmodule mu U Omega p :=
      (zeroOutsideSubmodule mu U Omega p).smul_mem ‖u‖⁻¹ hu
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ hc.ne']
    have hnorm_rest :
        ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
          inter_subset_left) u‖ₑ = ENNReal.ofReal ‖u‖ := by
      rw [enorm_restrictL_inter_of_mem_zeroOutsideSubmodule hU hp hu, ← ofReal_norm]
    have hgam : gammaEnergy mu ⟨U, hU⟩ Omega p q u₁ =
        gammaEnergy mu ⟨U, hU⟩ Omega p q u /
          ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
            inter_subset_left) u‖ₑ := by
      rw [hnorm_rest, gammaEnergy_smul (inv_pos.2 hc), ENNReal.ofReal_inv_of_pos hc,
        div_eq_mul_inv, mul_comm]
    rw [← hgam]
    exact le_iSup_of_le u₁ (le_iSup_of_le hu₁_mem (le_iSup_of_le hu₁_norm le_rfl))

/-- Fundamental energy bound: for `1 ≤ q < p < ∞`, open `U`, and
`u ∈ zeroOutsideSubmodule mu U Omega p`,
`Γ_U^q(u) ≤ Φ(U)^{1/k} * ‖u|_{Ω ∩ U}‖`. -/
theorem gammaEnergy_le_extensionSetFn_mul_norm {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hqp : q < p)
    {U : Set E} (hU : IsOpen U) {u : W1p mu Omega p}
    (hu : u ∈ zeroOutsideSubmodule mu U Omega p) :
    gammaEnergy mu ⟨U, hU⟩ Omega p q u ≤
      (extensionSetFn mu Omega p q U) ^ (1 / sobolevSetFnExp p q) *
        ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
          inter_subset_left) u‖ₑ := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hk_pos : 0 < sobolevSetFnExp p q := sobolevSetFnExp_pos Fact.out hqp hp
  have hnorm_pos : 0 < ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega
      from inter_subset_left) u‖ₑ := by
    rw [enorm_restrictL_inter_of_mem_zeroOutsideSubmodule hU hp hu, ← ofReal_norm]
    exact ENNReal.ofReal_pos.2 (norm_pos_iff.2 hu0)
  have hnorm_ne_top : ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega
      from inter_subset_left) u‖ₑ ≠ ∞ := eNorm_ne_top
  refine (ENNReal.div_le_iff_le_mul (Or.inl hnorm_pos.ne') (Or.inl hnorm_ne_top)).1 ?_
  have hsup :
      (gammaEnergy mu ⟨U, hU⟩ Omega p q u /
        ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
          inter_subset_left) u‖ₑ) ^ sobolevSetFnExp p q ≤
      extensionSetFn mu Omega p q U := by
    rw [extensionSetFn_eq_iSup_div hp hU]
    exact le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hu0 le_rfl))
  have hr := ENNReal.rpow_le_rpow hsup (one_div_nonneg.2 hk_pos.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hk_pos.ne', ENNReal.rpow_one] at hr

end FiniteDimProperties

end Definitions

/-! ### Section 2: Uniform Boundedness and Positivity -/

section BoundsAndPositivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a `(p, q)`-extension domain (`1 ≤ q ≤ p`), `Sobolev.extensionSetFn` is uniformly
bounded across all `U : Set E`. -/
theorem extensionSetFn_le_of_isExtensionDomain {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p)
    (hExt : IsExtensionDomain mu Omega p q) :
    ∃ C : ℝ≥0, ∀ U : Set E,
      extensionSetFn mu Omega p q U ≤ (C : ℝ≥0∞) ^ sobolevSetFnExp p q := by
  obtain ⟨C, hC⟩ := hExt.exists_extension
  refine ⟨C, fun U ↦ ?_⟩
  by_cases hU : IsOpen U
  · rw [extensionSetFn_of_isOpen mu Omega p q hU]
    refine iSup_le fun u ↦ iSup_le fun _ ↦ iSup_le fun hu1 ↦ ?_
    obtain ⟨v, hv_ae, hv_norm⟩ := hC u
    let vU : W1p mu ⟨U, hU⟩ q := W1p.restrictL le_top v
    have hvU_ae : (W1p.value vU : E → ℝ) =ᵐ[mu.restrict ((Omega : Set E) ∩ U)] W1p.value u := by
      have h1 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_right : (Omega : Set E) ∩ U ⊆ U)
        (W1p.value_restrictL_ae (Omega := (⊤ : Opens E)) (U := ⟨U, hU⟩) le_top v)
      have h2 := ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left : (Omega : Set E) ∩ U ⊆ Omega) hv_ae
      exact Filter.EventuallyEq.trans h1 h2
    have hgrad_le : ‖W1p.gradient vU‖ₑ ≤ (C : ℝ≥0∞) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖W1p.gradient vU‖ ≤ ‖vU‖ := W1p.norm_gradient_le vU
        _ ≤ ‖v‖ := W1p.norm_restrictL_le le_top v
        _ ≤ (C : ℝ) * ‖u‖ := hv_norm
        _ = (C : ℝ) := by rw [hu1, mul_one]
    have hgam : gammaEnergy mu ⟨U, hU⟩ Omega p q u ≤ (C : ℝ≥0∞) :=
      (iInf_le_of_le vU (iInf_le_of_le hvU_ae le_rfl)).trans hgrad_le
    exact ENNReal.rpow_le_rpow hgam (sobolevSetFnExp_nonneg Fact.out hqp)
  · rw [extensionSetFn_of_not_isOpen mu Omega p q hU]
    exact zero_le

/-- On a `(p, q)`-extension domain (`1 ≤ q ≤ p`), `Sobolev.extensionSetFn` is finite on every
`U : Set E`. -/
theorem extensionSetFn_lt_top_of_isExtensionDomain {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p)
    (hExt : IsExtensionDomain mu Omega p q) (U : Set E) :
    extensionSetFn mu Omega p q U < ∞ := by
  obtain ⟨C, hC⟩ := extensionSetFn_le_of_isExtensionDomain hqp hExt
  refine (hC U).trans_lt ?_
  exact ENNReal.rpow_lt_top_of_nonneg (sobolevSetFnExp_nonneg Fact.out hqp) ENNReal.coe_ne_top

/-- **Positivity / non-degeneracy of `Sobolev.extensionSetFn`.** In a nontrivial
finite-dimensional real inner product space, for `1 ≤ q < p < ∞` and any open `U` meeting
`Omega`, `0 < extensionSetFn mu Omega p q U`. -/
theorem extensionSetFn_pos_of_inter_nonempty [Nontrivial E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hqp : q < p) {U : Set E} (hU : IsOpen U)
    (hne : (U ∩ (Omega : Set E)).Nonempty) :
    0 < extensionSetFn mu Omega p q U := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq_top : q ≠ ∞ := hqp.ne_top
  have hk_pos : 0 < sobolevSetFnExp p q := sobolevSetFnExp_pos Fact.out hqp hp
  obtain ⟨y₀, hy₀U, hy₀Ω⟩ := hne
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 (hU.inter Omega.isOpen) y₀ ⟨hy₀U, hy₀Ω⟩
  set R : ℝ := δ / 4 with hR_def
  have hR_pos : 0 < R := by positivity
  let φ : ContDiffBump y₀ := ⟨R, 2 * R, hR_pos, by linarith⟩
  have hB3_sub : ball y₀ (3 * R) ⊆ U ∩ (Omega : Set E) :=
    (ball_subset_ball (by linarith [hR_def])).trans hδ_sub
  have hB2_sub : ball y₀ (2 * R) ⊆ U ∩ (Omega : Set E) :=
    (ball_subset_ball (by linarith)).trans hB3_sub
  have hB1_sub : ball y₀ R ⊆ U ∩ (Omega : Set E) :=
    (ball_subset_ball (by linarith)).trans hB2_sub
  obtain ⟨u₀, hu₀_val, _⟩ := W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
    (mu := mu) (p := p) (φ.contDiff (n := 1)) φ.hasCompactSupport
  let u : W1p mu Omega p := W1p.restrictL le_top u₀
  have hu_ae_φ : (W1p.value u : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] φ :=
    (W1p.value_restrictL_ae (Omega := (⊤ : Opens E)) (U := Omega) le_top u₀).trans
      (ae_restrict_of_ae hu₀_val)
  have hu_mem : u ∈ zeroOutsideSubmodule mu U Omega p := by
    refine mem_zeroOutsideSubmodule_iff.2 ⟨φ, φ.continuous.continuousOn, fun x hx ↦ ?_, hu_ae_φ⟩
    by_contra hne0
    have hmem : x ∈ ball y₀ (2 * R) := by
      simpa only [φ.support_eq] using Function.mem_support.2 hne0
    exact hx.2 (hB2_sub hmem).1
  have hu_ne_zero : u ≠ 0 := by
    intro h0
    have hpos : mu (ball y₀ R) ≠ 0 := (measure_ball_pos mu y₀ hR_pos).ne'
    have hnb : (ae (mu.restrict (ball y₀ R))).NeBot :=
      ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
    have hae_val : ∀ᵐ x ∂mu.restrict (ball y₀ R), (0 : ℝ) = 1 := by
      have hsub : ball y₀ R ⊆ (Omega : Set E) := hB1_sub.trans inter_subset_right
      have h0_ae : (W1p.value u : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] 0 := by
        rw [h0]
        simpa only [← W1p.valueL_apply, map_zero] using
          Lp.coeFn_zero ℝ p (mu.restrict (Omega : Set E))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h0_ae,
        ae_restrict_of_ae_restrict_of_subset hsub hu_ae_φ,
        ae_restrict_mem isOpen_ball.measurableSet] with x hx0 hxφ hxB
      simp only [Pi.zero_apply] at hx0
      rw [← hx0, hxφ]
      exact φ.one_of_mem_closedBall (ball_subset_closedBall hxB)
    exact zero_ne_one hae_val.exists.choose_spec
  obtain ⟨e, he_norm⟩ := exists_norm_eq (E := E) zero_le_one
  let z₀ : E := y₀ + ((5 / 2 : ℝ) * R) • e
  have hz₀_sub : ball z₀ (R / 2) ⊆ ball y₀ (3 * R) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    calc dist z y₀ ≤ dist z z₀ + dist z₀ y₀ := dist_triangle _ _ _
      _ = dist z z₀ + ‖((5 / 2 : ℝ) * R) • e‖ := by simp [z₀, dist_eq_norm]
      _ = dist z z₀ + (5 / 2 : ℝ) * R := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), he_norm, mul_one]
      _ < R / 2 + (5 / 2 : ℝ) * R := by linarith
      _ = 3 * R := by ring
  have hz₀_disj : ∀ z ∈ ball z₀ (R / 2), z ∉ ball y₀ (2 * R) := by
    intro z hz hz2
    rw [mem_ball] at hz hz2
    have hdist : (5 / 2 : ℝ) * R = dist z₀ y₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        he_norm, mul_one]
    have htri : dist z₀ y₀ ≤ dist z₀ z + dist z y₀ := dist_triangle _ _ _
    rw [dist_comm z₀ z] at htri
    linarith
  let B3 : Opens E := ⟨ball y₀ (3 * R), isOpen_ball⟩
  have hB3_U : B3 ≤ ⟨U, hU⟩ := hB3_sub.trans inter_subset_left
  have hB3_inter : (B3 : Set E) ⊆ (Omega : Set E) ∩ U := fun _ hx ↦
    ⟨(hB3_sub hx).2, (hB3_sub hx).1⟩
  let m₀ : ℝ := ⨍ y in (B3 : Set E), φ y ∂mu
  let c₀ : ℝ≥0∞ := eLpNorm (fun x ↦ φ x - m₀) q (mu.restrict (B3 : Set E))
  have hc₀_pos : 0 < c₀ := by
    by_contra hc0
    have h_zero : c₀ = 0 := le_antisymm (not_lt.1 hc0) zero_le
    have hae_m₀ : (fun x ↦ φ x - m₀) =ᵐ[mu.restrict (B3 : Set E)] 0 :=
      (eLpNorm_eq_zero_iff hq0).1 h_zero
    have hm1 : m₀ = 1 := by
      have hB1_B3 : ball y₀ R ⊆ (B3 : Set E) := ball_subset_ball (by linarith)
      have hnb : (ae (mu.restrict (ball y₀ R))).NeBot := by
        rw [ae_neBot, Ne, Measure.restrict_eq_zero]
        exact (measure_ball_pos mu y₀ hR_pos).ne'
      have hae1 : ∀ᵐ x ∂mu.restrict (ball y₀ R), m₀ = 1 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hB1_B3 hae_m₀,
          ae_restrict_mem isOpen_ball.measurableSet] with x hxm hxB
        have hfx : φ x = 1 := φ.one_of_mem_closedBall (ball_subset_closedBall hxB)
        have hsub : φ x - m₀ = 0 := hxm
        linarith
      exact hae1.exists.choose_spec
    have hm0 : m₀ = 0 := by
      have hnb : (ae (mu.restrict (ball z₀ (R / 2)))).NeBot := by
        rw [ae_neBot, Ne, Measure.restrict_eq_zero]
        exact (measure_ball_pos mu z₀ (by positivity)).ne'
      have hae0 : ∀ᵐ x ∂mu.restrict (ball z₀ (R / 2)), m₀ = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hz₀_sub hae_m₀,
          ae_restrict_mem isOpen_ball.measurableSet] with x hxm hxB
        have hfx : φ x = 0 := by
          by_contra hne0
          have hmem : x ∈ ball y₀ (2 * R) := by
            simpa only [φ.support_eq] using Function.mem_support.2 hne0
          exact hz₀_disj x hxB hmem
        have hsub : φ x - m₀ = 0 := hxm
        linarith
      exact hae0.exists.choose_spec
    exact one_ne_zero (hm1.symm.trans hm0)
  let D : ℝ≥0∞ := ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * (3 * R))
  have hD_pos : 0 < D := ENNReal.ofReal_pos.2 (by positivity)
  have hD_top : D < ∞ := ENNReal.ofReal_lt_top
  have hgam_pos : 0 < gammaEnergy mu ⟨U, hU⟩ Omega p q u := by
    refine lt_of_lt_of_le (ENNReal.div_pos hc₀_pos.ne' hD_top.ne) ?_
    refine le_iInf₂ fun v hv ↦ ?_
    refine (ENNReal.div_le_iff_le_mul (Or.inl hD_pos.ne') (Or.inl hD_top.ne)).2 ?_
    let v3 : W1p mu B3 q := W1p.restrictL hB3_U v
    have hv3_ae : (W1p.value v3 : E → ℝ) =ᵐ[mu.restrict (B3 : Set E)] φ := by
      have h1 := ae_restrict_of_ae_restrict_of_subset (Subset.rfl : (B3 : Set E) ⊆ B3)
        (W1p.value_restrictL_ae hB3_U v)
      have h2 := ae_restrict_of_ae_restrict_of_subset hB3_inter hv
      have h3 := ae_restrict_of_ae_restrict_of_subset
        (hB3_inter.trans inter_subset_left) hu_ae_φ
      exact Filter.EventuallyEq.trans (Filter.EventuallyEq.trans h1 h2) h3
    have hm_eq : (⨍ y in (B3 : Set E), W1p.value v3 y ∂mu) = m₀ := average_congr hv3_ae
    have hc_eq : eLpNorm (fun x ↦ W1p.value v3 x - ⨍ y in (B3 : Set E), W1p.value v3 y ∂mu)
        q (mu.restrict (B3 : Set E)) = c₀ := by
      rw [hm_eq]
      exact eLpNorm_congr_ae (hv3_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hpoinc :=
      W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball hq_top (c := y₀) (R := 3 * R) rfl v3
    have hgrad_le : ‖W1p.gradient v3‖ₑ ≤ ‖W1p.gradient v‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Lp.norm_def, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      calc eLpNorm (W1p.gradient v3) q (mu.restrict (B3 : Set E))
          = eLpNorm (W1p.gradient v) q (mu.restrict (B3 : Set E)) :=
            eLpNorm_congr_ae (W1p.gradient_restrictL_ae hB3_U v)
        _ ≤ eLpNorm (W1p.gradient v) q (mu.restrict (U : Set E)) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono hB3_U le_rfl)
    calc c₀
        = eLpNorm (fun x ↦ W1p.value v3 x - ⨍ y in (B3 : Set E), W1p.value v3 y ∂mu)
            q (mu.restrict (B3 : Set E)) := hc_eq.symm
      _ ≤ D * ‖W1p.gradient v3‖ₑ := hpoinc
      _ ≤ D * ‖W1p.gradient v‖ₑ := by gcongr
      _ = ‖W1p.gradient v‖ₑ * D := mul_comm _ _
  have hnorm_ne_top :
      ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
        inter_subset_left) u‖ₑ ≠ ∞ := eNorm_ne_top
  have hdiv_pos : 0 < gammaEnergy mu ⟨U, hU⟩ Omega p q u /
      ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
        inter_subset_left) u‖ₑ :=
    ENNReal.div_pos hgam_pos.ne' hnorm_ne_top
  have hrpow_pos : 0 < (gammaEnergy mu ⟨U, hU⟩ Omega p q u /
      ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
        inter_subset_left) u‖ₑ) ^ sobolevSetFnExp p q := by
    rcases eq_or_ne (gammaEnergy mu ⟨U, hU⟩ Omega p q u /
        ‖W1p.restrictL (show ⟨(Omega : Set E) ∩ U, Omega.isOpen.inter hU⟩ ≤ Omega from
          inter_subset_left) u‖ₑ) ∞ with htop | hne_top
    · rw [htop, ENNReal.top_rpow_of_pos hk_pos]
      exact ENNReal.zero_lt_top
    · exact ENNReal.rpow_pos hdiv_pos hne_top
  refine hrpow_pos.trans_le ?_
  rw [extensionSetFn_eq_iSup_div hp hU]
  exact le_iSup_of_le u (le_iSup_of_le hu_mem (le_iSup_of_le hu_ne_zero le_rfl))

end BoundsAndPositivity

end Sobolev

end
