module

public import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Bounded-Variation Homeomorphism Invariance and Monotone Perturbation Stability

This module develops one-dimensional bounded-variation homeomorphism invariance, Lebesgue-measure
pushforward estimates for Lipschitz homeomorphisms, interval `W^{1,∞}` Lipschitz inversion bounds,
and sharp $L^1$ BV-composition stability estimates on open intervals `(a, b) ⊆ ℝ`:

1. **Order-equivalence and homeomorphism invariance (`eVariationOn`, `BoundedVariationOn`)**:
   pointwise variation is preserved by order-preserving and order-reversing bijections, in
   particular by every continuous injective map on `(a, b)`.
2. **Lipschitz pushforward and pullback integral inequalities on `ℝ`**: for inverse bijections
   `φ : (a, b) ↔ (c, d) : ψ` with `φ` continuous on `(a, b)` and `ψ` `K`-Lipschitz on `(c, d)`,
   `volume (ψ '' s) ≤ K * volume s`, `Measure.map φ (volume.restrict (Ioo a b)) ≤ K •
   volume.restrict (Ioo c d)`, `φ` is quasi-measure-preserving, and pullback preserves `L¹`
   integrability with sharp `L¹` bound `∫_{(a,b)} ‖f (φ x)‖ ≤ K ∫_{(c,d)} ‖f y‖`.
3. **Distributional `BV` homeomorphism invariance**: for inverse continuous bijections
   `φ : (a, b) ↔ (c, d) : ψ` preserving null sets (in particular, bi-Lipschitz / `W^{1,∞}`
   homeomorphisms), `eEssVariationOn`, `TauCeti.totalVariationOn`, and `TauCeti.MemBV` are
   invariant under pullback by `φ`.
4. **`W^{1,∞}` interval Lipschitz modulus and perturbation-inverse stability**: every `u` in
   `TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤` has `‖gradient u‖₊`-Lipschitz continuous
   representative on `[a, b]`; conversely, if `φ̃` has `K`-Lipschitz strictly increasing inverse `ψ`
   and `φ̃_n - φ̃` has Lipschitz constant `ε` with `ε * K < 1`, then `φ̃_n` is strictly increasing
   with `(K / (1 - ε * K))`-Lipschitz `W^{1,∞}` inverse.
5. **Sharp $L^1$ BV-composition stability**: for `g ∈ BV(c, d)` and `φ̃₁, φ̃₂ : (a, b) → (c, d)`
   with `φ̃₁` continuous bijective with `K₁`-Lipschitz inverse `ψ₁`, `φ̃₂` monotone and
   quasi-measure-preserving, and `|φ̃₁ x - φ̃₂ x| ≤ δ`, we obtain the sharp estimate
   `∫_{(a,b)} |g(φ̃₁ x) - g(φ̃₂ x)| ≤ K₁ * |Dg|(c, d) * δ` (and factor `2` when `φ̃₂` is
   non-monotone), together with nonlinear invariance and sharpness witnesses.

## Main declarations

- `BoundedVariation.eVariationOn_comp_eq_of_strictMonoOn`,
  `BoundedVariation.eVariationOn_comp_eq_of_strictAntiOn`,
  `BoundedVariation.eVariationOn_comp_Ioo_eq_of_continuousOn_bijOn`,
  `BoundedVariation.boundedVariationOn_comp_Ioo_iff_of_continuousOn_bijOn`.
- `MeasureTheory.volume_image_le_of_lipschitzOnWith`,
  `MeasureTheory.map_volume_restrict_Ioo_le_of_lipschitzOnWith`,
  `MeasureTheory.quasiMeasurePreserving_Ioo_of_inverse_lipschitzOnWith`,
  `MeasureTheory.lintegral_comp_Ioo_le_of_lipschitzOnWith`,
  `MeasureTheory.integrableOn_comp_Ioo_of_lipschitzOnWith`,
  `MeasureTheory.integral_norm_comp_Ioo_le_of_lipschitzOnWith`.
- `BoundedVariation.eEssVariationOn_comp_Ioo_eq_of_nullPreserving`,
  `BoundedVariation.totalVariationOn_comp_Ioo_eq_of_lipschitzOnWith`,
  `BoundedVariation.memBV_comp_Ioo_iff_of_lipschitzOnWith`.
- `BoundedVariation.lipschitzOnWith_intervalRepresentativeL`,
  `BoundedVariation.strictMonoOn_and_lipschitzOnWith_inv_of_perturbation`,
  `BoundedVariation.exists_w1p_inverse_of_perturbation`.
- `BoundedVariation.lintegral_abs_comp_sub_comp_le_of_memBV`,
  `BoundedVariation.integral_abs_comp_sub_comp_le_of_memBV`,
  `BoundedVariation.integral_abs_comp_sub_comp_le_of_memBV_nonmonotone`.
- `BoundedVariation.exists_totalVariationOn_sq_homeomorph_witness`,
  `BoundedVariation.exists_comp_sub_comp_sharpness_witness`.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
/-! ### 1. Pointwise Variation Invariance Under Order and Interval Homeomorphisms -/

namespace BoundedVariation
section PointwiseHomeomorphism

variable {E : Type*} [PseudoEMetricSpace E]

/-- Pointwise variation is invariant under a strictly monotone map on `s`. -/
theorem eVariationOn_comp_eq_of_strictMonoOn (u : ℝ → E) {s : Set ℝ} {φ : ℝ → ℝ}
    (hφ : StrictMonoOn φ s) :
    eVariationOn (u ∘ φ) s = eVariationOn u (φ '' s) :=
  eVariationOn.comp_eq_of_monotoneOn u φ hφ.monotoneOn

/-- Pointwise variation is invariant under a strictly antitone map on `s`. -/
theorem eVariationOn_comp_eq_of_strictAntiOn (u : ℝ → E) {s : Set ℝ} {φ : ℝ → ℝ}
    (hφ : StrictAntiOn φ s) :
    eVariationOn (u ∘ φ) s = eVariationOn u (φ '' s) :=
  eVariationOn.comp_eq_of_antitoneOn u φ hφ.antitoneOn

/-- Pointwise variation on an open interval `(a, b)` is invariant under any continuous bijection
onto `(c, d)`. -/
theorem eVariationOn_comp_Ioo_eq_of_continuousOn_bijOn (u : ℝ → E) {a b c d : ℝ}
    {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioo a b)) (hb : BijOn φ (Ioo a b) (Ioo c d)) :
    eVariationOn (u ∘ φ) (Ioo a b) = eVariationOn u (Ioo c d) := by
  rcases le_or_gt b a with hba | hab
  · have hemp1 : Ioo a b = ∅ := Ioo_eq_empty_of_le hba
    have hemp2 : Ioo c d = ∅ := by
      have h := hb.image_eq
      rw [hemp1, image_empty] at h
      exact h.symm
    simp [hemp1, hemp2]
  · rcases hc.strictMonoOn_of_injOn_Ioo hab hb.injOn with hmono | hanti
    · rw [eVariationOn_comp_eq_of_strictMonoOn u hmono, hb.image_eq]
    · rw [eVariationOn_comp_eq_of_strictAntiOn u hanti, hb.image_eq]

/-- `BoundedVariationOn` on `(a, b)` is equivalent to `BoundedVariationOn` on `(c, d)` under any
continuous bijection `φ : (a, b) → (c, d)`. -/
theorem boundedVariationOn_comp_Ioo_iff_of_continuousOn_bijOn (u : ℝ → E) {a b c d : ℝ}
    {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ioo a b)) (hb : BijOn φ (Ioo a b) (Ioo c d)) :
    BoundedVariationOn (u ∘ φ) (Ioo a b) ↔ BoundedVariationOn u (Ioo c d) := by
  simp only [BoundedVariationOn, eVariationOn_comp_Ioo_eq_of_continuousOn_bijOn u hc hb]

end PointwiseHomeomorphism
end BoundedVariation
/-! ### 2. Lipschitz Pushforward Measure Control and Pullback Integrability on `ℝ` -/

namespace MeasureTheory

/-- A `K`-Lipschitz map `f : ℝ → ℝ` on `s` scales Lebesgue outer measure of `f '' s` by at
most `K`. -/
theorem volume_image_le_of_lipschitzOnWith {K : ℝ≥0} {f : ℝ → ℝ} {s : Set ℝ}
    (hf : LipschitzOnWith K f s) :
    volume (f '' s) ≤ (K : ℝ≥0∞) * volume s := by
  simpa [MeasureTheory.hausdorffMeasure_real] using
    hf.hausdorffMeasure_image_le (d := 1) zero_le_one

private lemma preimage_inter_Ioo_eq_image {a b c d : ℝ} {φ ψ : ℝ → ℝ}
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d)) (hmaps_ψ : MapsTo ψ (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn ψ φ (Ioo a b)) (hright : RightInvOn ψ φ (Ioo c d)) (t : Set ℝ) :
    φ ⁻¹' t ∩ Ioo a b = ψ '' (t ∩ Ioo c d) := by
  ext x
  refine ⟨fun ⟨hxt, hxa⟩ ↦ ⟨φ x, ⟨hxt, hmaps_φ hxa⟩, hleft hxa⟩, ?_⟩
  rintro ⟨y, ⟨hyt, hyc⟩, rfl⟩
  exact ⟨by rwa [mem_preimage, hright hyc], hmaps_ψ hyc⟩

/-- For inverse maps `φ : (a, b) ↔ (c, d) : ψ` with `φ` continuous on `(a, b)` and `ψ`
`K`-Lipschitz on `(c, d)`, the pushforward of `volume.restrict (Ioo a b)` by `φ` is bounded by
`K • volume.restrict (Ioo c d)`. -/
theorem map_volume_restrict_Ioo_le_of_lipschitzOnWith {a b c d : ℝ} {K : ℝ≥0}
    {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b))
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d)) (hmaps_ψ : MapsTo ψ (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn ψ φ (Ioo a b)) (hright : RightInvOn ψ φ (Ioo c d))
    (hψ_lip : LipschitzOnWith K ψ (Ioo c d)) :
    Measure.map φ (volume.restrict (Ioo a b)) ≤ (K : ℝ≥0∞) • volume.restrict (Ioo c d) := by
  have hφ_meas : AEMeasurable φ (volume.restrict (Ioo a b)) :=
    hφ_cont.aemeasurable measurableSet_Ioo
  refine Measure.le_iff.mpr fun t ht ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hφ_meas ht, Measure.restrict_apply' measurableSet_Ioo,
    preimage_inter_Ioo_eq_image hmaps_φ hmaps_ψ hleft hright, smul_apply,
    Measure.restrict_apply' measurableSet_Ioo, smul_eq_mul]
  exact volume_image_le_of_lipschitzOnWith (hψ_lip.mono inter_subset_right)

/-- If `φ : (a, b) ↔ (c, d) : ψ` are inverse maps with `φ` measurable, continuous on `(a, b)`,
and `ψ` `K`-Lipschitz on `(c, d)`, then `φ` is quasi-measure-preserving from
`volume.restrict (Ioo a b)` to `volume.restrict (Ioo c d)`. -/
theorem quasiMeasurePreserving_Ioo_of_inverse_lipschitzOnWith {a b c d : ℝ} {K : ℝ≥0}
    {φ ψ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_cont : ContinuousOn φ (Ioo a b))
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d)) (hmaps_ψ : MapsTo ψ (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn ψ φ (Ioo a b)) (hright : RightInvOn ψ φ (Ioo c d))
    (hψ_lip : LipschitzOnWith K ψ (Ioo c d)) :
    QuasiMeasurePreserving φ (volume.restrict (Ioo a b)) (volume.restrict (Ioo c d)) := by
  have hle := map_volume_restrict_Ioo_le_of_lipschitzOnWith
    hφ_cont hmaps_φ hmaps_ψ hleft hright hψ_lip
  refine ⟨hφ_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_⟩
  have h1 := Measure.le_iff'.mp hle s
  rw [smul_apply, hs0, smul_eq_mul, mul_zero] at h1; exact nonpos_iff_eq_zero.mp h1

private lemma quasiMeasurePreserving_mk_of_inverse_lipschitzOnWith {a b c d : ℝ} {K : ℝ≥0}
    {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b))
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d)) (hmaps_ψ : MapsTo ψ (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn ψ φ (Ioo a b)) (hright : RightInvOn ψ φ (Ioo c d))
    (hψ_lip : LipschitzOnWith K ψ (Ioo c d)) :
    ∃ φm : ℝ → ℝ, Measurable φm ∧ φ =ᵐ[volume.restrict (Ioo a b)] φm ∧
      QuasiMeasurePreserving φm (volume.restrict (Ioo a b)) (volume.restrict (Ioo c d)) := by
  have hφ_aem : AEMeasurable φ (volume.restrict (Ioo a b)) :=
    hφ_cont.aemeasurable measurableSet_Ioo
  let φm := hφ_aem.mk φ
  have hφm_ae : φ =ᵐ[volume.restrict (Ioo a b)] φm := hφ_aem.ae_eq_mk
  refine ⟨φm, hφ_aem.measurable_mk, hφm_ae, hφ_aem.measurable_mk.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_⟩
  have hle := map_volume_restrict_Ioo_le_of_lipschitzOnWith
    hφ_cont hmaps_φ hmaps_ψ hleft hright hψ_lip
  have hmap_eq : Measure.map φm (volume.restrict (Ioo a b)) =
      Measure.map φ (volume.restrict (Ioo a b)) := Measure.map_congr hφm_ae.symm
  have h1 := Measure.le_iff'.mp (hmap_eq ▸ hle) s
  rw [smul_apply, hs0, smul_eq_mul, mul_zero] at h1; exact nonpos_iff_eq_zero.mp h1

/-- Extended-nonnegative integral change-of-variables upper bound along a homeomorphism with
`K`-Lipschitz inverse: `∫⁻ x in Ioo a b, f (φ x) ≤ K * ∫⁻ y in Ioo c d, f y`. -/
theorem lintegral_comp_Ioo_le_of_lipschitzOnWith {a b c d : ℝ} {K : ℝ≥0}
    {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b))
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d)) (hmaps_ψ : MapsTo ψ (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn ψ φ (Ioo a b)) (hright : RightInvOn ψ φ (Ioo c d))
    (hψ_lip : LipschitzOnWith K ψ (Ioo c d)) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioo c d))) :
    ∫⁻ x in Ioo a b, f (φ x) ≤ (K : ℝ≥0∞) * ∫⁻ y in Ioo c d, f y := by
  have hφ_aem : AEMeasurable φ (volume.restrict (Ioo a b)) :=
    hφ_cont.aemeasurable measurableSet_Ioo
  have hle := map_volume_restrict_Ioo_le_of_lipschitzOnWith
    hφ_cont hmaps_φ hmaps_ψ hleft hright hψ_lip
  have hac : Measure.map φ (volume.restrict (Ioo a b)) ≪ volume.restrict (Ioo c d) :=
    Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
      have h1 := Measure.le_iff'.mp hle s
      rw [smul_apply, hs0, smul_eq_mul, mul_zero] at h1
      exact nonpos_iff_eq_zero.mp h1
  rw [← lintegral_map' (hf.mono_ac hac) hφ_aem]
  exact (lintegral_mono' hle le_rfl).trans_eq (lintegral_smul_measure _ _)

/-- Pullback along a map `φ` with `K`-Lipschitz inverse preserves `IntegrableOn` on open
intervals. -/
theorem integrableOn_comp_Ioo_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    {a b c d : ℝ} {K : ℝ≥0} {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b))
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d)) (hmaps_ψ : MapsTo ψ (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn ψ φ (Ioo a b)) (hright : RightInvOn ψ φ (Ioo c d))
    (hψ_lip : LipschitzOnWith K ψ (Ioo c d)) {f : ℝ → E}
    (hf : IntegrableOn f (Ioo c d) volume) :
    IntegrableOn (fun x ↦ f (φ x)) (Ioo a b) volume := by
  obtain ⟨φm, _, hφm_ae, hφm_qmp⟩ := quasiMeasurePreserving_mk_of_inverse_lipschitzOnWith
    hφ_cont hmaps_φ hmaps_ψ hleft hright hψ_lip
  have hasm : AEStronglyMeasurable (fun x ↦ f (φ x)) (volume.restrict (Ioo a b)) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hφm_qmp).congr
      (hφm_ae.symm.mono fun x hx ↦ by simp [hx])
  refine ⟨hasm, ?_⟩
  have hle := lintegral_comp_Ioo_le_of_lipschitzOnWith
    hφ_cont hmaps_φ hmaps_ψ hleft hright hψ_lip hf.aestronglyMeasurable.eNorm
  have htop : (∫⁻ y in Ioo c d, ‖f y‖ₑ) < ⊤ := hf.hasFiniteIntegral
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top htop)

/-- Sharp `L¹` pullback bound along a map `φ` with `K`-Lipschitz inverse `ψ`:
`∫ x in Ioo a b, ‖f (φ x)‖ ≤ K * ∫ y in Ioo c d, ‖f y‖`. -/
theorem integral_norm_comp_Ioo_le_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    {a b c d : ℝ} {K : ℝ≥0} {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b))
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d)) (hmaps_ψ : MapsTo ψ (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn ψ φ (Ioo a b)) (hright : RightInvOn ψ φ (Ioo c d))
    (hψ_lip : LipschitzOnWith K ψ (Ioo c d)) {f : ℝ → E}
    (hf : IntegrableOn f (Ioo c d) volume) :
    ∫ x in Ioo a b, ‖f (φ x)‖ ≤ (K : ℝ) * ∫ y in Ioo c d, ‖f y‖ := by
  have hcomp := integrableOn_comp_Ioo_of_lipschitzOnWith
    hφ_cont hmaps_φ hmaps_ψ hleft hright hψ_lip hf
  have hle := lintegral_comp_Ioo_le_of_lipschitzOnWith
    hφ_cont hmaps_φ hmaps_ψ hleft hright hψ_lip hf.aestronglyMeasurable.eNorm
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hcomp,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf,
    ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (NNReal.coe_nonneg K) (integral_nonneg fun _ ↦ norm_nonneg _))).mp hle

end MeasureTheory
/-! ### 3. Distributional `BV` Homeomorphism Invariance on Open Intervals -/

namespace BoundedVariation

private lemma ae_eq_comp_of_null_preserving {a b c d : ℝ} {φ ψ : ℝ → ℝ}
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d))
    (hleft : LeftInvOn ψ φ (Ioo a b))
    (hnull : ∀ s : Set ℝ, s ⊆ Ioo c d → volume s = 0 → volume (ψ '' s) = 0)
    {u g : ℝ → ℝ} (hug : u =ᵐ[volume.restrict (Ioo c d)] g) :
    (u ∘ φ) =ᵐ[volume.restrict (Ioo a b)] (g ∘ φ) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hug ⊢
  rw [ae_iff] at hug ⊢
  let bad : Set ℝ := {y ∈ Ioo c d | u y ≠ g y}
  have hbad_sub : bad ⊆ Ioo c d := fun _ hy ↦ hy.1
  have hbad_null : volume bad = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) hug
    simp only [bad, mem_ofPred_eq] at hy ⊢
    exact fun h ↦ hy.2 (h hy.1)
  have hpre_sub : {x : ℝ | ¬(x ∈ Ioo a b → (u ∘ φ) x = (g ∘ φ) x)} ⊆ ψ '' bad := by
    intro x hx
    simp only [mem_ofPred_eq, not_imp, Function.comp_apply] at hx
    exact ⟨φ x, ⟨hmaps_φ hx.1, hx.2⟩, hleft hx.1⟩
  exact measure_mono_null hpre_sub (hnull bad hbad_sub hbad_null)

/-- Essential variation `eEssVariationOn` on `(a, b)` is invariant under any inverse pair of
continuous bijections `φ : (a, b) ↔ (c, d) : ψ` that both preserve Lebesgue null sets. -/
theorem eEssVariationOn_comp_Ioo_eq_of_nullPreserving (u : ℝ → ℝ) {a b c d : ℝ}
    {φ ψ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b)) (hψ_cont : ContinuousOn ψ (Ioo c d))
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d)) (hmaps_ψ : MapsTo ψ (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn ψ φ (Ioo a b)) (hright : RightInvOn ψ φ (Ioo c d))
    (hnull_ψ : ∀ s : Set ℝ, s ⊆ Ioo c d → volume s = 0 → volume (ψ '' s) = 0)
    (hnull_φ : ∀ s : Set ℝ, s ⊆ Ioo a b → volume s = 0 → volume (φ '' s) = 0) :
    eEssVariationOn (u ∘ φ) (Ioo a b) = eEssVariationOn u (Ioo c d) := by
  have hbij_φ : BijOn φ (Ioo a b) (Ioo c d) :=
    ⟨hmaps_φ, hleft.injOn, fun y hy ↦ ⟨ψ y, hmaps_ψ hy, hright hy⟩⟩
  have hbij_ψ : BijOn ψ (Ioo c d) (Ioo a b) :=
    ⟨hmaps_ψ, hright.injOn, fun x hx ↦ ⟨φ x, hmaps_φ hx, hleft hx⟩⟩
  have hle : ∀ (v : ℝ → ℝ) (a₁ b₁ c₁ d₁ : ℝ) (f g : ℝ → ℝ),
      ContinuousOn f (Ioo a₁ b₁) → BijOn f (Ioo a₁ b₁) (Ioo c₁ d₁) →
      MapsTo f (Ioo a₁ b₁) (Ioo c₁ d₁) → LeftInvOn g f (Ioo a₁ b₁) →
      (∀ s : Set ℝ, s ⊆ Ioo c₁ d₁ → volume s = 0 → volume (g '' s) = 0) →
      eEssVariationOn (v ∘ f) (Ioo a₁ b₁) ≤ eEssVariationOn v (Ioo c₁ d₁) := by
    intro v a₁ b₁ c₁ d₁ f g hf_cont hf_bij hf_maps hfg_left hnull
    rw [eEssVariationOn_def v (Ioo c₁ d₁)]
    refine le_iInf₂ fun w hw ↦ ?_
    have hcomp_ae : w ∘ f =ᵐ[volume.restrict (Ioo a₁ b₁)] v ∘ f :=
      ae_eq_comp_of_null_preserving hf_maps hfg_left hnull hw
    have h1 : eEssVariationOn (v ∘ f) (Ioo a₁ b₁) ≤ eVariationOn (w ∘ f) (Ioo a₁ b₁) :=
      eEssVariationOn_le_of_ae_eq hcomp_ae
    have h2 : eVariationOn (w ∘ f) (Ioo a₁ b₁) = eVariationOn w (Ioo c₁ d₁) :=
      eVariationOn_comp_Ioo_eq_of_continuousOn_bijOn w hf_cont hf_bij
    exact h1.trans_eq h2
  refine le_antisymm (hle u a b c d φ ψ hφ_cont hbij_φ hmaps_φ hleft hnull_ψ) ?_
  have hcomp_eq : (u ∘ φ) ∘ ψ =ᵐ[volume.restrict (Ioo c d)] u := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ by simp [Function.comp_apply, hright hy]
  calc eEssVariationOn u (Ioo c d)
      = eEssVariationOn ((u ∘ φ) ∘ ψ) (Ioo c d) :=
          (eEssVariationOn_congr_ae hcomp_eq).symm
    _ ≤ eEssVariationOn (u ∘ φ) (Ioo a b) :=
          hle (u ∘ φ) c d a b ψ φ hψ_cont hbij_ψ hmaps_ψ hright hnull_φ

/-- **Bi-Lipschitz homeomorphism invariance of distributional total variation.** If
`φ : (a, b) ↔ (c, d) : ψ` are inverse bi-Lipschitz maps and `u` is locally integrable on `(c, d)`
with `u ∘ φ` locally integrable on `(a, b)`, then `totalVariationOn` on `(a, b)` of `u ∘ φ` equals
`totalVariationOn` on `(c, d)` of `u`. -/
theorem totalVariationOn_comp_Ioo_eq_of_lipschitzOnWith {a b c d : ℝ} {K₁ K₂ : ℝ≥0}
    {φ ψ : ℝ → ℝ} (hφ_lip : LipschitzOnWith K₁ φ (Ioo a b))
    (hψ_lip : LipschitzOnWith K₂ ψ (Ioo c d))
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d)) (hmaps_ψ : MapsTo ψ (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn ψ φ (Ioo a b)) (hright : RightInvOn ψ φ (Ioo c d))
    {u : ℝ → ℝ} (hu : LocallyIntegrableOn u (Ioo c d) volume)
    (huφ : LocallyIntegrableOn (u ∘ φ) (Ioo a b) volume) :
    TauCeti.totalVariationOn volume ⟨Ioo a b, isOpen_Ioo⟩ (u ∘ φ) =
      TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ u := by
  have hnull_ψ : ∀ s : Set ℝ, s ⊆ Ioo c d → volume s = 0 → volume (ψ '' s) = 0 :=
    fun s hs hs0 ↦ (hψ_lip.mono hs).addHaar_image_eq_zero volume volume le_rfl hs0
  have hnull_φ : ∀ s : Set ℝ, s ⊆ Ioo a b → volume s = 0 → volume (φ '' s) = 0 :=
    fun s hs hs0 ↦ (hφ_lip.mono hs).addHaar_image_eq_zero volume volume le_rfl hs0
  rw [TauCeti.totalVariationOn_Ioo_eq_eEssVariationOn huφ,
    TauCeti.totalVariationOn_Ioo_eq_eEssVariationOn hu]
  exact eEssVariationOn_comp_Ioo_eq_of_nullPreserving u hφ_lip.continuousOn hψ_lip.continuousOn
    hmaps_φ hmaps_ψ hleft hright hnull_ψ hnull_φ

/-- **Bi-Lipschitz homeomorphism invariance of `TauCeti.MemBV` on open intervals.** -/
theorem memBV_comp_Ioo_iff_of_lipschitzOnWith {a b c d : ℝ} {K₁ K₂ : ℝ≥0}
    {φ ψ : ℝ → ℝ} (hφ_lip : LipschitzOnWith K₁ φ (Ioo a b))
    (hψ_lip : LipschitzOnWith K₂ ψ (Ioo c d))
    (hmaps_φ : MapsTo φ (Ioo a b) (Ioo c d)) (hmaps_ψ : MapsTo ψ (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn ψ φ (Ioo a b)) (hright : RightInvOn ψ φ (Ioo c d))
    {u : ℝ → ℝ} :
    TauCeti.MemBV volume ⟨Ioo a b, isOpen_Ioo⟩ (u ∘ φ) ↔
      TauCeti.MemBV volume ⟨Ioo c d, isOpen_Ioo⟩ u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hu_int : IntegrableOn u (Ioo c d) volume := by
      have hcomp := integrableOn_comp_Ioo_of_lipschitzOnWith
        hψ_lip.continuousOn hmaps_ψ hmaps_φ hright hleft hφ_lip h.integrableOn
      refine hcomp.congr_fun ?_ measurableSet_Ioo
      intro y hy
      simp [Function.comp_apply, hright hy]
    have hvar := totalVariationOn_comp_Ioo_eq_of_lipschitzOnWith
      hφ_lip hψ_lip hmaps_φ hmaps_ψ hleft hright hu_int.locallyIntegrableOn
      h.integrableOn.locallyIntegrableOn
    exact TauCeti.memBV_iff.mpr ⟨hu_int, hvar ▸ h.totalVariationOn_lt_top⟩
  · have huφ_int : IntegrableOn (u ∘ φ) (Ioo a b) volume :=
      integrableOn_comp_Ioo_of_lipschitzOnWith
        hφ_lip.continuousOn hmaps_φ hmaps_ψ hleft hright hψ_lip h.integrableOn
    have hvar := totalVariationOn_comp_Ioo_eq_of_lipschitzOnWith
      hφ_lip hψ_lip hmaps_φ hmaps_ψ hleft hright h.integrableOn.locallyIntegrableOn
      huφ_int.locallyIntegrableOn
    exact TauCeti.memBV_iff.mpr ⟨huφ_int, hvar.symm ▸ h.totalVariationOn_lt_top⟩

end BoundedVariation
/-! ### 4. Interval `W^{1,∞}` Lipschitz Modulus and Perturbation-Inverse Stability -/

section W1InftyPerturbation

namespace BoundedVariation

open TauCeti (W1p)
open TauCeti.W1p

/-- Every `W^{1,∞}(a, b)` function (`a < b`) has a `‖gradient u‖₊`-Lipschitz continuous
representative `TauCeti.W1p.intervalRepresentativeL hab u` on `[a, b]`. -/
theorem lipschitzOnWith_intervalRepresentativeL {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤) :
    LipschitzOnWith ‖gradient u‖₊ (fun x : ℝ ↦ intervalRepresentativeL hab u (projIcc a b hab.le x))
      (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [projIcc_of_mem hab.le hx, projIcc_of_mem hab.le hy, Real.dist_eq, Real.dist_eq,
    coe_nnNorm]
  let xs : Icc a b := ⟨x, hx⟩
  let ys : Icc a b := ⟨y, hy⟩
  have hftc := integral_gradient_eq_intervalRepresentativeL_sub hab u ys xs
  change |intervalRepresentativeL hab u xs - intervalRepresentativeL hab u ys| ≤
    ‖gradient u‖ * |x - y|
  rw [← hftc, ← Real.norm_eq_abs]
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc y x → ‖gradient u t‖ ≤ ‖gradient u‖ := by
    have hsub : uIoc y x ⊆ Ioc a b := by
      intro t ht
      have htm : min y x < t ∧ t ≤ max y x := ht
      exact ⟨lt_of_le_of_lt (le_min hy.1 hx.1) htm.1, le_trans htm.2 (max_le hy.2 hx.2)⟩
    have htop := Lp.ae_norm_le_norm_top (gradient u)
    change ∀ᵐ t ∂volume.restrict (Ioo a b), ‖gradient u t‖ ≤ ‖gradient u‖ at htop
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioc] at htop
    filter_upwards [htop] with t ht hmem
    exact ht (hsub hmem)
  simpa [abs_sub_comm] using intervalIntegral.norm_integral_le_of_norm_le_const_ae hae

/-- **Lipschitz inverse persistence under `W^{1,∞}`-small perturbations.** Suppose `φ` is strictly
increasing on `[a, b]` (`a < b`) with `K`-Lipschitz inverse `ψ` on `[φ a, φ b]` (`0 < K`), and
`φₙ` is continuous on `[a, b]` with perturbation `φ - φₙ` `ε`-Lipschitz on `[a, b]`. If
`ε * K < 1`, then `φₙ` is strictly increasing on `[a, b]`, maps `(a, b)` onto `(φₙ a, φₙ b)`,
and admits a `K / (1 - ε * K)`-Lipschitz inverse `ψₙ` on `[φₙ a, φₙ b]`. -/
theorem strictMonoOn_and_lipschitzOnWith_inv_of_perturbation {a b : ℝ} (hab : a < b)
    {φ ψ φₙ : ℝ → ℝ} {K ε : ℝ≥0} (hK : 0 < K)
    (hφ_mono : StrictMonoOn φ (Icc a b))
    (hleft : LeftInvOn ψ φ (Icc a b))
    (hψ_lip : LipschitzOnWith K ψ (Icc (φ a) (φ b)))
    (hφₙ_cont : ContinuousOn φₙ (Icc a b))
    (hdiff_lip : LipschitzOnWith ε (φ - φₙ) (Icc a b))
    (hsmall : (ε : ℝ) * K < 1) :
    StrictMonoOn φₙ (Icc a b) ∧
    BijOn φₙ (Icc a b) (Icc (φₙ a) (φₙ b)) ∧
    BijOn φₙ (Ioo a b) (Ioo (φₙ a) (φₙ b)) ∧
    ∃ ψₙ : ℝ → ℝ,
      MapsTo ψₙ (Icc (φₙ a) (φₙ b)) (Icc a b) ∧
      MapsTo ψₙ (Ioo (φₙ a) (φₙ b)) (Ioo a b) ∧
      LeftInvOn ψₙ φₙ (Icc a b) ∧
      RightInvOn ψₙ φₙ (Icc (φₙ a) (φₙ b)) ∧
      LipschitzOnWith ⟨(K : ℝ) / (1 - (ε : ℝ) * K),
        div_nonneg K.2 (sub_pos.mpr hsmall).le⟩ ψₙ (Icc (φₙ a) (φₙ b)) := by
  have hK_pos : (0 : ℝ) < K := hK
  have hden_pos : 0 < 1 - (ε : ℝ) * K := sub_pos.mpr hsmall
  have hlower_φ : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, x₁ ≤ x₂ →
      (1 / (K : ℝ)) * (x₂ - x₁) ≤ φ x₂ - φ x₁ := by
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    have hφ₁₂ : φ x₁ ≤ φ x₂ := hφ_mono.monotoneOn hx₁ hx₂ hx₁₂
    have hy₁ : φ x₁ ∈ Icc (φ a) (φ b) :=
      ⟨hφ_mono.monotoneOn (left_mem_Icc.mpr hab.le) hx₁ hx₁.1,
        hφ_mono.monotoneOn hx₁ (right_mem_Icc.mpr hab.le) hx₁.2⟩
    have hy₂ : φ x₂ ∈ Icc (φ a) (φ b) :=
      ⟨hφ_mono.monotoneOn (left_mem_Icc.mpr hab.le) hx₂ hx₂.1,
        hφ_mono.monotoneOn hx₂ (right_mem_Icc.mpr hab.le) hx₂.2⟩
    have hlip := hψ_lip.dist_le_mul (φ x₂) hy₂ (φ x₁) hy₁
    rw [hleft hx₂, hleft hx₁, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hx₁₂), abs_of_nonneg (sub_nonneg.mpr hφ₁₂)] at hlip
    rw [one_div, inv_mul_le_iff₀ hK_pos]
    exact hlip
  have hlower_φₙ : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, x₁ ≤ x₂ →
      ((1 - (ε : ℝ) * K) / K) * (x₂ - x₁) ≤ φₙ x₂ - φₙ x₁ := by
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    have hdiff := hdiff_lip.dist_le_mul x₂ hx₂ x₁ hx₁
    simp only [Pi.sub_apply, Real.dist_eq] at hdiff
    rw [abs_of_nonneg (sub_nonneg.mpr hx₁₂)] at hdiff
    have habs : (φ x₂ - φₙ x₂) - (φ x₁ - φₙ x₁) ≤ (ε : ℝ) * (x₂ - x₁) :=
      (le_abs_self _).trans hdiff
    have h1 := hlower_φ x₁ hx₁ x₂ hx₂ hx₁₂
    have hident : (1 - (ε : ℝ) * K) / K = 1 / K - ε := by field_simp [hK_pos.ne']
    rw [hident]
    linarith
  have hmono_n : StrictMonoOn φₙ (Icc a b) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hpos : 0 < ((1 - (ε : ℝ) * K) / K) * (x₂ - x₁) :=
      mul_pos (div_pos hden_pos hK_pos) (sub_pos.mpr hlt)
    linarith [hlower_φₙ x₁ hx₁ x₂ hx₂ hlt.le]
  have himg_Icc : φₙ '' Icc a b = Icc (φₙ a) (φₙ b) :=
    hφₙ_cont.image_Icc_of_monotoneOn hab.le hmono_n.monotoneOn
  have himg_Ioo : φₙ '' Ioo a b = Ioo (φₙ a) (φₙ b) :=
    hφₙ_cont.image_Ioo_of_strictMonoOn hab.le hmono_n
  have hbij_Icc : BijOn φₙ (Icc a b) (Icc (φₙ a) (φₙ b)) :=
    ⟨fun _ hx ↦ himg_Icc ▸ mem_image_of_mem φₙ hx, hmono_n.injOn,
      himg_Icc ▸ surjOn_image φₙ (Icc a b)⟩
  have hbij_Ioo : BijOn φₙ (Ioo a b) (Ioo (φₙ a) (φₙ b)) :=
    ⟨fun _ hx ↦ himg_Ioo ▸ mem_image_of_mem φₙ hx,
      hmono_n.injOn.mono Ioo_subset_Icc_self, himg_Ioo ▸ surjOn_image φₙ (Ioo a b)⟩
  classical
  let ψₙ : ℝ → ℝ := Function.invFunOn φₙ (Icc a b)
  have hmaps_ψₙ : MapsTo ψₙ (Icc (φₙ a) (φₙ b)) (Icc a b) := fun y hy ↦ by
    rw [← himg_Icc] at hy
    exact Function.invFunOn_mem hy
  have hleft_n : LeftInvOn ψₙ φₙ (Icc a b) := hmono_n.injOn.leftInvOn_invFunOn
  have hright_n : RightInvOn ψₙ φₙ (Icc (φₙ a) (φₙ b)) := fun y hy ↦ by
    rw [← himg_Icc] at hy
    exact Function.invFunOn_eq hy
  have hmaps_ψₙ_Ioo : MapsTo ψₙ (Ioo (φₙ a) (φₙ b)) (Ioo a b) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (himg_Ioo ▸ hy : y ∈ φₙ '' Ioo a b)
    rwa [hleft_n (Ioo_subset_Icc_self hx)]
  have hψₙ_lip : LipschitzOnWith ⟨(K : ℝ) / (1 - (ε : ℝ) * K),
      div_nonneg K.2 hden_pos.le⟩ ψₙ (Icc (φₙ a) (φₙ b)) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    change |ψₙ y₁ - ψₙ y₂| ≤ ((K : ℝ) / (1 - (ε : ℝ) * K)) * |y₁ - y₂|
    have hx₁ : ψₙ y₁ ∈ Icc a b := hmaps_ψₙ hy₁
    have hx₂ : ψₙ y₂ ∈ Icc a b := hmaps_ψₙ hy₂
    have hcoeff_pos : 0 < (1 - (ε : ℝ) * K) / K := div_pos hden_pos hK_pos
    have hident : ((K : ℝ) / (1 - (ε : ℝ) * K)) * ((1 - (ε : ℝ) * K) / K) = 1 := by
      rw [div_mul_div_comm, mul_comm (K : ℝ) _, div_self (mul_ne_zero hden_pos.ne' hK_pos.ne')]
    rcases le_total (ψₙ y₁) (ψₙ y₂) with h12 | h21
    · have hlow := hlower_φₙ (ψₙ y₁) hx₁ (ψₙ y₂) hx₂ h12
      rw [hright_n hy₁, hright_n hy₂] at hlow
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12), abs_sub_comm y₁ y₂,
        abs_of_nonneg (by linarith [mul_nonneg hcoeff_pos.le (sub_nonneg.mpr h12)])]
      calc ψₙ y₂ - ψₙ y₁
          = (((K : ℝ) / (1 - (ε : ℝ) * K)) * ((1 - (ε : ℝ) * K) / K)) * (ψₙ y₂ - ψₙ y₁) := by
              rw [hident, one_mul]
        _ = ((K : ℝ) / (1 - (ε : ℝ) * K)) * (((1 - (ε : ℝ) * K) / K) * (ψₙ y₂ - ψₙ y₁)) :=
              mul_assoc _ _ _
        _ ≤ ((K : ℝ) / (1 - (ε : ℝ) * K)) * (y₂ - y₁) :=
              mul_le_mul_of_nonneg_left hlow (div_nonneg K.2 hden_pos.le)
    · have hlow := hlower_φₙ (ψₙ y₂) hx₂ (ψₙ y₁) hx₁ h21
      rw [hright_n hy₁, hright_n hy₂] at hlow
      rw [abs_of_nonneg (sub_nonneg.mpr h21),
        abs_of_nonneg (by linarith [mul_nonneg hcoeff_pos.le (sub_nonneg.mpr h21)])]
      calc ψₙ y₁ - ψₙ y₂
          = (((K : ℝ) / (1 - (ε : ℝ) * K)) * ((1 - (ε : ℝ) * K) / K)) * (ψₙ y₁ - ψₙ y₂) := by
              rw [hident, one_mul]
        _ = ((K : ℝ) / (1 - (ε : ℝ) * K)) * (((1 - (ε : ℝ) * K) / K) * (ψₙ y₁ - ψₙ y₂)) :=
              mul_assoc _ _ _
        _ ≤ ((K : ℝ) / (1 - (ε : ℝ) * K)) * (y₁ - y₂) :=
              mul_le_mul_of_nonneg_left hlow (div_nonneg K.2 hden_pos.le)
  exact ⟨hmono_n, hbij_Icc, hbij_Ioo, ψₙ, hmaps_ψₙ, hmaps_ψₙ_Ioo, hleft_n, hright_n, hψₙ_lip⟩

/-- **Existence of the `W^{1,∞}` perturbed inverse.** Under the hypotheses of
`strictMonoOn_and_lipschitzOnWith_inv_of_perturbation`, the inverse `ψₙ` defines a genuine element
of `W1p volume ⟨Ioo (φₙ a) (φₙ b), isOpen_Ioo⟩ ⊤` whose gradient norm is at most
`K / (1 - ε * K)`. -/
theorem exists_w1p_inverse_of_perturbation {a b : ℝ} (hab : a < b)
    {φ ψ φₙ : ℝ → ℝ} {K ε : ℝ≥0} (hK : 0 < K)
    (hφ_mono : StrictMonoOn φ (Icc a b))
    (hleft : LeftInvOn ψ φ (Icc a b))
    (hψ_lip : LipschitzOnWith K ψ (Icc (φ a) (φ b)))
    (hφₙ_cont : ContinuousOn φₙ (Icc a b))
    (hdiff_lip : LipschitzOnWith ε (φ - φₙ) (Icc a b))
    (hsmall : (ε : ℝ) * K < 1) :
    ∃ ψₙ : ℝ → ℝ,
      MapsTo ψₙ (Icc (φₙ a) (φₙ b)) (Icc a b) ∧
      LeftInvOn ψₙ φₙ (Icc a b) ∧
      RightInvOn ψₙ φₙ (Icc (φₙ a) (φₙ b)) ∧
      ∃ uₙ : W1p volume ⟨Ioo (φₙ a) (φₙ b), isOpen_Ioo⟩ ⊤,
        value uₙ =ᵐ[volume.restrict (Ioo (φₙ a) (φₙ b))] ψₙ ∧
        ‖gradient uₙ‖ ≤ (K : ℝ) / (1 - (ε : ℝ) * K) := by
  obtain ⟨hmono_n, _, _, ψₙ, hmaps_ψₙ, _, hleft_n, hright_n, hψₙ_lip⟩ :=
    strictMonoOn_and_lipschitzOnWith_inv_of_perturbation hab hK hφ_mono
      hleft hψ_lip hφₙ_cont hdiff_lip hsmall
  have hlt : φₙ a < φₙ b :=
    hmono_n (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hψₙ_ac : AbsolutelyContinuousOnInterval ψₙ (φₙ a) (φₙ b) :=
    (by rwa [uIcc_of_le hlt.le] :
      LipschitzOnWith _ ψₙ (uIcc (φₙ a) (φₙ b))).absolutelyContinuousOnInterval
  have hderiv_bd : ∀ᵐ x ∂volume.restrict (Ioo (φₙ a) (φₙ b)),
      ‖deriv ψₙ x‖ ≤ (K : ℝ) / (1 - (ε : ℝ) * K) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitzOn (Ioo_mem_nhds hx.1 hx.2)
        (hψₙ_lip.mono Ioo_subset_Icc_self)
  have hmemLp_d : MemLp (deriv ψₙ) ⊤ (volume.restrict (Ioo (φₙ a) (φₙ b))) :=
    MemLp.of_bound (aestronglyMeasurable_deriv ψₙ (volume.restrict (Ioo (φₙ a) (φₙ b))))
      _ hderiv_bd
  obtain ⟨uₙ, huₙ_val, huₙ_grad⟩ := hψₙ_ac.exists_w1p_value_gradient_ae_eq hmemLp_d
  have hgrad_norm : ‖gradient uₙ‖ ≤ (K : ℝ) / (1 - (ε : ℝ) * K) := by
    refine Lp.norm_top_le_of_ae_bound (div_nonneg K.2 (sub_pos.mpr hsmall).le) ?_
    filter_upwards [huₙ_grad, hderiv_bd] with x hx_eq hx_bd
    rwa [hx_eq]
  exact ⟨ψₙ, hmaps_ψₙ, hleft_n, hright_n, uₙ, huₙ_val, hgrad_norm⟩

end BoundedVariation

end W1InftyPerturbation
/-! ### 5. Sharp $L^1$ BV-Composition Stability (Welper Composition Bound) -/

namespace BoundedVariation

private noncomputable def bvCutExt (g : ℝ → ℝ) (c d y : ℝ) : ℝ :=
  if y ∈ Ioo c d then g y else 0

private lemma bvCutExt_of_mem {g : ℝ → ℝ} {c d y : ℝ} (hy : y ∈ Ioo c d) :
    bvCutExt g c d y = g y := by simp [bvCutExt, hy]

private lemma bvCutExt_abs_le {g : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hg : BoundedVariationOn g (Ioo c d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |bvCutExt g c d y| ≤ M := by
  let x₀ : ℝ := (c + d) / 2
  have hx₀ : x₀ ∈ Ioo c d := by dsimp [x₀]; exact ⟨by linarith, by linarith⟩
  let M : ℝ := |g x₀| + (eVariationOn g (Ioo c d)).toReal
  refine ⟨M, add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg, fun y ↦ ?_⟩
  by_cases hy : y ∈ Ioo c d
  · rw [bvCutExt_of_mem hy]
    have hdist := eVariationOn.edist_le g hy hx₀
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hg,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hdist
    linarith [abs_sub_abs_le_abs_sub (g y) (g x₀)]
  · simp only [bvCutExt, hy, ↓reduceIte, abs_zero]
    exact add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg

private lemma bvCutExt_rightLim_eq {g : ℝ → ℝ} {c d y : ℝ} (hy : y ∈ Ioo c d)
    (hrc : ContinuousWithinAt g (Ici y) y) :
    Function.rightLim (bvCutExt g c d) y = g y := by
  have hwithin : ContinuousWithinAt (bvCutExt g c d) (Ioi y) y := by
    have hcont_ioi : ContinuousWithinAt g (Ioi y) y := hrc.mono Ioi_subset_Ici_self
    refine hcont_ioi.congr_of_eventuallyEq ?_ (bvCutExt_of_mem hy)
    exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hy.2) fun z hz ↦
      bvCutExt_of_mem ⟨hy.1.trans hz.1, hz.2⟩
  have hne : (𝓝[>] y).NeBot := nhdsGT_neBot_of_exists_gt ⟨d, hy.2⟩
  have hwt := hwithin.tendsto
  rw [bvCutExt_of_mem hy] at hwt
  exact rightLim_eq_of_tendsto (h := hne) hwt

private lemma bvCutExt_boundedVariationOn {g : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hg : BoundedVariationOn g (Ioo c d)) :
    BoundedVariationOn (bvCutExt g c d) Set.univ := by
  classical
  obtain ⟨M, hM0, hbd⟩ := bvCutExt_abs_le hcd hg
  rw [BoundedVariationOn, ← lt_top_iff_ne_top]
  have hstep_le : ∀ x y : ℝ, edist (bvCutExt g c d x) (bvCutExt g c d y) ≤ ENNReal.ofReal (2 * M) :=
    fun x y ↦ by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by linarith [hbd x, hbd y]))
  have hle : eVariationOn (bvCutExt g c d) Set.univ ≤
      ENNReal.ofReal (4 * M) + eVariationOn g (Ioo c d) := by
    rw [eVariationOn]
    refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
    let T := (Finset.range (n + 1)).filter (fun i ↦ u i ∈ Ioo c d)
    by_cases hT : T.Nonempty
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = T.min' hT := ⟨_, rfl⟩
      obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₁ = T.max' hT := ⟨_, rfl⟩
      have hk₀_mem : k₀ ∈ T := hk₀ ▸ Finset.min'_mem T hT
      have hk₁_mem : k₁ ∈ T := hk₁ ▸ Finset.max'_mem T hT
      have hk₀_le_k₁ : k₀ ≤ k₁ := hk₀ ▸ Finset.min'_le T k₁ hk₁_mem
      have hk₁_le_n : k₁ ≤ n :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₁_mem).1)
      have hmid_in : ∀ i, k₀ ≤ i → i ≤ k₁ → u i ∈ Ioo c d := fun i hi0 hi1 ↦
        ⟨(Finset.mem_filter.mp hk₀_mem).2.1.trans_le (hu hi0),
          (hu hi1).trans_lt (Finset.mem_filter.mp hk₁_mem).2.2⟩
      have hout_not : ∀ i ≤ n, i < k₀ ∨ k₁ < i → u i ∉ Ioo c d := fun i hin hor hui ↦ by
        have himem : i ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hin), hui⟩
        rcases hor with hlt | hgt
        · exact absurd (hk₀ ▸ Finset.min'_le T i himem) (not_le.mpr hlt)
        · exact absurd (hk₁ ▸ Finset.le_max' T i himem) (not_le.mpr hgt)
      have hpoint : ∀ i ∈ Finset.range n,
          edist (bvCutExt g c d (u (i + 1))) (bvCutExt g c d (u i)) ≤
            (if k₀ ≤ i ∧ i < k₁ then edist (g (u (i + 1))) (g (u i)) else 0) +
            (if 0 < k₀ ∧ i = k₀ - 1 then ENNReal.ofReal (2 * M) else 0) +
            (if k₁ < n ∧ i = k₁ then ENNReal.ofReal (2 * M) else 0) := by
        intro i hi
        have hin : i < n := Finset.mem_range.mp hi
        by_cases hmid : k₀ ≤ i ∧ i < k₁
        · have hu1 := hmid_in i hmid.1 hmid.2.le
          have hu2 := hmid_in (i + 1) (hmid.1.trans (Nat.le_succ i)) hmid.2
          rw [bvCutExt_of_mem hu1, bvCutExt_of_mem hu2]
          have hite : edist (g (u (i + 1))) (g (u i)) ≤
              (if k₀ ≤ i ∧ i < k₁ then edist (g (u (i + 1))) (g (u i)) else 0) := by
            split_ifs
            exact le_rfl
          exact hite.trans (le_self_add.trans le_self_add)
        · by_cases hleft : 0 < k₀ ∧ i = k₀ - 1
          · have hite : ENNReal.ofReal (2 * M) ≤
                (if 0 < k₀ ∧ i = k₀ - 1 then ENNReal.ofReal (2 * M) else 0) := by
              split_ifs
              exact le_rfl
            exact (hstep_le (u (i + 1)) (u i)).trans
              (hite.trans (le_add_self.trans le_self_add))
          · by_cases hright : k₁ < n ∧ i = k₁
            · have hite : ENNReal.ofReal (2 * M) ≤
                  (if k₁ < n ∧ i = k₁ then ENNReal.ofReal (2 * M) else 0) := by
                split_ifs
                exact le_rfl
              exact (hstep_le (u (i + 1)) (u i)).trans (hite.trans le_add_self)
            · have hni : u i ∉ Ioo c d := by
                refine hout_not i hin.le ?_
                by_contra! hcon
                have hk1_lt : i = k₁ :=
                  le_antisymm hcon.2 (not_lt.mp (fun hlt ↦ hmid ⟨hcon.1, hlt⟩))
                exact hright ⟨hk1_lt ▸ hin, hk1_lt⟩
              have hni1 : u (i + 1) ∉ Ioo c d := by
                refine hout_not (i + 1) hin ?_
                by_contra! hcon
                rcases lt_or_eq_of_le hcon.1 with hlt | heq
                · exact hmid ⟨Nat.lt_succ_iff.mp hlt, hcon.2⟩
                · exact hleft ⟨heq ▸ Nat.succ_pos i, by rw [heq, Nat.add_sub_cancel]⟩
              simp only [bvCutExt, hni, hni1, ↓reduceIte, edist_self]
              exact zero_le
      have hsum_mid : ∑ i ∈ Finset.range n,
            (if k₀ ≤ i ∧ i < k₁ then edist (g (u (i + 1))) (g (u i)) else 0) ≤
          eVariationOn g (Ioo c d) := by
        let m := k₁ - k₀
        let v : ℕ → ℝ := fun j ↦ u (k₀ + min j m)
        have hv_mono : Monotone v := fun i j hij ↦
          hu (Nat.add_le_add_left (min_le_min_right m hij) k₀)
        have hv_mem : ∀ j, v j ∈ Ioo c d := fun j ↦
          hmid_in (k₀ + min j m) (Nat.le_add_right _ _) (by
            have hm : k₀ + m = k₁ := Nat.add_sub_of_le hk₀_le_k₁
            exact (Nat.add_le_add_left (min_le_right _ _) k₀).trans_eq hm)
        have heq_sum :
            ∑ i ∈ Finset.range n,
                (if k₀ ≤ i ∧ i < k₁ then edist (g (u (i + 1))) (g (u i)) else 0) =
              ∑ j ∈ Finset.range m, edist (g (v (j + 1))) (g (v j)) := by
          rw [← Finset.sum_filter (p := fun i ↦ k₀ ≤ i ∧ i < k₁)]
          have hfilt_eq : (Finset.range n).filter (fun i ↦ k₀ ≤ i ∧ i < k₁) = Finset.Ico k₀ k₁ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.trans_le hk₁_le_n, h⟩⟩
          rw [hfilt_eq, Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < m := Finset.mem_range.mp hj
          simp [v, min_eq_left hj_lt.le, min_eq_left (Nat.succ_le_of_lt hj_lt), add_assoc]
        rw [heq_sum]
        exact eVariationOn.sum_le (u := v) hv_mono hv_mem
      have hbound_left : ∑ i ∈ Finset.range n,
          (if 0 < k₀ ∧ i = k₀ - 1 then ENNReal.ofReal (2 * M) else 0) ≤ ENNReal.ofReal (2 * M) := by
        by_cases hk0 : 0 < k₀
        · have hk0_sub : k₀ - 1 ∈ Finset.range n := Finset.mem_range.mpr
            (Nat.lt_of_lt_of_le (Nat.sub_lt hk0 one_pos) (hk₀_le_k₁.trans hk₁_le_n))
          rw [Finset.sum_eq_single (k₀ - 1) (fun i _ hi ↦ by simp [hi])
            (fun hnot ↦ absurd hk0_sub hnot)]; simp [hk0]
        · simp [hk0]
      have hbound_right : ∑ i ∈ Finset.range n,
          (if k₁ < n ∧ i = k₁ then ENNReal.ofReal (2 * M) else 0) ≤ ENNReal.ofReal (2 * M) := by
        by_cases hk1 : k₁ < n
        · have hk1_in : k₁ ∈ Finset.range n := Finset.mem_range.mpr hk1
          rw [Finset.sum_eq_single k₁ (fun i _ hi ↦ by simp [hi])
            (fun hnot ↦ absurd hk1_in hnot)]; simp [hk1]
        · simp [hk1]
      have h4m : ENNReal.ofReal (2 * M) + ENNReal.ofReal (2 * M) = ENNReal.ofReal (4 * M) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      calc ∑ i ∈ Finset.range n, edist (bvCutExt g c d (u (i + 1))) (bvCutExt g c d (u i))
          ≤ ∑ i ∈ Finset.range n,
              ((if k₀ ≤ i ∧ i < k₁ then edist (g (u (i + 1))) (g (u i)) else 0) +
                (if 0 < k₀ ∧ i = k₀ - 1 then ENNReal.ofReal (2 * M) else 0) +
                (if k₁ < n ∧ i = k₁ then ENNReal.ofReal (2 * M) else 0)) :=
              Finset.sum_le_sum hpoint
        _ = (∑ i ∈ Finset.range n,
                (if k₀ ≤ i ∧ i < k₁ then edist (g (u (i + 1))) (g (u i)) else 0)) +
              (∑ i ∈ Finset.range n,
                (if 0 < k₀ ∧ i = k₀ - 1 then ENNReal.ofReal (2 * M) else 0)) +
              (∑ i ∈ Finset.range n,
                (if k₁ < n ∧ i = k₁ then ENNReal.ofReal (2 * M) else 0)) := by
              simp only [Finset.sum_add_distrib]
        _ ≤ eVariationOn g (Ioo c d) + ENNReal.ofReal (2 * M) + ENNReal.ofReal (2 * M) :=
              add_le_add (add_le_add hsum_mid hbound_left) hbound_right
        _ = ENNReal.ofReal (4 * M) + eVariationOn g (Ioo c d) := by
              rw [add_assoc, h4m, add_comm]
    · have hnot : ∀ i ≤ n, u i ∉ Ioo c d := fun i hi hu_in ↦
        hT ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hu_in⟩⟩
      rw [Finset.sum_eq_zero fun i hi ↦ by
        have hin := Finset.mem_range.mp hi; simp [bvCutExt, hnot i hin.le, hnot (i + 1) hin]]
      exact zero_le
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hg.lt_top⟩)

private lemma monotone_interval_clamped {a b c d : ℝ} {φ : ℝ → ℝ} (hcd : c ≤ d)
    (hmaps : MapsTo φ (Ioo a b) (Ioo c d)) (hmono : MonotoneOn φ (Ioo a b)) :
    Monotone (fun x : ℝ ↦ if x ≤ a then c else if x < b then φ x else d) := by
  intro x y hxy
  by_cases hxa : x ≤ a
  · simp only [hxa, ↓reduceIte]
    by_cases hya : y ≤ a
    · simp [hya]
    · by_cases hyb : y < b
      · simp only [hya, ↓reduceIte, hyb]; exact (hmaps ⟨lt_of_not_ge hya, hyb⟩).1.le
      · simp only [hya, ↓reduceIte, hyb]; exact hcd
  · have hxa_lt : a < x := lt_of_not_ge hxa
    have hya : ¬ y ≤ a := not_le.mpr (hxa_lt.trans_le hxy)
    by_cases hxb : x < b
    · by_cases hyb : y < b
      · simp only [hxa, ↓reduceIte, hxb, hya, hyb]
        exact hmono ⟨hxa_lt, hxb⟩ ⟨lt_of_not_ge hya, hyb⟩ hxy
      · simp only [hxa, ↓reduceIte, hxb, hya, hyb]; exact (hmaps ⟨hxa_lt, hxb⟩).2.le
    · have hyb : ¬ y < b := not_lt.mpr ((not_lt.mp hxb).trans hxy)
      simp [hxa, hxb, hya, hyb]

/-- **Sharp $L^1$ BV-composition stability (monotone homeomorphism form).** Let `c < d`,
`g : ℝ → ℝ` satisfy `TauCeti.MemBV volume ⟨Ioo c d, isOpen_Ioo⟩ g`. Let `φ₁, φ₂ : ℝ → ℝ` map
`(a, b)` into `(c, d)` with both `MonotoneOn` on `(a, b)`, `φ₁` continuous bijective onto `(c, d)`
with `K₁`-Lipschitz inverse `ψ₁`, `φ₂` quasi-measure-preserving from `volume.restrict (Ioo a b)` to
`volume.restrict (Ioo c d)`, and `∀ x ∈ Ioo a b, |φ₁ x - φ₂ x| ≤ δ`. Then
`∫⁻ x in Ioo a b, ‖g (φ₁ x) - g (φ₂ x)‖ₑ ≤`
`(K₁ : ℝ≥0∞) * ENNReal.ofReal δ * TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g`. -/
theorem lintegral_abs_comp_sub_comp_le_of_memBV {a b c d δ : ℝ}
    (hcd : c < d) {K₁ : ℝ≥0} {g φ₁ ψ₁ φ₂ : ℝ → ℝ}
    (hg : TauCeti.MemBV volume ⟨Ioo c d, isOpen_Ioo⟩ g)
    (hφ₁_cont : ContinuousOn φ₁ (Ioo a b)) (hφ₁_mono : MonotoneOn φ₁ (Ioo a b))
    (hmaps_φ₁ : MapsTo φ₁ (Ioo a b) (Ioo c d)) (hmaps_ψ₁ : MapsTo ψ₁ (Ioo c d) (Ioo a b))
    (hleft₁ : LeftInvOn ψ₁ φ₁ (Ioo a b)) (hright₁ : RightInvOn ψ₁ φ₁ (Ioo c d))
    (hψ₁_lip : LipschitzOnWith K₁ ψ₁ (Ioo c d))
    (hmaps_φ₂ : MapsTo φ₂ (Ioo a b) (Ioo c d)) (hφ₂_mono : MonotoneOn φ₂ (Ioo a b))
    (hφ₂_qmp : QuasiMeasurePreserving φ₂ (volume.restrict (Ioo a b))
      (volume.restrict (Ioo c d)))
    (hclose : ∀ x ∈ Ioo a b, |φ₁ x - φ₂ x| ≤ δ) :
    ∫⁻ x in Ioo a b, ‖g (φ₁ x) - g (φ₂ x)‖ₑ ≤
      (K₁ : ℝ≥0∞) * ENNReal.ofReal δ * TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g := by
  obtain ⟨g_rc, hgrc_ae, hgrc_rc, hgrc_var⟩ :=
    TauCeti.exists_ae_eq_rightContinuous_eVariationOn_Ioo hcd
      hg.integrableOn.locallyIntegrableOn hg.totalVariationOn_lt_top
  have hgrc_bv_Ioo : BoundedVariationOn g_rc (Ioo c d) := by
    rw [BoundedVariationOn, hgrc_var]
    exact hg.totalVariationOn_lt_top.ne
  let F := bvCutExt g_rc c d
  have hF_bv : BoundedVariationOn F Set.univ := bvCutExt_boundedVariationOn hcd hgrc_bv_Ioo
  have hF_rightLim : ∀ y ∈ Ioo c d, F.rightLim y = g_rc y := fun y hy ↦
    bvCutExt_rightLim_eq hy (hgrc_rc y hy)
  let ν : Measure ℝ := hF_bv.vectorMeasure.variation
  have hν_Ioo : ν (Ioo c d) = TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g := by
    change hF_bv.vectorMeasure.variation (Ioo c d) = _
    rw [hF_bv.variation_vectorMeasure_Ioo_right, ← hgrc_var]
    exact eVariationOn.congr fun y hy ↦ hF_rightLim y hy
  obtain ⟨φ₁_mk, _, hφ₁_mk_ae, hφ₁_mk_qmp⟩ := quasiMeasurePreserving_mk_of_inverse_lipschitzOnWith
    hφ₁_cont hmaps_φ₁ hmaps_ψ₁ hleft₁ hright₁ hψ₁_lip
  have hcomp₁_ae : (fun x ↦ g (φ₁ x)) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ g_rc (φ₁ x) := by
    filter_upwards [hφ₁_mk_ae, hgrc_ae.comp_tendsto hφ₁_mk_qmp.tendsto_ae] with x hx hgx
    rw [hx]; exact hgx.symm
  have hcomp₂_ae : (fun x ↦ g (φ₂ x)) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ g_rc (φ₂ x) :=
    (hgrc_ae.comp_tendsto hφ₂_qmp.tendsto_ae).symm
  have hsub_ae : (fun x ↦ ‖g (φ₁ x) - g (φ₂ x)‖ₑ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ ‖g_rc (φ₁ x) - g_rc (φ₂ x)‖ₑ := by
    filter_upwards [hcomp₁_ae, hcomp₂_ae] with x h1 h2
    rw [h1, h2]
  rw [lintegral_congr_ae hsub_ae]
  let φ₁m : ℝ → ℝ := fun x ↦ if x ≤ a then c else if x < b then φ₁ x else d
  let φ₂m : ℝ → ℝ := fun x ↦ if x ≤ a then c else if x < b then φ₂ x else d
  have hφ₁m_meas : Measurable φ₁m :=
    (monotone_interval_clamped hcd.le hmaps_φ₁ hφ₁_mono).measurable
  have hφ₂m_meas : Measurable φ₂m :=
    (monotone_interval_clamped hcd.le hmaps_φ₂ hφ₂_mono).measurable
  have hφ₁m_eq : ∀ x ∈ Ioo a b, φ₁m x = φ₁ x := fun x hx ↦ by
    simp [φ₁m, not_le.mpr hx.1, hx.2]
  have hφ₂m_eq : ∀ x ∈ Ioo a b, φ₂m x = φ₂ x := fun x hx ↦ by
    simp [φ₂m, not_le.mpr hx.1, hx.2]
  let ker : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ if min (φ₁m p.1) (φ₂m p.1) < p.2 ∧ p.2 ≤ max (φ₁m p.1) (φ₂m p.1) then 1 else 0
  have hker_meas : Measurable ker := by
    have hset : MeasurableSet {p : ℝ × ℝ | min (φ₁m p.1) (φ₂m p.1) < p.2 ∧
        p.2 ≤ max (φ₁m p.1) (φ₂m p.1)} :=
      (measurableSet_lt ((hφ₁m_meas.comp measurable_fst).min (hφ₂m_meas.comp measurable_fst))
        measurable_snd).inter
        (measurableSet_le measurable_snd
          ((hφ₁m_meas.comp measurable_fst).max (hφ₂m_meas.comp measurable_fst)))
    exact Measurable.ite hset measurable_const measurable_const
  have hpt_le : ∀ x ∈ Ioo a b,
      ‖g_rc (φ₁ x) - g_rc (φ₂ x)‖ₑ ≤ ∫⁻ z in Ioo c d, ker (x, z) ∂ν := by
    intro x hx
    have hmem₁ := hmaps_φ₁ hx
    have hmem₂ := hmaps_φ₂ hx
    have hlo : min (φ₁ x) (φ₂ x) ∈ Ioo c d := min_rec' (· ∈ Ioo c d) hmem₁ hmem₂
    have hhi : max (φ₁ x) (φ₂ x) ∈ Ioo c d := max_rec' (· ∈ Ioo c d) hmem₁ hmem₂
    have hsub_ioc : Ioc (min (φ₁ x) (φ₂ x)) (max (φ₁ x) (φ₂ x)) ⊆ Ioo c d := fun z hz ↦
      ⟨hlo.1.trans hz.1, hz.2.trans_lt hhi.2⟩
    have hdiff_eq : ‖g_rc (φ₁ x) - g_rc (φ₂ x)‖ₑ =
        ‖hF_bv.vectorMeasure (Ioc (min (φ₁ x) (φ₂ x)) (max (φ₁ x) (φ₂ x)))‖ₑ := by
      rw [hF_bv.vectorMeasure_Ioc min_le_max, hF_rightLim _ hhi, hF_rightLim _ hlo]
      rcases le_total (φ₁ x) (φ₂ x) with h12 | h21
      · rw [min_eq_left h12, max_eq_right h12, eNorm_sub_rev]
      · rw [min_eq_right h21, max_eq_left h21]
    rw [hdiff_eq]
    refine (VectorMeasure.eNorm_measure_le_variation hF_bv.vectorMeasure _).trans ?_
    have hind : ν (Ioc (min (φ₁ x) (φ₂ x)) (max (φ₁ x) (φ₂ x))) =
        ∫⁻ z in Ioo c d, ker (x, z) ∂ν := by
      have hker_x : (fun z ↦ ker (x, z)) =
          (Ioc (min (φ₁ x) (φ₂ x)) (max (φ₁ x) (φ₂ x))).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext z
        simp only [ker, hφ₁m_eq x hx, hφ₂m_eq x hx, Set.indicator_apply, Set.mem_Ioc]
      rw [hker_x, lintegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul,
        Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub_ioc]
    exact le_of_eq hind
  have hmono_int : ∫⁻ x in Ioo a b, ‖g_rc (φ₁ x) - g_rc (φ₂ x)‖ₑ ≤
      ∫⁻ x in Ioo a b, ∫⁻ z in Ioo c d, ker (x, z) ∂ν :=
    setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt_le)
  refine hmono_int.trans ?_
  change ∫⁻ x in Ioo a b, ∫⁻ z in Ioo c d, ker (x, z) ∂ν ≤ _
  rw [lintegral_lintegral_swap hker_meas.aemeasurable]
  have hslice_le : ∀ z ∈ Ioo c d,
      ∫⁻ x in Ioo a b, ker (x, z) ≤ (K₁ : ℝ≥0∞) * ENNReal.ofReal δ := by
    intro z _
    let Apos : Set ℝ := {x ∈ Ioo a b | φ₁ x < z ∧ z ≤ φ₂ x}
    let Aneg : Set ℝ := {x ∈ Ioo a b | φ₂ x < z ∧ z ≤ φ₁ x}
    have hker_eq : ∀ x ∈ Ioo a b,
        ker (x, z) = if x ∈ Apos ∪ Aneg then (1 : ℝ≥0∞) else 0 := fun x hx ↦ by
      dsimp only [ker]
      rw [hφ₁m_eq x hx, hφ₂m_eq x hx]
      have hiff : (min (φ₁ x) (φ₂ x) < z ∧ z ≤ max (φ₁ x) (φ₂ x)) ↔ x ∈ Apos ∪ Aneg := by
        simp only [mem_union, Apos, Aneg, mem_ofPred_eq, hx, true_and]
        rcases le_total (φ₁ x) (φ₂ x) with h12 | h21
        · rw [min_eq_left h12, max_eq_right h12]
          exact ⟨fun h ↦ Or.inl h, fun h ↦ by rcases h with h | h <;> [exact h; linarith]⟩
        · rw [min_eq_right h21, max_eq_left h21]
          exact ⟨fun h ↦ Or.inr h, fun h ↦ by rcases h with h | h <;> [linarith; exact h]⟩
      simp only [hiff]
    have hker_ae : (fun x ↦ ker (x, z)) =ᵐ[volume.restrict (Ioo a b)]
        (Apos ∪ Aneg).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun x hx ↦ by
        rw [hker_eq x hx, Set.indicator_apply]
    rw [lintegral_congr_ae hker_ae]
    have hslice_sub : ∃ J : Set ℝ, MeasurableSet J ∧ volume J ≤ ENNReal.ofReal δ ∧
        ∀ x ∈ Apos ∪ Aneg, φ₁m x ∈ J := by
      by_cases hne : Apos.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hAneg_empty : Aneg = ∅ := by
          ext x₁
          simp only [mem_empty_iff_false, iff_false]
          intro hx₁
          rcases le_total x₀ x₁ with h01 | h10
          · have hm := hφ₂_mono hx₀.1 hx₁.1 h01
            linarith [hx₀.2.2, hx₁.2.1]
          · have hm := hφ₁_mono hx₁.1 hx₀.1 h10
            linarith [hx₀.2.1, hx₁.2.2]
        refine ⟨Ico (z - δ) z, measurableSet_Ico, ?_, fun x hx ↦ ?_⟩
        · rw [Real.volume_Ico, sub_sub_cancel]
        · rw [hAneg_empty, union_empty] at hx
          rw [hφ₁m_eq x hx.1]
          refine ⟨?_, hx.2.1⟩
          linarith [(abs_le.mp (hclose x hx.1)).1, hx.2.2]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨Icc z (z + δ), measurableSet_Icc, ?_, fun x hx ↦ ?_⟩
        · rw [Real.volume_Icc, add_sub_cancel_left]
        · rw [hne, empty_union] at hx
          rw [hφ₁m_eq x hx.1]
          refine ⟨hx.2.2, ?_⟩
          linarith [(abs_le.mp (hclose x hx.1)).2, hx.2.1]
    obtain ⟨J, hJ_meas, hJ_vol, hJ_mem⟩ := hslice_sub
    let S : Set ℝ := Ioo a b ∩ φ₁m ⁻¹' J
    have hS_meas : MeasurableSet S := measurableSet_Ioo.inter (hJ_meas.preimage hφ₁m_meas)
    have hpt_ind : (Apos ∪ Aneg).indicator (fun _ ↦ (1 : ℝ≥0∞)) ≤
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := fun x ↦ by
      by_cases hx : x ∈ Apos ∪ Aneg
      · have hxIoo : x ∈ Ioo a b := by
          rcases hx with h | h <;> exact h.1
        have hxS : x ∈ S := ⟨hxIoo, hJ_mem x hx⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxS]
      · rw [Set.indicator_of_notMem hx]
        exact zero_le
    have hS_img : S ⊆ ψ₁ '' (J ∩ Ioo c d) := fun x ⟨hxIoo, hxJ⟩ ↦ by
      refine ⟨φ₁ x, ⟨?_, hmaps_φ₁ hxIoo⟩, hleft₁ hxIoo⟩
      simpa only [mem_preimage, hφ₁m_eq x hxIoo] using hxJ
    calc ∫⁻ x in Ioo a b, (Apos ∪ Aneg).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
        ≤ ∫⁻ x in Ioo a b, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := lintegral_mono hpt_ind
      _ = (volume.restrict (Ioo a b)) S := by
          rw [lintegral_indicator hS_meas, setLIntegral_const, one_mul]
      _ ≤ volume S := Measure.restrict_le_self S
      _ ≤ volume (ψ₁ '' (J ∩ Ioo c d)) := measure_mono hS_img
      _ ≤ (K₁ : ℝ≥0∞) * volume (J ∩ Ioo c d) :=
          volume_image_le_of_lipschitzOnWith (hψ₁_lip.mono inter_subset_right)
      _ ≤ (K₁ : ℝ≥0∞) * volume J := mul_le_mul_right (measure_mono inter_subset_left) _
      _ ≤ (K₁ : ℝ≥0∞) * ENNReal.ofReal δ := mul_le_mul_right hJ_vol _
  have hbound_out : ∫⁻ z in Ioo c d, (∫⁻ x in Ioo a b, ker (x, z)) ∂ν ≤
      ∫⁻ _ in Ioo c d, ((K₁ : ℝ≥0∞) * ENNReal.ofReal δ) ∂ν :=
    setLIntegral_mono_ae' (μ := ν) measurableSet_Ioo (Eventually.of_forall hslice_le)
  refine hbound_out.trans_eq ?_
  rw [setLIntegral_const, hν_Ioo]

/-- **Sharp Bochner $L^1$ BV-composition stability (monotone homeomorphism form).**
Under the hypotheses of `BoundedVariation.lintegral_abs_comp_sub_comp_le_of_memBV` with `0 ≤ δ`, the
difference `(g ∘ φ₁) - (g ∘ φ₂)` is integrable on `(a, b)` and satisfies
`∫ x in Ioo a b, |g (φ₁ x) - g (φ₂ x)| ≤`
`K₁ * (TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g).toReal * δ`. -/
theorem integral_abs_comp_sub_comp_le_of_memBV {a b c d δ : ℝ}
    (hcd : c < d) (hδ : 0 ≤ δ) {K₁ : ℝ≥0} {g φ₁ ψ₁ φ₂ : ℝ → ℝ}
    (hg : TauCeti.MemBV volume ⟨Ioo c d, isOpen_Ioo⟩ g)
    (hφ₁_cont : ContinuousOn φ₁ (Ioo a b)) (hφ₁_mono : MonotoneOn φ₁ (Ioo a b))
    (hmaps_φ₁ : MapsTo φ₁ (Ioo a b) (Ioo c d)) (hmaps_ψ₁ : MapsTo ψ₁ (Ioo c d) (Ioo a b))
    (hleft₁ : LeftInvOn ψ₁ φ₁ (Ioo a b)) (hright₁ : RightInvOn ψ₁ φ₁ (Ioo c d))
    (hψ₁_lip : LipschitzOnWith K₁ ψ₁ (Ioo c d))
    (hmaps_φ₂ : MapsTo φ₂ (Ioo a b) (Ioo c d)) (hφ₂_mono : MonotoneOn φ₂ (Ioo a b))
    (hφ₂_qmp : QuasiMeasurePreserving φ₂ (volume.restrict (Ioo a b))
      (volume.restrict (Ioo c d)))
    (hclose : ∀ x ∈ Ioo a b, |φ₁ x - φ₂ x| ≤ δ) :
    IntegrableOn (fun x ↦ |g (φ₁ x) - g (φ₂ x)|) (Ioo a b) volume ∧
      ∫ x in Ioo a b, |g (φ₁ x) - g (φ₂ x)| ≤
        (K₁ : ℝ) * (TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g).toReal * δ := by
  obtain ⟨_, _, hφ₁m_ae, hφ₁m_qmp⟩ := quasiMeasurePreserving_mk_of_inverse_lipschitzOnWith
    hφ₁_cont hmaps_φ₁ hmaps_ψ₁ hleft₁ hright₁ hψ₁_lip
  have hasm₁ : AEStronglyMeasurable (fun x ↦ g (φ₁ x)) (volume.restrict (Ioo a b)) :=
    (hg.integrableOn.aestronglyMeasurable.comp_quasiMeasurePreserving hφ₁m_qmp).congr
      (hφ₁m_ae.symm.mono fun x hx ↦ by simp [hx])
  have hasm₂ : AEStronglyMeasurable (fun x ↦ g (φ₂ x)) (volume.restrict (Ioo a b)) :=
    hg.integrableOn.aestronglyMeasurable.comp_quasiMeasurePreserving hφ₂_qmp
  have hlin := lintegral_abs_comp_sub_comp_le_of_memBV hcd hg hφ₁_cont hφ₁_mono
    hmaps_φ₁ hmaps_ψ₁ hleft₁ hright₁ hψ₁_lip hmaps_φ₂ hφ₂_mono hφ₂_qmp hclose
  have hfin_rhs : ((K₁ : ℝ≥0∞) * ENNReal.ofReal δ *
      TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
      hg.totalVariationOn_lt_top
  have hint_sub : IntegrableOn (fun x ↦ g (φ₁ x) - g (φ₂ x)) (Ioo a b) volume :=
    ⟨hasm₁.sub hasm₂, hlin.trans_lt hfin_rhs⟩
  refine ⟨hint_sub.abs, ?_⟩
  have heq_norm : ∫ x in Ioo a b, |g (φ₁ x) - g (φ₂ x)| = ∫ x in Ioo a b, ‖g (φ₁ x) - g (φ₂ x)‖ :=
    rfl
  rw [heq_norm]
  have hof : ENNReal.ofReal (∫ x in Ioo a b, ‖g (φ₁ x) - g (φ₂ x)‖) ≤
      ENNReal.ofReal ((K₁ : ℝ) * (TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g).toReal *
        δ) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hint_sub]
    have htv : TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g =
        ENNReal.ofReal (TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g).toReal :=
      (ENNReal.ofReal_toReal hg.totalVariationOn_lt_top.ne).symm
    have hK₁_nn : (0 : ℝ) ≤ K₁ := NNReal.coe_nonneg K₁
    have hmul : ENNReal.ofReal ((K₁ : ℝ) *
          (TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g).toReal * δ) =
        (K₁ : ℝ≥0∞) * ENNReal.ofReal δ *
          TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g := by
      rw [ENNReal.ofReal_mul (mul_nonneg hK₁_nn ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul hK₁_nn, ENNReal.ofReal_coe_nnreal, ← htv]
      ring
    exact hlin.trans_eq hmul.symm
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (NNReal.coe_nonneg K₁) ENNReal.toReal_nonneg) hδ)).mp hof

/-- **General (non-monotone) $L^1$ BV-composition stability.** If `φ₂ : (a, b) → (c, d)` is an
arbitrary quasi-measure-preserving perturbation within uniform distance `δ` of a continuous
bijection `φ₁` with `K₁`-Lipschitz inverse `ψ₁`, then
`∫ x in Ioo a b, |g (φ₁ x) - g (φ₂ x)| ≤`
`2 * K₁ * (TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g).toReal * δ`. -/
theorem integral_abs_comp_sub_comp_le_of_memBV_nonmonotone {a b c d δ : ℝ}
    (hcd : c < d) (hδ : 0 ≤ δ) {K₁ : ℝ≥0} {g φ₁ ψ₁ φ₂ : ℝ → ℝ}
    (hg : TauCeti.MemBV volume ⟨Ioo c d, isOpen_Ioo⟩ g)
    (hφ₁_cont : ContinuousOn φ₁ (Ioo a b))
    (hmaps_φ₁ : MapsTo φ₁ (Ioo a b) (Ioo c d)) (hmaps_ψ₁ : MapsTo ψ₁ (Ioo c d) (Ioo a b))
    (hleft₁ : LeftInvOn ψ₁ φ₁ (Ioo a b)) (hright₁ : RightInvOn ψ₁ φ₁ (Ioo c d))
    (hψ₁_lip : LipschitzOnWith K₁ ψ₁ (Ioo c d))
    (hmaps_φ₂ : MapsTo φ₂ (Ioo a b) (Ioo c d))
    (hφ₂_qmp : QuasiMeasurePreserving φ₂ (volume.restrict (Ioo a b))
      (volume.restrict (Ioo c d)))
    (hclose : ∀ x ∈ Ioo a b, |φ₁ x - φ₂ x| ≤ δ) :
    IntegrableOn (fun x ↦ |g (φ₁ x) - g (φ₂ x)|) (Ioo a b) volume ∧
      ∫ x in Ioo a b, |g (φ₁ x) - g (φ₂ x)| ≤
        2 * (K₁ : ℝ) * (TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g).toReal * δ := by
  obtain ⟨g_rc, hgrc_ae, hgrc_rc, hgrc_var⟩ :=
    TauCeti.exists_ae_eq_rightContinuous_eVariationOn_Ioo hcd
      hg.integrableOn.locallyIntegrableOn hg.totalVariationOn_lt_top
  have hgrc_bv_Ioo : BoundedVariationOn g_rc (Ioo c d) := by
    rw [BoundedVariationOn, hgrc_var]
    exact hg.totalVariationOn_lt_top.ne
  let F := bvCutExt g_rc c d
  have hF_bv : BoundedVariationOn F Set.univ := bvCutExt_boundedVariationOn hcd hgrc_bv_Ioo
  have hF_rightLim : ∀ y ∈ Ioo c d, F.rightLim y = g_rc y := fun y hy ↦
    bvCutExt_rightLim_eq hy (hgrc_rc y hy)
  let ν : Measure ℝ := hF_bv.vectorMeasure.variation
  have hν_Ioo : ν (Ioo c d) = TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g := by
    change hF_bv.vectorMeasure.variation (Ioo c d) = _
    rw [hF_bv.variation_vectorMeasure_Ioo_right, ← hgrc_var]
    exact eVariationOn.congr fun y hy ↦ hF_rightLim y hy
  obtain ⟨φ₁m, hφ₁m_meas, hφ₁m_ae, hφ₁m_qmp⟩ := quasiMeasurePreserving_mk_of_inverse_lipschitzOnWith
    hφ₁_cont hmaps_φ₁ hmaps_ψ₁ hleft₁ hright₁ hψ₁_lip
  have hcomp₁_ae : (fun x ↦ g (φ₁ x)) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ g_rc (φ₁ x) := by
    filter_upwards [hφ₁m_ae, hgrc_ae.comp_tendsto hφ₁m_qmp.tendsto_ae] with x hx hgx
    rw [hx]; exact hgx.symm
  have hcomp₂_ae : (fun x ↦ g (φ₂ x)) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ g_rc (φ₂ x) :=
    (hgrc_ae.comp_tendsto hφ₂_qmp.tendsto_ae).symm
  have hsub_ae : (fun x ↦ ‖g (φ₁ x) - g (φ₂ x)‖ₑ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ ‖g_rc (φ₁ x) - g_rc (φ₂ x)‖ₑ := by
    filter_upwards [hcomp₁_ae, hcomp₂_ae] with x h1 h2
    rw [h1, h2]
  have hasm₁ : AEStronglyMeasurable (fun x ↦ g (φ₁ x)) (volume.restrict (Ioo a b)) :=
    (hg.integrableOn.aestronglyMeasurable.comp_quasiMeasurePreserving hφ₁m_qmp).congr
      (hφ₁m_ae.symm.mono fun x hx ↦ by simp [hx])
  have hasm₂ : AEStronglyMeasurable (fun x ↦ g (φ₂ x)) (volume.restrict (Ioo a b)) :=
    hg.integrableOn.aestronglyMeasurable.comp_quasiMeasurePreserving hφ₂_qmp
  let φ₂m : ℝ → ℝ := hφ₂_qmp.aemeasurable.mk φ₂
  have hφ₂m_meas : Measurable φ₂m := hφ₂_qmp.aemeasurable.measurable_mk
  have hφ₂m_ae : φ₂ =ᵐ[volume.restrict (Ioo a b)] φ₂m := hφ₂_qmp.aemeasurable.ae_eq_mk
  let ker : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ if min (φ₁m p.1) (φ₂m p.1) < p.2 ∧ p.2 ≤ max (φ₁m p.1) (φ₂m p.1) then 1 else 0
  have hker_meas : Measurable ker := by
    have hset : MeasurableSet {p : ℝ × ℝ | min (φ₁m p.1) (φ₂m p.1) < p.2 ∧
        p.2 ≤ max (φ₁m p.1) (φ₂m p.1)} :=
      (measurableSet_lt ((hφ₁m_meas.comp measurable_fst).min (hφ₂m_meas.comp measurable_fst))
        measurable_snd).inter
        (measurableSet_le measurable_snd
          ((hφ₁m_meas.comp measurable_fst).max (hφ₂m_meas.comp measurable_fst)))
    exact Measurable.ite hset measurable_const measurable_const
  have hpt_ae : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ‖g_rc (φ₁ x) - g_rc (φ₂ x)‖ₑ ≤ ∫⁻ z in Ioo c d, ker (x, z) ∂ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ₁m_ae, hφ₂m_ae] with x hx h1 h2
    have hmem₁ := hmaps_φ₁ hx
    have hmem₂ := hmaps_φ₂ hx
    have hlo : min (φ₁ x) (φ₂ x) ∈ Ioo c d := min_rec' (· ∈ Ioo c d) hmem₁ hmem₂
    have hhi : max (φ₁ x) (φ₂ x) ∈ Ioo c d := max_rec' (· ∈ Ioo c d) hmem₁ hmem₂
    have hsub_ioc : Ioc (min (φ₁ x) (φ₂ x)) (max (φ₁ x) (φ₂ x)) ⊆ Ioo c d := fun z hz ↦
      ⟨hlo.1.trans hz.1, hz.2.trans_lt hhi.2⟩
    have hdiff_eq : ‖g_rc (φ₁ x) - g_rc (φ₂ x)‖ₑ =
        ‖hF_bv.vectorMeasure (Ioc (min (φ₁ x) (φ₂ x)) (max (φ₁ x) (φ₂ x)))‖ₑ := by
      rw [hF_bv.vectorMeasure_Ioc min_le_max, hF_rightLim _ hhi, hF_rightLim _ hlo]
      rcases le_total (φ₁ x) (φ₂ x) with h12 | h21
      · rw [min_eq_left h12, max_eq_right h12, eNorm_sub_rev]
      · rw [min_eq_right h21, max_eq_left h21]
    rw [hdiff_eq]
    refine (VectorMeasure.eNorm_measure_le_variation hF_bv.vectorMeasure _).trans ?_
    have hind : ν (Ioc (min (φ₁ x) (φ₂ x)) (max (φ₁ x) (φ₂ x))) =
        ∫⁻ z in Ioo c d, ker (x, z) ∂ν := by
      have hker_x : (fun z ↦ ker (x, z)) =
          (Ioc (min (φ₁ x) (φ₂ x)) (max (φ₁ x) (φ₂ x))).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext z
        simp only [ker, ← h1, ← h2, Set.indicator_apply, Set.mem_Ioc]
      rw [hker_x, lintegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul,
        Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub_ioc]
    exact le_of_eq hind
  have hlin : ∫⁻ x in Ioo a b, ‖g (φ₁ x) - g (φ₂ x)‖ₑ ≤
      2 * (K₁ : ℝ≥0∞) * ENNReal.ofReal δ *
        TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g := by
    rw [lintegral_congr_ae hsub_ae]
    refine (lintegral_mono_ae hpt_ae).trans ?_
    change ∫⁻ x in Ioo a b, ∫⁻ z in Ioo c d, ker (x, z) ∂ν ≤ _
    rw [lintegral_lintegral_swap hker_meas.aemeasurable]
    have hslice_le : ∀ z ∈ Ioo c d,
        ∫⁻ x in Ioo a b, ker (x, z) ≤ 2 * (K₁ : ℝ≥0∞) * ENNReal.ofReal δ := by
      intro z _
      let S : Set ℝ := Ioo a b ∩ φ₁m ⁻¹' Icc (z - δ) (z + δ)
      have hS_meas : MeasurableSet S :=
        measurableSet_Ioo.inter (measurableSet_Icc.preimage hφ₁m_meas)
      have hker_le_S : (fun x ↦ ker (x, z)) ≤ᵐ[volume.restrict (Ioo a b)]
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ₁m_ae, hφ₂m_ae] with x hx h1 h2
        by_cases hkz : min (φ₁m x) (φ₂m x) < z ∧ z ≤ max (φ₁m x) (φ₂m x)
        · have hbd : |φ₁ x - z| ≤ δ := by
            rw [← h1, ← h2] at hkz
            have hclose_x := abs_le.mp (hclose x hx)
            rw [abs_le]
            rcases le_total (φ₁ x) (φ₂ x) with h12 | h21
            · rw [min_eq_left h12, max_eq_right h12] at hkz
              exact ⟨by linarith [hkz.2, hclose_x.1], by linarith [hkz.1]⟩
            · rw [min_eq_right h21, max_eq_left h21] at hkz
              exact ⟨by linarith [hkz.2], by linarith [hkz.1, hclose_x.2]⟩
          have hxS : x ∈ S := ⟨hx, by
            rw [mem_preimage, mem_Icc, ← h1]
            have := abs_le.mp hbd
            exact ⟨by linarith, by linarith⟩⟩
          dsimp only [ker]
          split_ifs
          rw [Set.indicator_of_mem hxS]
        · dsimp only [ker]
          split_ifs
          exact zero_le
      let G : Set ℝ := S ∩ {x | φ₁m x = φ₁ x}
      have hvol_S : volume S ≤ volume G := by
        have hdiff_null : volume (S \ G) = 0 := by
          have hsub_null : S \ G ⊆ Ioo a b ∩ {x | φ₁ x ≠ φ₁m x} := by
            intro x hx
            refine ⟨hx.1.1, fun heq ↦ hx.2 ⟨hx.1, heq.symm⟩⟩
          have hae_ne : volume (Ioo a b ∩ {x | φ₁ x ≠ φ₁m x}) = 0 := by
            have := (ae_restrict_iff' measurableSet_Ioo).mp hφ₁m_ae
            rw [ae_iff] at this
            refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) this
            exact fun h ↦ hx2 (h hx1)
          exact measure_mono_null hsub_null hae_ne
        calc volume S
            ≤ volume (G ∪ (S \ G)) := measure_mono fun x hx ↦ by
                by_cases hxG : x ∈ G <;> [exact Or.inl hxG; exact Or.inr ⟨hx, hxG⟩]
          _ ≤ volume G + volume (S \ G) := measure_union_le _ _
          _ = volume G := by rw [hdiff_null, add_zero]
      have hG_img : G ⊆ ψ₁ '' (Icc (z - δ) (z + δ) ∩ Ioo c d) := fun x ⟨⟨hxIoo, hxJ⟩, hxe⟩ ↦ by
        refine ⟨φ₁ x, ⟨?_, hmaps_φ₁ hxIoo⟩, hleft₁ hxIoo⟩
        rw [mem_preimage, hxe] at hxJ
        exact hxJ
      calc ∫⁻ x in Ioo a b, ker (x, z)
          ≤ ∫⁻ x in Ioo a b, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := lintegral_mono_ae hker_le_S
        _ = (volume.restrict (Ioo a b)) S := by
            rw [lintegral_indicator hS_meas, setLIntegral_const, one_mul]
        _ ≤ volume S := Measure.restrict_le_self S
        _ ≤ volume G := hvol_S
        _ ≤ volume (ψ₁ '' (Icc (z - δ) (z + δ) ∩ Ioo c d)) := measure_mono hG_img
        _ ≤ (K₁ : ℝ≥0∞) * volume (Icc (z - δ) (z + δ) ∩ Ioo c d) :=
            volume_image_le_of_lipschitzOnWith (hψ₁_lip.mono inter_subset_right)
        _ ≤ (K₁ : ℝ≥0∞) * volume (Icc (z - δ) (z + δ)) :=
            mul_le_mul_right (measure_mono inter_subset_left) _
        _ = (K₁ : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
            rw [Real.volume_Icc]
            congr 2; ring
        _ = 2 * (K₁ : ℝ≥0∞) * ENNReal.ofReal δ := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
            ring
    have hbound_out : ∫⁻ z in Ioo c d, (∫⁻ x in Ioo a b, ker (x, z)) ∂ν ≤
        ∫⁻ _ in Ioo c d, (2 * (K₁ : ℝ≥0∞) * ENNReal.ofReal δ) ∂ν :=
      setLIntegral_mono_ae' (μ := ν) measurableSet_Ioo (Eventually.of_forall hslice_le)
    refine hbound_out.trans_eq ?_
    rw [setLIntegral_const, hν_Ioo]
  have hfin_rhs : (2 * (K₁ : ℝ≥0∞) * ENNReal.ofReal δ *
      TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g) < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top)
        ENNReal.ofReal_lt_top)
      hg.totalVariationOn_lt_top
  have hint_sub : IntegrableOn (fun x ↦ g (φ₁ x) - g (φ₂ x)) (Ioo a b) volume :=
    ⟨hasm₁.sub hasm₂, hlin.trans_lt hfin_rhs⟩
  refine ⟨hint_sub.abs, ?_⟩
  have heq_norm : ∫ x in Ioo a b, |g (φ₁ x) - g (φ₂ x)| = ∫ x in Ioo a b, ‖g (φ₁ x) - g (φ₂ x)‖ :=
    rfl
  rw [heq_norm]
  have hof : ENNReal.ofReal (∫ x in Ioo a b, ‖g (φ₁ x) - g (φ₂ x)‖) ≤
      ENNReal.ofReal (2 * (K₁ : ℝ) *
        (TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g).toReal * δ) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm hint_sub]
    have htv : TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g =
        ENNReal.ofReal (TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g).toReal :=
      (ENNReal.ofReal_toReal hg.totalVariationOn_lt_top.ne).symm
    have hK₁_nn : (0 : ℝ) ≤ K₁ := NNReal.coe_nonneg K₁
    have hmul : ENNReal.ofReal (2 * (K₁ : ℝ) *
          (TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g).toReal * δ) =
        2 * (K₁ : ℝ≥0∞) * ENNReal.ofReal δ *
          TauCeti.totalVariationOn volume ⟨Ioo c d, isOpen_Ioo⟩ g := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hK₁_nn) ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (mul_nonneg zero_le_two hK₁_nn),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ← htv]
      ring
    exact hlin.trans_eq hmul.symm
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (NNReal.coe_nonneg K₁))
      ENNReal.toReal_nonneg) hδ)).mp hof
/-! ### 6. Nonlinear Invariance and Sharpness Witnesses -/

private lemma indicator_half_memBV_and_totalVariation :
    TauCeti.MemBV volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (Set.indicator (Ici (1 / 2 : ℝ)) 1) ∧
    TauCeti.totalVariationOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (Set.indicator (Ici (1 / 2 : ℝ)) 1) = 1 := by
  let u : ℝ → ℝ := Set.indicator (Ici (1 / 2 : ℝ)) 1
  have hu_le : eVariationOn u Set.univ ≤ 1 := by
    have hmono : Monotone u := fun x y hxy ↦ by
      simp only [u, Set.indicator_apply, Set.mem_Ici, Pi.one_apply]; split_ifs <;> linarith
    rw [eVariationOn]; refine iSup_le fun ⟨n, v, hv, _⟩ ↦ ?_
    have hbound : ∑ i ∈ Finset.range n, edist (u (v (i + 1))) (u (v i)) =
        edist (u (v n)) (u (v 0)) := by
      induction n with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have h0m := hmono (hv (Nat.zero_le m))
          have hmm1 := hmono (hv (Nat.le_succ m))
          rw [edist_dist, Real.dist_eq, edist_dist, Real.dist_eq, edist_dist, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr h0m), abs_of_nonneg (sub_nonneg.mpr hmm1),
            abs_of_nonneg (sub_nonneg.mpr (h0m.trans hmm1)),
            ← ENNReal.ofReal_add (sub_nonneg.mpr h0m) (sub_nonneg.mpr hmm1)]
          congr 1; ring
    rw [hbound, edist_dist, Real.dist_eq]
    have h0le1 : |u (v n) - u (v 0)| ≤ 1 := by
      simp only [u, Set.indicator_apply, Set.mem_Ici, Pi.one_apply]; split_ifs <;> norm_num
    exact (ENNReal.ofReal_le_ofReal h0le1).trans_eq ENNReal.ofReal_one
  have hu_rc : u.rightLim = u := by
    ext x
    have hc : ContinuousWithinAt u (Ici x) x := by
      by_cases hx : (1 / 2 : ℝ) ≤ x
      · exact (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (1 : ℝ)) (Ici x) x).congr
          (fun y hy ↦ by dsimp only [u]; rw [Set.indicator_of_mem (hx.trans hy), Pi.one_apply])
          (by dsimp only [u]; rw [Set.indicator_of_mem hx, Pi.one_apply])
      · exact ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr
          (Filter.eventually_of_mem (Iio_mem_nhds (lt_of_not_ge hx)) fun y hy ↦ by
            dsimp only [u]; rw [Set.indicator_of_notMem (not_le.mpr hy)])).continuousWithinAt
    exact rightLim_eq_of_tendsto (h := nhdsGT_neBot_of_exists_gt ⟨x + 1, lt_add_one x⟩)
      (hc.mono Ioi_subset_Ici_self).tendsto
  have hu_var : TauCeti.totalVariationOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ u = 1 := by
    have hu_bv : BoundedVariationOn u Set.univ := ne_top_of_le_ne_top ENNReal.one_ne_top hu_le
    rw [hu_bv.totalVariationOn_Ioo_eq_eVariationOn_rightLim, hu_rc]
    refine le_antisymm ((eVariationOn.mono u (subset_univ _)).trans hu_le) ?_
    have hpair := eVariationOn.edist_le u (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
      (show (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    have hu14 : u (1 / 4 : ℝ) = 0 :=
      Set.indicator_of_notMem (Set.mem_Ici.not.mpr (by norm_num)) _
    have hu34 : u (3 / 4 : ℝ) = 1 :=
      (Set.indicator_of_mem (Set.mem_Ici.mpr (by norm_num)) _).trans (Pi.one_apply _)
    rw [edist_dist, Real.dist_eq, hu14, hu34, zero_sub, abs_neg, abs_one,
      ENNReal.ofReal_one] at hpair
    exact hpair
  refine ⟨?_, hu_var⟩
  rw [TauCeti.memBV_iff, hu_var]
  exact ⟨(integrableOn_const (C := (1 : ℝ)) (by norm_num : volume (Ioo (0 : ℝ) 1) ≠ ⊤)).mono'
    (Measurable.indicator measurable_const measurableSet_Ici).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by
      simp only [Real.norm_eq_abs, Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
      split_ifs <;> norm_num), ENNReal.one_lt_top⟩

/-- **Nonlinear bi-Lipschitz homeomorphism invariance witness**: the quadratic diffeomorphism
`φ(x) = (x + x ^ 2) / 2` maps `(0, 1)` bi-Lipschitz homeomorphically onto `(0, 1)` and preserves
`TauCeti.totalVariationOn` of `1_{[1/2, 1)}` (`1 = 1`). -/
theorem exists_totalVariationOn_sq_homeomorph_witness :
    ∃ (u φ ψ : ℝ → ℝ),
      BijOn φ (Ioo (0 : ℝ) 1) (Ioo 0 1) ∧
      LeftInvOn ψ φ (Ioo 0 1) ∧
      RightInvOn ψ φ (Ioo 0 1) ∧
      LipschitzOnWith (3 / 2) φ (Ioo 0 1) ∧
      LipschitzOnWith 2 ψ (Ioo 0 1) ∧
      TauCeti.MemBV volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ u ∧
      TauCeti.totalVariationOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (u ∘ φ) =
        TauCeti.totalVariationOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ u ∧
      TauCeti.totalVariationOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ u = 1 := by
  let u : ℝ → ℝ := Set.indicator (Ici (1 / 2 : ℝ)) 1
  let φ : ℝ → ℝ := fun x ↦ (x + x ^ 2) / 2
  let ψ : ℝ → ℝ := fun y ↦ (Real.sqrt (1 + 8 * y) - 1) / 2
  have hφ_maps : MapsTo φ (Ioo 0 1) (Ioo 0 1) := fun x hx ↦
    ⟨by dsimp only [φ]; nlinarith [hx.1], by dsimp only [φ]; nlinarith [hx.1, hx.2]⟩
  have hψ_maps : MapsTo ψ (Ioo 0 1) (Ioo 0 1) := fun y hy ↦ by
    have hlt1 : 1 < Real.sqrt (1 + 8 * y) := by rw [Real.lt_sqrt zero_le_one]; linarith [hy.1]
    have hlt3 : Real.sqrt (1 + 8 * y) < 3 := by rw [Real.sqrt_lt' (by positivity)]; linarith [hy.2]
    dsimp only [ψ]; exact ⟨by linarith, by linarith⟩
  have hleft : LeftInvOn ψ φ (Ioo 0 1) := fun x hx ↦ by
    have hsq : 1 + 8 * ((x + x ^ 2) / 2) = (1 + 2 * x) ^ 2 := by ring
    simp only [ψ, φ, hsq, Real.sqrt_sq (by linarith [hx.1] : 0 ≤ 1 + 2 * x)]; ring
  have hright : RightInvOn ψ φ (Ioo 0 1) := fun y hy ↦ by
    simp only [φ, ψ]; nlinarith [Real.sq_sqrt (by linarith [hy.1] : 0 ≤ 1 + 8 * y)]
  have hφ_lip : LipschitzOnWith (3 / 2) φ (Ioo 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp only [φ, Real.dist_eq, NNReal.coe_div, NNReal.coe_ofNat]
    rw [show (x + x ^ 2) / 2 - (y + y ^ 2) / 2 = ((1 + x + y) / 2) * (x - y) by ring, abs_mul]
    have hbd : |(1 + x + y) / 2| ≤ 3 / 2 := by
      rw [abs_of_nonneg (by linarith [hx.1, hy.1])]; linarith [hx.2, hy.2]
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  have hψ_lip : LipschitzOnWith 2 ψ (Ioo 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    simp only [ψ, Real.dist_eq, NNReal.coe_ofNat]
    have h1 : 1 < Real.sqrt (1 + 8 * y₁) := by rw [Real.lt_sqrt zero_le_one]; linarith [hy₁.1]
    have h2 : 1 < Real.sqrt (1 + 8 * y₂) := by rw [Real.lt_sqrt zero_le_one]; linarith [hy₂.1]
    have hdiff_sq : (Real.sqrt (1 + 8 * y₁) - Real.sqrt (1 + 8 * y₂)) *
        (Real.sqrt (1 + 8 * y₁) + Real.sqrt (1 + 8 * y₂)) = 8 * (y₁ - y₂) := by
      nlinarith [Real.sq_sqrt (by linarith [hy₁.1] : 0 ≤ 1 + 8 * y₁),
        Real.sq_sqrt (by linarith [hy₂.1] : 0 ≤ 1 + 8 * y₂)]
    have hrat : (Real.sqrt (1 + 8 * y₁) - 1) / 2 - (Real.sqrt (1 + 8 * y₂) - 1) / 2 =
        4 * (y₁ - y₂) / (Real.sqrt (1 + 8 * y₁) + Real.sqrt (1 + 8 * y₂)) := by
      field_simp [show Real.sqrt (1 + 8 * y₁) + Real.sqrt (1 + 8 * y₂) ≠ 0 by linarith]
      linarith [hdiff_sq]
    rw [hrat, abs_div,
      abs_of_pos (by linarith : 0 < Real.sqrt (1 + 8 * y₁) + Real.sqrt (1 + 8 * y₂)),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (y₁ - y₂)]
  obtain ⟨hmem_u, hu_var⟩ := indicator_half_memBV_and_totalVariation
  have hcomp_int : IntegrableOn (u ∘ φ) (Ioo 0 1) volume :=
    integrableOn_comp_Ioo_of_lipschitzOnWith hφ_lip.continuousOn hφ_maps hψ_maps
      hleft hright hψ_lip hmem_u.integrableOn
  have hvar_eq := totalVariationOn_comp_Ioo_eq_of_lipschitzOnWith hφ_lip hψ_lip
    hφ_maps hψ_maps hleft hright hmem_u.integrableOn.locallyIntegrableOn
    hcomp_int.locallyIntegrableOn
  exact ⟨u, φ, ψ, ⟨hφ_maps, hleft.injOn, fun y hy ↦ ⟨ψ y, hψ_maps hy, hright hy⟩⟩,
    hleft, hright, hφ_lip, hψ_lip, hmem_u, hvar_eq, hu_var⟩

/-- **Sharpness of the inverse-Jacobian factor `‖∇(φ₁⁻¹)‖_{L∞}`**: there exist `g ∈ BV(0, 1)`,
bi-Lipschitz increasing homeomorphisms `φ₁, φ₂` on `(0, 1)` with `|Dg|(0, 1) = 1`,
`‖φ₁ - φ₂‖_{L∞} ≤ δ = 1/200`, and `‖∇ φ₁‖_{L∞} ≤ 10`, such that
`∫_{(0,1)} |g(φ₁ x) - g(φ₂ x)| ≥ 9 / 20 > 1 / 20 = 10 * |Dg|(0,1) * δ`, showing `‖∇(φ₁⁻¹)‖_{L∞}`
cannot be replaced by `‖∇ φ₁‖_{L∞}`. -/
theorem exists_comp_sub_comp_sharpness_witness :
    ∃ (g φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ),
      TauCeti.MemBV volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g ∧
      (TauCeti.totalVariationOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g).toReal = 1 ∧
      StrictMonoOn φ₁ (Ioo (0 : ℝ) 1) ∧ ContinuousOn φ₁ (Ioo (0 : ℝ) 1) ∧
      BijOn φ₁ (Ioo (0 : ℝ) 1) (Ioo 0 1) ∧ LeftInvOn ψ₁ φ₁ (Ioo 0 1) ∧
      RightInvOn ψ₁ φ₁ (Ioo 0 1) ∧ LipschitzOnWith 10 φ₁ (Ioo (0 : ℝ) 1) ∧
      LipschitzOnWith 180 ψ₁ (Ioo (0 : ℝ) 1) ∧
      StrictMonoOn φ₂ (Ioo (0 : ℝ) 1) ∧ ContinuousOn φ₂ (Ioo (0 : ℝ) 1) ∧
      BijOn φ₂ (Ioo (0 : ℝ) 1) (Ioo 0 1) ∧ LeftInvOn ψ₂ φ₂ (Ioo 0 1) ∧
      RightInvOn ψ₂ φ₂ (Ioo 0 1) ∧ LipschitzOnWith 180 ψ₂ (Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, |φ₁ x - φ₂ x| ≤ (1 / 200 : ℝ)) ∧
      (9 / 20 : ℝ) ≤ ∫ x in Ioo (0 : ℝ) 1, |g (φ₁ x) - g (φ₂ x)| ∧
      10 * (TauCeti.totalVariationOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g).toReal *
        (1 / 200 : ℝ) < (9 / 20 : ℝ) := by
  classical
  let g : ℝ → ℝ := Set.indicator (Ici (1 / 2 : ℝ)) 1
  let φ₁ : ℝ → ℝ := fun x ↦
    if x ≤ 1 / 20 then (199 / 20 : ℝ) * x
    else if x ≤ 19 / 20 then (199 / 400 : ℝ) + (1 / 180 : ℝ) * (x - 1 / 20)
    else (201 / 400 : ℝ) + (199 / 20 : ℝ) * (x - 19 / 20)
  let bump : ℝ → ℝ := fun x ↦
    if x ≤ 1 / 20 then (1 / 10 : ℝ) * x
    else if x ≤ 19 / 20 then (1 / 200 : ℝ)
    else (1 / 200 : ℝ) - (1 / 10 : ℝ) * (x - 19 / 20)
  let φ₂ : ℝ → ℝ := fun x ↦ φ₁ x + bump x
  have hlow₁ : ∀ x y : ℝ, x ≤ y → (1 / 180 : ℝ) * (y - x) ≤ φ₁ y - φ₁ x := fun x y _ ↦ by
    dsimp [φ₁]; split_ifs <;> linarith
  have hup₁ : ∀ x y : ℝ, x ≤ y → φ₁ y - φ₁ x ≤ 10 * (y - x) := fun x y _ ↦ by
    dsimp [φ₁]; split_ifs <;> linarith
  have hφ₂_eq : ∀ x : ℝ, φ₂ x =
      if x ≤ 1 / 20 then (201 / 20 : ℝ) * x
      else if x ≤ 19 / 20 then (201 / 400 : ℝ) + (1 / 180 : ℝ) * (x - 1 / 20)
      else (203 / 400 : ℝ) + (197 / 20 : ℝ) * (x - 19 / 20) := fun x ↦ by
    simp only [φ₂, φ₁, bump]; split_ifs <;> ring
  have hlow₂ : ∀ x y : ℝ, x ≤ y → (1 / 180 : ℝ) * (y - x) ≤ φ₂ y - φ₂ x := fun x y _ ↦ by
    rw [hφ₂_eq, hφ₂_eq]; split_ifs <;> linarith
  have hup₂ : ∀ x y : ℝ, x ≤ y → φ₂ y - φ₂ x ≤ 11 * (y - x) := fun x y _ ↦ by
    rw [hφ₂_eq, hφ₂_eq]; split_ifs <;> linarith
  have hmono₁ : StrictMonoOn φ₁ (Ioo 0 1) := fun x _ y _ hxy ↦ by linarith [hlow₁ x y hxy.le]
  have hmono₂ : StrictMonoOn φ₂ (Ioo 0 1) := fun x _ y _ hxy ↦ by linarith [hlow₂ x y hxy.le]
  have hlip_of : ∀ (f : ℝ → ℝ) (K : ℝ≥0), (∀ x y, x ≤ y → 0 ≤ f y - f x) →
      (∀ x y, x ≤ y → f y - f x ≤ (K : ℝ) * (y - x)) → LipschitzOnWith K f (Icc 0 1) :=
    fun f K hnn hup ↦ LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total x y with h | h
      · rw [abs_sub_comm (f x), abs_sub_comm x y, abs_of_nonneg (hnn x y h),
          abs_of_nonneg (sub_nonneg.mpr h)]; exact hup x y h
      · rw [abs_of_nonneg (hnn y x h), abs_of_nonneg (sub_nonneg.mpr h)]; exact hup y x h
  have hlip₁_Icc : LipschitzOnWith 10 φ₁ (Icc 0 1) :=
    hlip_of φ₁ 10 (fun x y h ↦ by linarith [hlow₁ x y h]) hup₁
  have hlip₂_Icc : LipschitzOnWith 11 φ₂ (Icc 0 1) :=
    hlip_of φ₂ 11 (fun x y h ↦ by linarith [hlow₂ x y h]) hup₂
  have hinv_of : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc 0 1) → StrictMonoOn f (Icc 0 1) →
      f 0 = 0 → f 1 = 1 → (∀ x y, x ≤ y → (1 / 180 : ℝ) * (y - x) ≤ f y - f x) →
      BijOn f (Ioo 0 1) (Ioo 0 1) ∧ ∃ ψ : ℝ → ℝ, LeftInvOn ψ f (Ioo 0 1) ∧
        RightInvOn ψ f (Ioo 0 1) ∧ LipschitzOnWith 180 ψ (Ioo 0 1) := by
    intro f hfc hfm hf0 hf1 hfl
    have hi : f '' Ioo 0 1 = Ioo 0 1 := by
      simpa only [hf0, hf1] using hfc.image_Ioo_of_strictMonoOn zero_le_one hfm
    have hbij : BijOn f (Ioo 0 1) (Ioo 0 1) :=
      ⟨fun _ hx ↦ hi ▸ mem_image_of_mem f hx,
        hfm.injOn.mono Ioo_subset_Icc_self, fun _ hy ↦ hi.symm ▸ hy⟩
    let ψ : ℝ → ℝ := Function.invFunOn f (Ioo 0 1)
    have hright : RightInvOn ψ f (Ioo 0 1) :=
      fun _ hy ↦ Function.invFunOn_eq (show _ ∈ f '' Ioo 0 1 from hi.symm ▸ hy)
    have hψ_lip : LipschitzOnWith 180 ψ (Ioo 0 1) :=
      LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
        rcases le_total (ψ y₁) (ψ y₂) with h | h
        · have hm := hfl (ψ y₁) (ψ y₂) h; rw [hright hy₁, hright hy₂] at hm
          rw [abs_sub_comm (ψ y₁), abs_sub_comm y₁ y₂, abs_of_nonneg (sub_nonneg.mpr h),
            abs_of_nonneg (by linarith)]; linarith
        · have hm := hfl (ψ y₂) (ψ y₁) h; rw [hright hy₁, hright hy₂] at hm
          rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by linarith)]; linarith
    exact ⟨hbij, ψ, hbij.injOn.leftInvOn_invFunOn, hright, hψ_lip⟩
  obtain ⟨hbij₁, ψ₁, hleft₁, hright₁, hψ₁_lip⟩ := hinv_of φ₁ hlip₁_Icc.continuousOn
    (fun x _ y _ h ↦ by linarith [hlow₁ x y h.le]) (by norm_num [φ₁]) (by norm_num [φ₁]) hlow₁
  obtain ⟨hbij₂, ψ₂, hleft₂, hright₂, hψ₂_lip⟩ := hinv_of φ₂ hlip₂_Icc.continuousOn
    (fun x _ y _ h ↦ by linarith [hlow₂ x y h.le])
    (by simp [φ₂, φ₁, bump]) (by norm_num [φ₂, φ₁, bump]) hlow₂
  have hclose : ∀ x ∈ Ioo (0 : ℝ) 1, |φ₁ x - φ₂ x| ≤ (1 / 200 : ℝ) := fun x hx ↦ by
    simp only [φ₂, sub_add_cancel_left, abs_neg, bump]
    split_ifs <;> [rw [abs_of_nonneg (by linarith [hx.1])]; norm_num;
      rw [abs_of_nonneg (by linarith [hx.2])]] <;> linarith
  have hsub_eq_one : ∀ x ∈ Ioo (1 / 20 : ℝ) (1 / 2 : ℝ), |g (φ₁ x) - g (φ₂ x)| = 1 := fun x hx ↦ by
    have h1 : φ₁ x < 1 / 2 := by
      simp only [φ₁, show ¬(x ≤ 1 / 20) by linarith [hx.1], ↓reduceIte,
        show x ≤ 19 / 20 by linarith [hx.2]]; linarith [hx.2]
    have h2 : 1 / 2 ≤ φ₂ x := by
      simp only [φ₂, φ₁, bump, show ¬(x ≤ 1 / 20) by linarith [hx.1], ↓reduceIte,
        show x ≤ 19 / 20 by linarith [hx.2]]; linarith [hx.1]
    dsimp only [g]
    rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr (not_le.mpr h1)),
      Set.indicator_of_mem (Set.mem_Ici.mpr h2), Pi.one_apply]; norm_num
  have hint_fn : IntegrableOn (fun x ↦ |g (φ₁ x) - g (φ₂ x)|) (Ioo 0 1) volume := by
    have hmeas_g : Measurable g := Measurable.indicator measurable_const measurableSet_Ici
    have hmeas₁ : Measurable φ₁ := by
      refine Measurable.ite measurableSet_Iic (measurable_const.mul measurable_id)
        (Measurable.ite measurableSet_Iic ?_ ?_) <;> fun_prop
    have hmeas₂ : Measurable φ₂ := hmeas₁.add (by
      refine Measurable.ite measurableSet_Iic (measurable_const.mul measurable_id)
        (Measurable.ite measurableSet_Iic measurable_const ?_); fun_prop)
    exact (integrableOn_const (C := (1 : ℝ)) (by norm_num : volume (Ioo (0 : ℝ) 1) ≠ ⊤)).mono'
      ((hmeas_g.comp hmeas₁).sub (hmeas_g.comp hmeas₂)).norm.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        dsimp only [g]; simp only [Real.norm_eq_abs, Set.indicator_apply, Set.mem_Ici, Pi.one_apply]
        split_ifs <;> norm_num)
  have hint_lo : (9 / 20 : ℝ) ≤ ∫ x in Ioo (0 : ℝ) 1, |g (φ₁ x) - g (φ₂ x)| := by
    have hm1 := setIntegral_mono_set hint_fn (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun x (hx : x ∈ Ioo (1 / 20 : ℝ) (1 / 2)) ↦
        (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x ∈ Ioo (0 : ℝ) 1))
    have hm2 : ∫ _ in Ioo (1 / 20 : ℝ) (1 / 2), (1 : ℝ) = 9 / 20 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num)]; norm_num
    rwa [setIntegral_congr_fun measurableSet_Ioo hsub_eq_one, hm2] at hm1
  obtain ⟨hmem_g, hgtv_eq⟩ := indicator_half_memBV_and_totalVariation
  have hgtv : (TauCeti.totalVariationOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g).toReal = 1 := by
    rw [show g = Set.indicator (Ici (1 / 2 : ℝ)) 1 from rfl, hgtv_eq]; norm_num
  exact ⟨g, φ₁, ψ₁, φ₂, ψ₂, hmem_g, hgtv, hmono₁, hlip₁_Icc.continuousOn.mono Ioo_subset_Icc_self,
    hbij₁, hleft₁, hright₁, hlip₁_Icc.mono Ioo_subset_Icc_self, hψ₁_lip, hmono₂,
    hlip₂_Icc.continuousOn.mono Ioo_subset_Icc_self, hbij₂, hleft₂, hright₂, hψ₂_lip, hclose,
    hint_lo, by linarith⟩
end BoundedVariation
end
