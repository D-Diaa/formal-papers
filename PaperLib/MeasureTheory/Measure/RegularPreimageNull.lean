/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Analysis.Calculus.QuantitativeSard.Federer
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Measure Zero for Regular Preimages of `C¹` Maps

This module establishes Hausdorff, additive Haar, and canonical Lebesgue volume nullity for
regular level sets and regular preimage subsets of `C¹` maps `G : E → F` between
finite-dimensional real normed and inner product spaces.

At any regular point `a ∈ S` where `G` takes constant value `c`, is locally `C¹`, and has
surjective differential `fderiv ℝ G a`, the complemented-kernel implicit function theorem produces
a local `C¹` slice chart flattening `G ⁻¹' {c}` onto `ker (fderiv ℝ G a)`. By rank-nullity,
`finrank ℝ (ker (fderiv ℝ G a)) = finrank ℝ E - finrank ℝ F`, so Federer's image-dimension
bound (`MeasureTheory.hausdorffMeasure_image_eq_zero_of_finrank_lt`) implies `μH[s] S = 0` for
every `s > finrank ℝ E - finrank ℝ F`. When `1 ≤ finrank ℝ F`, comparing any additive Haar
measure `μ` (in particular canonical `volume` on a finite-dimensional real inner product space)
with `μH[finrank ℝ E]` on compact balls yields `μ S = 0`.

## Main results

* **Hausdorff nullity of regular preimages**:
  * `MeasureTheory.hausdorffMeasure_eq_zero_of_const_on_surjective_fderiv`
  * `MeasureTheory.hausdorffMeasure_regularPreimageOn_eq_zero`
  * `MeasureTheory.hausdorffMeasure_regularZeroSetOn_eq_zero`
  * `MeasureTheory.hausdorffMeasure_regularPreimage_eq_zero`
  * `MeasureTheory.hausdorffMeasure_regularZeroSet_eq_zero`
* **Additive Haar nullity of regular preimages** (`1 ≤ finrank ℝ F`):
  * `MeasureTheory.addHaar_eq_zero_of_const_on_surjective_fderiv`
  * `MeasureTheory.addHaar_regularPreimageOn_eq_zero`
  * `MeasureTheory.addHaar_regularZeroSetOn_eq_zero`
  * `MeasureTheory.addHaar_regularPreimage_eq_zero`
  * `MeasureTheory.addHaar_regularZeroSet_eq_zero`
* **Canonical Lebesgue `volume` specializations**:
  * `MeasureTheory.volume_eq_zero_of_const_on_surjective_fderiv`
  * `MeasureTheory.volume_regularPreimageOn_eq_zero`
  * `MeasureTheory.volume_regularZeroSetOn_eq_zero`
  * `MeasureTheory.volume_regularPreimage_eq_zero`
  * `MeasureTheory.volume_regularZeroSet_eq_zero`
* **Examples and sharpness**:
  * `MeasureTheory.volume_sphere_eq_zero_via_regularZeroSet`
  * `MeasureTheory.hausdorffMeasure_parabola_eq_zero`
  * `MeasureTheory.not_volume_regularZeroSet_eq_zero_finrank_zero`
  * `MeasureTheory.not_volume_zeroSet_eq_zero_of_not_surjective`

## References

* H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996,
  DOI `10.1007/978-3-642-62010-2`.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge University Press,
  1995, DOI `10.1017/cbo9780511623813`, ISBN `0-521-46576-1`.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, CRC Press, 2015, DOI `10.1201/b18333`.

## Tags

Hausdorff measure, Haar measure, Lebesgue measure, regular preimage, level set, implicit function
theorem, submersion
-/

public section

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Metric Module Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace MeasureTheory

/-! ### Local regular slice chart and Hausdorff nullity -/

section Hausdorff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private lemma exists_nhds_hausdorffMeasure_eq_zero_at_regular
    {G : E → F} {c : F} {a : E} (hGa : ContDiffAt ℝ 1 G a)
    (hsurj : Surjective (fderiv ℝ G a)) {s : ℝ}
    (hs : (finrank ℝ E : ℝ) - (finrank ℝ F : ℝ) < s) :
    ∃ W : Set E, IsOpen W ∧ a ∈ W ∧ μH[s] (W ∩ G ⁻¹' {c}) = 0 := by
  -- Step 1: Construct a local `C¹` slice chart flattening `G ⁻¹' {c}` onto `ker (fderiv ℝ G a)`.
  have hGc : ContDiffAt ℝ 1 (fun x ↦ G x - c) a := hGa.sub contDiffAt_const
  obtain ⟨u, hu_nhds, hu_cd⟩ := hGc.contDiffOn (m := (1 : ℕ∞)) le_rfl (by simp)
  let U : Set E := interior u
  have hU_open : IsOpen U := isOpen_interior
  have haU : a ∈ U := mem_interior_iff_mem_nhds.2 hu_nhds
  have hU_at : ∀ z ∈ U, ContDiffAt ℝ (1 : ℕ∞ω) (fun x ↦ G x - c) z := fun z hz ↦
    ((hu_cd.mono interior_subset).contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)
  have hstrict : HasStrictFDerivAt (fun x ↦ G x - c) (fderiv ℝ G a) a := by
    have h1 := hGa.hasStrictFDerivAt_fderiv one_ne_zero
    simpa only [sub_zero] using h1.sub_const c
  have hrange : (fderiv ℝ G a).range = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hker : (fderiv ℝ G a).ker.ClosedComplemented :=
    (fderiv ℝ G a).ker_closedComplemented_of_finiteDimensional_range
  obtain ⟨e, hae, -, -, he_symm, he_slice⟩ :=
    hstrict.exists_isSliceChart_preimage_zero (n := (1 : ℕ∞ω)) hrange hker hU_open haU hU_at
  -- Step 2: Bound the Hausdorff measure of the slice image by rank-nullity and Federer's theorem.
  let K := (fderiv ℝ G a).ker
  let V : Set K := K.subtypeL ⁻¹' e.target
  have hV_open : IsOpen V := e.open_target.preimage K.subtypeL.continuous
  have hcomp_cd : ContDiffOn ℝ 1 (e.symm ∘ K.subtypeL) V := fun k hk ↦ by
    have hek : ContDiffAt ℝ (1 : ℕ∞ω) e.symm (K.subtypeL k) := he_symm (K.subtypeL k) hk
    exact ((hek.of_le (by simp)).comp k K.subtypeL.contDiff.contDiffAt).contDiffWithinAt
  have hrank : finrank ℝ K + finrank ℝ F = finrank ℝ E := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ G a).toLinearMap
    have hr : finrank ℝ (LinearMap.range (fderiv ℝ G a).toLinearMap) = finrank ℝ F := by
      rw [hrange, finrank_top]
    rw [hr] at hrn
    change finrank ℝ F + finrank ℝ K = finrank ℝ E at hrn
    omega
  have hK_lt : (finrank ℝ K : ℝ) < s := by
    have hrank_real : (finrank ℝ K : ℝ) + (finrank ℝ F : ℝ) = (finrank ℝ E : ℝ) := by
      exact_mod_cast hrank
    linarith
  have himg_zero : μH[s] ((e.symm ∘ K.subtypeL) '' V) = 0 :=
    hausdorffMeasure_image_eq_zero_of_finrank_lt hV_open hcomp_cd hK_lt
  -- Step 3: Cover `e.source ∩ G ⁻¹' {c}` by the `C¹` image `(e.symm ∘ K.subtypeL) '' V`.
  have hsub : e.source ∩ G ⁻¹' {c} ⊆ (e.symm ∘ K.subtypeL) '' V := by
    rintro x ⟨hx_src, hx_pre⟩
    have hx0 : x ∈ (fun y ↦ G y - c) ⁻¹' {0} := sub_eq_zero.2 hx_pre
    have hex_ker : e x ∈ (K : Set E) := (TauCeti.isSliceChart_iff.1 he_slice x hx_src).1 hx0
    refine ⟨⟨e x, hex_ker⟩, ?_, e.left_inv hx_src⟩
    change K.subtypeL ⟨e x, hex_ker⟩ ∈ e.target
    exact e.map_source hx_src
  exact ⟨e.source, e.open_source, hae, measure_mono_null hsub himg_zero⟩

/-- **Hausdorff measure zero for a constant regular subset**: if a `C¹`-at-`S` map `G : E → F`
between finite-dimensional real normed spaces takes a constant value `c` on `S` and has
surjective derivative at every point of `S`, then `μH[s] S = 0` for every
`s > finrank ℝ E - finrank ℝ F`. -/
theorem hausdorffMeasure_eq_zero_of_const_on_surjective_fderiv
    {G : E → F} {c : F} {S : Set E} (hGc : ∀ x ∈ S, G x = c)
    (hG : ∀ x ∈ S, ContDiffAt ℝ 1 G x) (hsurj : ∀ x ∈ S, Surjective (fderiv ℝ G x))
    {s : ℝ} (hs : (finrank ℝ E : ℝ) - (finrank ℝ F : ℝ) < s) :
    μH[s] S = 0 := by
  refine measure_null_of_locally_null S fun a ha ↦ ?_
  obtain ⟨W, hW_open, haW, hW_zero⟩ :=
    exists_nhds_hausdorffMeasure_eq_zero_at_regular (hG a ha) (hsurj a ha) hs
  have hsub : S ∩ W ⊆ W ∩ G ⁻¹' {c} := fun x hx ↦ ⟨hx.2, hGc x hx.1⟩
  exact ⟨S ∩ W, inter_mem_nhdsWithin S (hW_open.mem_nhds haW), measure_mono_null hsub hW_zero⟩

/-- **Hausdorff measure zero for a regular preimage on an open set**: if `G : E → F` is `C¹` on
an open set `U` and `fderiv ℝ G x` is surjective at every `x ∈ U ∩ G ⁻¹' {c}`, then
`μH[s] {x ∈ U | G x = c} = 0` for every `s > finrank ℝ E - finrank ℝ F`. -/
theorem hausdorffMeasure_regularPreimageOn_eq_zero
    {U : Set E} (hU : IsOpen U) {G : E → F} (hG : ContDiffOn ℝ 1 G U) {c : F}
    (hsurj : ∀ x ∈ U, G x = c → Surjective (fderiv ℝ G x))
    {s : ℝ} (hs : (finrank ℝ E : ℝ) - (finrank ℝ F : ℝ) < s) :
    μH[s] {x ∈ U | G x = c} = 0 :=
  hausdorffMeasure_eq_zero_of_const_on_surjective_fderiv
    (S := {x ∈ U | G x = c}) (fun _ hx ↦ hx.2)
    (fun _ hx ↦ hG.contDiffAt (hU.mem_nhds hx.1))
    (fun x hx ↦ hsurj x hx.1 hx.2) hs

/-- **Hausdorff measure zero for a regular zero set on an open set**. -/
theorem hausdorffMeasure_regularZeroSetOn_eq_zero
    {U : Set E} (hU : IsOpen U) {G : E → F} (hG : ContDiffOn ℝ 1 G U)
    (hsurj : ∀ x ∈ U, G x = 0 → Surjective (fderiv ℝ G x))
    {s : ℝ} (hs : (finrank ℝ E : ℝ) - (finrank ℝ F : ℝ) < s) :
    μH[s] {x ∈ U | G x = 0} = 0 :=
  hausdorffMeasure_regularPreimageOn_eq_zero hU hG hsurj hs

/-- **Hausdorff measure zero for a global regular preimage** `G ⁻¹' {c}` when `G : E → F` is
`C¹` and `c` is a regular value of `G`. -/
theorem hausdorffMeasure_regularPreimage_eq_zero
    {G : E → F} (hG : ContDiff ℝ 1 G) {c : F}
    (hsurj : ∀ x ∈ G ⁻¹' {c}, Surjective (fderiv ℝ G x))
    {s : ℝ} (hs : (finrank ℝ E : ℝ) - (finrank ℝ F : ℝ) < s) :
    μH[s] (G ⁻¹' {c}) = 0 := by
  have hpre : G ⁻¹' {c} = {x ∈ (univ : Set E) | G x = c} := by ext x; simp
  rw [hpre]
  exact hausdorffMeasure_regularPreimageOn_eq_zero isOpen_univ hG.contDiffOn
    (fun _ _ hx ↦ hsurj _ hx) hs

/-- **Hausdorff measure zero for a global regular zero set** `G ⁻¹' {0}` when `G : E → F` is
`C¹` and `0` is a regular value of `G`. -/
theorem hausdorffMeasure_regularZeroSet_eq_zero
    {G : E → F} (hG : ContDiff ℝ 1 G)
    (hsurj : ∀ x ∈ G ⁻¹' {0}, Surjective (fderiv ℝ G x))
    {s : ℝ} (hs : (finrank ℝ E : ℝ) - (finrank ℝ F : ℝ) < s) :
    μH[s] (G ⁻¹' {0}) = 0 :=
  hausdorffMeasure_regularPreimage_eq_zero hG hsurj hs

end Hausdorff

/-! ### Additive Haar nullity -/

section AddHaar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Additive Haar measure zero for a constant regular subset**: if `1 ≤ finrank ℝ F`, `G` takes
constant value `c` on `S`, is `C¹` at each `x ∈ S`, and has surjective derivative at each `x ∈ S`,
then `μ S = 0` for every additive Haar measure `μ` on `E`. -/
theorem addHaar_eq_zero_of_const_on_surjective_fderiv
    (μ : Measure E) [μ.IsAddHaarMeasure] (hF : 1 ≤ finrank ℝ F)
    {G : E → F} {c : F} {S : Set E} (hGc : ∀ x ∈ S, G x = c)
    (hG : ∀ x ∈ S, ContDiffAt ℝ 1 G x) (hsurj : ∀ x ∈ S, Surjective (fderiv ℝ G x)) :
    μ S = 0 := by
  have hs : (finrank ℝ E : ℝ) - (finrank ℝ F : ℝ) < (finrank ℝ E : ℝ) := by
    have hFpos : (0 : ℝ) < (finrank ℝ F : ℝ) := Nat.cast_pos.2 hF
    linarith
  refine measure_null_of_locally_null S fun a ha ↦ ?_
  obtain ⟨W, hW_open, haW, hW_zero⟩ :=
    exists_nhds_hausdorffMeasure_eq_zero_at_regular (hG a ha) (hsurj a ha) hs
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hW_open a haW
  let K : Set E := closedBall a (r / 2)
  have hK_sub : K ⊆ W := (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hK_comp : IsCompact K := isCompact_closedBall a (r / 2)
  have hcl_comp : IsCompact (closure (S ∩ K)) :=
    hK_comp.of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right hK_comp.isClosed)
  have hμ_eq : μ (S ∩ K) =
      addHaarScalarFactor μ (μH[(finrank ℝ E : ℝ)] : Measure E) •
        μH[(finrank ℝ E : ℝ)] (S ∩ K) :=
    measure_isAddInvariant_eq_smul_of_isCompact_closure μ
      (μH[(finrank ℝ E : ℝ)] : Measure E) hcl_comp
  have hsub : S ∩ K ⊆ W ∩ G ⁻¹' {c} := fun x hx ↦ ⟨hK_sub hx.2, hGc x hx.1⟩
  have hH_zero : μH[(finrank ℝ E : ℝ)] (S ∩ K) = 0 := measure_mono_null hsub hW_zero
  refine ⟨S ∩ K, inter_mem_nhdsWithin S (closedBall_mem_nhds a (half_pos hr_pos)), ?_⟩
  rw [hμ_eq, hH_zero, smul_zero]

/-- **Additive Haar measure zero for a regular preimage on an open set** (`1 ≤ finrank ℝ F`). -/
theorem addHaar_regularPreimageOn_eq_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] (hF : 1 ≤ finrank ℝ F)
    {U : Set E} (hU : IsOpen U) {G : E → F} (hG : ContDiffOn ℝ 1 G U) {c : F}
    (hsurj : ∀ x ∈ U, G x = c → Surjective (fderiv ℝ G x)) :
    μ {x ∈ U | G x = c} = 0 :=
  addHaar_eq_zero_of_const_on_surjective_fderiv μ hF
    (S := {x ∈ U | G x = c}) (fun _ hx ↦ hx.2)
    (fun _ hx ↦ hG.contDiffAt (hU.mem_nhds hx.1)) (fun x hx ↦ hsurj x hx.1 hx.2)

/-- **Additive Haar measure zero for a regular zero set on an open set** (`1 ≤ finrank ℝ F`). -/
theorem addHaar_regularZeroSetOn_eq_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] (hF : 1 ≤ finrank ℝ F)
    {U : Set E} (hU : IsOpen U) {G : E → F} (hG : ContDiffOn ℝ 1 G U)
    (hsurj : ∀ x ∈ U, G x = 0 → Surjective (fderiv ℝ G x)) :
    μ {x ∈ U | G x = 0} = 0 :=
  addHaar_regularPreimageOn_eq_zero μ hF hU hG hsurj

/-- **Additive Haar measure zero for a global regular preimage** (`1 ≤ finrank ℝ F`). -/
theorem addHaar_regularPreimage_eq_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] (hF : 1 ≤ finrank ℝ F)
    {G : E → F} (hG : ContDiff ℝ 1 G) {c : F}
    (hsurj : ∀ x ∈ G ⁻¹' {c}, Surjective (fderiv ℝ G x)) :
    μ (G ⁻¹' {c}) = 0 := by
  have hpre : G ⁻¹' {c} = {x ∈ (univ : Set E) | G x = c} := by ext x; simp
  rw [hpre]
  exact addHaar_regularPreimageOn_eq_zero μ hF isOpen_univ hG.contDiffOn
    (fun _ _ hx ↦ hsurj _ hx)

/-- **Additive Haar measure zero for a global regular zero set** (`1 ≤ finrank ℝ F`). -/
theorem addHaar_regularZeroSet_eq_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] (hF : 1 ≤ finrank ℝ F)
    {G : E → F} (hG : ContDiff ℝ 1 G)
    (hsurj : ∀ x ∈ G ⁻¹' {0}, Surjective (fderiv ℝ G x)) :
    μ (G ⁻¹' {0}) = 0 :=
  addHaar_regularPreimage_eq_zero μ hF hG hsurj

end AddHaar

/-! ### Canonical Lebesgue `volume` nullity on inner product spaces -/

section Volume

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Canonical Lebesgue `volume` zero for a constant regular subset** (`1 ≤ finrank ℝ F`). -/
theorem volume_eq_zero_of_const_on_surjective_fderiv
    (hF : 1 ≤ finrank ℝ F) {G : E → F} {c : F} {S : Set E} (hGc : ∀ x ∈ S, G x = c)
    (hG : ∀ x ∈ S, ContDiffAt ℝ 1 G x) (hsurj : ∀ x ∈ S, Surjective (fderiv ℝ G x)) :
    volume S = 0 :=
  addHaar_eq_zero_of_const_on_surjective_fderiv volume hF hGc hG hsurj

/-- **Canonical Lebesgue `volume` zero for a regular preimage on an open set**. -/
theorem volume_regularPreimageOn_eq_zero
    (hF : 1 ≤ finrank ℝ F) {U : Set E} (hU : IsOpen U) {G : E → F} (hG : ContDiffOn ℝ 1 G U)
    {c : F} (hsurj : ∀ x ∈ U, G x = c → Surjective (fderiv ℝ G x)) :
    volume {x ∈ U | G x = c} = 0 :=
  addHaar_regularPreimageOn_eq_zero volume hF hU hG hsurj

/-- **Canonical Lebesgue `volume` zero for a regular zero set on an open set**. -/
theorem volume_regularZeroSetOn_eq_zero
    (hF : 1 ≤ finrank ℝ F) {U : Set E} (hU : IsOpen U) {G : E → F} (hG : ContDiffOn ℝ 1 G U)
    (hsurj : ∀ x ∈ U, G x = 0 → Surjective (fderiv ℝ G x)) :
    volume {x ∈ U | G x = 0} = 0 :=
  addHaar_regularZeroSetOn_eq_zero volume hF hU hG hsurj

/-- **Canonical Lebesgue `volume` zero for a global regular preimage** `G ⁻¹' {c}`. -/
theorem volume_regularPreimage_eq_zero
    (hF : 1 ≤ finrank ℝ F) {G : E → F} (hG : ContDiff ℝ 1 G) {c : F}
    (hsurj : ∀ x ∈ G ⁻¹' {c}, Surjective (fderiv ℝ G x)) :
    volume (G ⁻¹' {c}) = 0 :=
  addHaar_regularPreimage_eq_zero volume hF hG hsurj

/-- **Canonical Lebesgue `volume` zero for a global regular zero set** `G ⁻¹' {0}`. -/
theorem volume_regularZeroSet_eq_zero
    (hF : 1 ≤ finrank ℝ F) {G : E → F} (hG : ContDiff ℝ 1 G)
    (hsurj : ∀ x ∈ G ⁻¹' {0}, Surjective (fderiv ℝ G x)) :
    volume (G ⁻¹' {0}) = 0 :=
  addHaar_regularZeroSet_eq_zero volume hF hG hsurj

end Volume

/-! ### Concrete examples and sharpness -/

section Examples

/-- On any nontrivial finite-dimensional real inner product space `E`, `G x = ‖x‖ ^ 2 - 1` is `C¹`
with surjective derivative on `G ⁻¹' {0} = sphere 0 1`, the unit sphere is nonempty, and
`volume (sphere (0 : E) 1) = 0`. -/
theorem volume_sphere_eq_zero_via_regularZeroSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    let G : E → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
    ContDiff ℝ 1 G ∧
      (∀ x ∈ G ⁻¹' {0}, Surjective (fderiv ℝ G x)) ∧
      G ⁻¹' {0} = sphere (0 : E) 1 ∧
      (sphere (0 : E) 1).Nonempty ∧
      volume (sphere (0 : E) 1) = 0 := by
  let G : E → ℝ := fun x ↦ ‖x‖ ^ 2 - 1
  have hG : ContDiff ℝ 1 G := ((contDiff_norm_sq ℝ).sub contDiff_const).of_le le_top
  have hsurj : ∀ x ∈ G ⁻¹' {0}, Surjective (fderiv ℝ G x) := fun x hx y ↦ by
    have hx1 : ‖x‖ = 1 := by
      have hx0 : ‖x‖ ^ 2 = 1 := sub_eq_zero.1 hx
      nlinarith [norm_nonneg x]
    have hfd : HasFDerivAt G ((2 : ℝ) • innerSL ℝ x) x := by
      have hsq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
        simpa [sub_zero, two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      exact hsq.sub_const 1
    rw [hfd.fderiv]
    refine ⟨(y / 2) • x, ?_⟩
    simp [hx1]
  have hset : G ⁻¹' {0} = sphere (0 : E) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, G, sub_eq_zero, mem_sphere_zero_iff_norm]
    constructor
    · intro h; nlinarith [norm_nonneg x]
    · intro h; rw [h, one_pow]
  have hne : (sphere (0 : E) 1).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨(‖v‖⁻¹ : ℝ) • v, ?_⟩
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨hG, hsurj, hset, hne, ?_⟩
  rw [← hset]
  exact volume_regularZeroSet_eq_zero (by simp : 1 ≤ finrank ℝ ℝ) hG hsurj

/-- On `EuclideanSpace ℝ (Fin 2)`, the parabola `{x | x 1 - x 0 ^ 2 = 0}` has `μH[s]`-measure `0`
for every `s > 1` and canonical volume `0`. -/
theorem hausdorffMeasure_parabola_eq_zero {s : ℝ} (hs : 1 < s) :
    μH[s] ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - x 0 ^ 2) ⁻¹' {0}) = 0 ∧
      volume ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - x 0 ^ 2) ⁻¹' {0}) = 0 := by
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1 - x 0 ^ 2
  let e1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  have hG : ContDiff ℝ 1 G := (e1.contDiff (n := 1)).sub ((e0.contDiff (n := 1)).pow 2)
  have hsurj : ∀ x ∈ G ⁻¹' {0}, Surjective (fderiv ℝ G x) := fun x _ y ↦ by
    have hfd : HasFDerivAt G (e1 - (2 * x 0) • e0) x := by
      have h0 : HasFDerivAt (fun z ↦ (e0 z) ^ 2) ((2 * x 0) • e0) x := by
        refine ((hasDerivAt_pow 2 (e0 x)).hasFDerivAt.comp x e0.hasFDerivAt).congr_fderiv ?_
        ext v
        simp [e0, mul_comm]
      exact e1.hasFDerivAt.fun_sub h0
    rw [hfd.fderiv]
    refine ⟨y • EuclideanSpace.single 1 1, ?_⟩
    simp [e1, e0]
  have hs' : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - (finrank ℝ ℝ : ℝ) < s := by
    rw [finrank_euclideanSpace_fin, finrank_self]
    norm_num
    exact hs
  exact ⟨hausdorffMeasure_regularZeroSet_eq_zero hG hsurj hs',
    volume_regularZeroSet_eq_zero (by simp) hG hsurj⟩

/-- The hypothesis `1 ≤ finrank ℝ F` is indispensable: for `G : ℝ → (Fin 0 → ℝ) := 0`,
`G` is `C¹` and has surjective derivative everywhere, yet `volume (G ⁻¹' {0}) = ⊤ ≠ 0`. -/
theorem not_volume_regularZeroSet_eq_zero_finrank_zero :
    let G : ℝ → (Fin 0 → ℝ) := fun _ ↦ 0
    ContDiff ℝ 1 G ∧
      (∀ x ∈ G ⁻¹' {0}, Surjective (fderiv ℝ G x)) ∧
      volume (G ⁻¹' {0}) ≠ 0 := by
  refine ⟨contDiff_const, fun _ _ y ↦ ⟨0, Subsingleton.elim _ y⟩, ?_⟩
  simp

/-- The hypothesis `Surjective (fderiv ℝ G x)` is indispensable: the non-constant `C¹`
function `G x = if x ≤ 0 then 0 else x ^ 2` on `ℝ` has `1 ≤ finrank ℝ ℝ`, yet
`G ⁻¹' {0} = Set.Iic 0` satisfies `volume (G ⁻¹' {0}) = ⊤ ≠ 0`. -/
theorem not_volume_zeroSet_eq_zero_of_not_surjective :
    let G : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else x ^ 2
    ContDiff ℝ 1 G ∧ (∃ x, G x ≠ 0) ∧ volume (G ⁻¹' {0}) ≠ 0 := by
  let G : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else x ^ 2
  let G' : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 2 * x
  have hderiv : ∀ x : ℝ, HasDerivAt G (G' x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : G =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp [G, hy.le]
      have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
      simpa [G', hx.le] using hd.congr_of_eventuallyEq hev
    · have ho : (fun y : ℝ ↦ G y - G 0 - (y - 0) • (0 : ℝ)) =o[𝓝 0] (fun y ↦ y - 0) := by
        refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        have hGy : ‖G y‖ ≤ ‖y‖ * ‖y‖ := by
          dsimp only [G]
          split_ifs
          · simpa using mul_nonneg (norm_nonneg y) (norm_nonneg y)
          · simp [sq]
        have hmul : ‖y‖ * ‖y‖ ≤ c * ‖y‖ := mul_le_mul_of_nonneg_right hy.le (norm_nonneg y)
        simpa [G, smul_zero, sub_zero] using hGy.trans hmul
      simpa [G'] using hasDerivAt_iff_isLittleO.2 ho
    · have hev : G =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ 2 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        simp [G, not_le.2 hy]
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      simpa [G', not_le.2 hx] using hd.congr_of_eventuallyEq hev
  have hG'_cont : Continuous G' :=
    Continuous.if_le continuous_const (continuous_const.mul continuous_id)
      continuous_id continuous_const (fun x hx ↦ by simp [hx])
  have hG_cd : ContDiff ℝ 1 G := contDiff_one_iff_deriv.2 ⟨fun x ↦ (hderiv x).differentiableAt,
    by simpa [show deriv G = G' from funext fun x ↦ (hderiv x).deriv] using hG'_cont⟩
  have hpre : G ⁻¹' {0} = Set.Iic 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic, G]
    split_ifs with hx
    · simp [hx]
    · have hxpos : x ≠ 0 := ne_of_gt (lt_of_not_ge hx)
      simp [hx, hxpos]
  refine ⟨hG_cd, ⟨1, by norm_num [G]⟩, ?_⟩
  rw [hpre]
  simp

end Examples

end MeasureTheory

end
