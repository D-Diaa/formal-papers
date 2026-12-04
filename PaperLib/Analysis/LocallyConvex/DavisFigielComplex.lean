/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachIdeal.WeakCompactHull
public import PaperLib.Analysis.LocallyConvex.DavisFigiel

import PaperLib.Analysis.NormedSpace.WeakCompactHull
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Complex Davis–Figiel–Johnson–Pełczyński Interpolation Factorization

This module extends the real DFJP interpolation construction from
`PaperLib.Analysis.LocallyConvex.DavisFigiel` to complex normed and Banach spaces. For a
`ℂ`-balanced real bounded disk `W` in a complex normed space `E`, `davisFigielSet W n` is
`ℂ`-balanced and `davisFigielGauge W n` is `ℂ`-homogeneous, yielding `NormedSpace ℂ` and
`IsScalarTower ℝ ℂ` structures on `DavisFigielStep W n` and `DavisFigielSpace W` with the
injective `ℂ`-linear inclusion `davisFigielInclusionC W`. When `E` is complete and `W` is
relatively weakly compact (`NormedSpace.IsWeaklyCompactSet`), complex reflexivity follows via
`NormedSpace.surjective_inclusionInDoubleDual_complex_iff_real` and
`NormedSpace.davisFigielGauge_closure`, giving complex DFJP factorization for weakly compact
and compact operators with a witness on `ℓ¹(ℕ; ℂ)`.

## Main declarations

- `NormedSpace.davisFigielSet_smul_mem_of_norm_le_one`,
  `NormedSpace.balanced_davisFigielSet_complex`, `NormedSpace.davisFigielGauge_smul_complex`,
  `NormedSpace.davisFigielGauge_closure`.
- `NormedSpace.DavisFigielStep.toStepEquivC`, `NormedSpace.DavisFigielSpace.toLpLiC`,
  `NormedSpace.davisFigielInclusionC`, `NormedSpace.davisFigielInclusionC_injective`,
  `NormedSpace.subset_image_davisFigielInclusionC_closedBall_two`.
- `NormedSpace.surjective_inclusionInDoubleDual_complex_iff_real`,
  `NormedSpace.DavisFigielSpace.congrOfGaugeEq`,
  `NormedSpace.DavisFigielSpace.surjective_inclusionInDoubleDual_complex`,
  `NormedSpace.davisFigiel_complex_factorization_of_isWeaklyCompact`,
  `NormedSpace.davisFigiel_complex_factorization_of_isCompactOperator`,
  `NormedSpace.davisFigiel_complex_compact_witness_lp_one`.

## References

- W. J. Davis, T. Figiel, W. B. Johnson, and A. Pełczyński, *Factoring weakly compact operators*,
  J. Functional Analysis 17 (1974), 311–327.
-/

public section

open Bornology Filter Function Metric NormedSpace Set Topology
open scoped ENNReal NNReal Pointwise

namespace NormedSpace

/-! ### Complex balancedness, gauge homogeneity, and closure invariance -/

section ComplexHomogeneity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- If `W` is `ℂ`-balanced and `‖c‖ ≤ 1`, then `c • x ∈ davisFigielSet W n` whenever
`x ∈ davisFigielSet W n`. -/
theorem davisFigielSet_smul_mem_of_norm_le_one {W : Set E} (hbal : Balanced ℂ W) {n : ℕ}
    {c : ℂ} (hc : ‖c‖ ≤ 1) {x : E} (hx : x ∈ davisFigielSet W n) :
    c • x ∈ davisFigielSet W n := by
  rw [davisFigielSet_def] at hx ⊢
  rcases hx with ⟨_, ⟨w, hw, rfl⟩, b, hb, rfl⟩
  rw [smul_add]
  refine ⟨c • ((2 : ℝ) ^ n • w), ⟨c • w, hbal.smul_mem hc hw, (smul_comm c _ w).symm⟩,
    c • b, ?_, rfl⟩
  rw [mem_closedBall_zero_iff] at hb ⊢
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg b) hc).trans hb

/-- The DFJP neighborhood `davisFigielSet W n` is `ℂ`-balanced whenever `W` is `ℂ`-balanced. -/
theorem balanced_davisFigielSet_complex {W : Set E} (hbal : Balanced ℂ W) (n : ℕ) :
    Balanced ℂ (davisFigielSet W n) :=
  balanced_iff_smul_mem.mpr fun _ hc _ hx ↦ davisFigielSet_smul_mem_of_norm_le_one hbal hc hx

/-- Complex homogeneity `davisFigielGauge W n (c • x) = ‖c‖ * davisFigielGauge W n x` for
`ℂ`-balanced `W`. -/
theorem davisFigielGauge_smul_complex {W : Set E} (hbal : Balanced ℂ W) (n : ℕ) (c : ℂ) (x : E) :
    davisFigielGauge W n (c • x) = ‖c‖ * davisFigielGauge W n x := by
  rw [davisFigielGauge_def, gauge_smul (balanced_davisFigielSet_complex hbal n) c x,
    davisFigielGauge_def]

end ComplexHomogeneity

section GaugeClosure

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem closedBall_subset_davisFigielSet' {W : Set F} [hW : IsBoundedDisk W] (n : ℕ) :
    Metric.closedBall (0 : F) ((2 : ℝ) ^ (-(n : ℤ))) ⊆ davisFigielSet W n := fun x hx ↦ by
  rw [davisFigielSet_def]; exact ⟨0, ⟨0, hW.zero_mem, smul_zero _⟩, x, hx, zero_add x⟩

private theorem absorbent_davisFigielSet' {W : Set F} [IsBoundedDisk W] (n : ℕ) :
    Absorbent ℝ (davisFigielSet W n) :=
  (absorbent_nhds_zero (Metric.closedBall_mem_nhds 0 (by positivity))).mono
    (closedBall_subset_davisFigielSet' n)

private theorem convex_davisFigielSet' {W : Set F} [hW : IsBoundedDisk W] (n : ℕ) :
    Convex ℝ (davisFigielSet W n) := by
  rw [davisFigielSet_def]; exact (hW.convex.smul ((2 : ℝ) ^ n)).add (convex_closedBall 0 _)

/-- Taking the norm closure of a bounded disk `W` leaves every DFJP gauge `davisFigielGauge W n`
unchanged. -/
theorem davisFigielGauge_closure {W : Set F} [hW : IsBoundedDisk W] (n : ℕ) (x : F) :
    davisFigielGauge (closure W) n x = davisFigielGauge W n x := by
  have : IsBoundedDisk (closure W) := hW.closure.isBoundedDisk
  refine le_antisymm ?_ ?_
  · rw [davisFigielGauge_def, davisFigielGauge_def]
    refine gauge_mono (absorbent_davisFigielSet' n) ?_ x
    rw [davisFigielSet_def, davisFigielSet_def]
    exact add_subset_add_right (smul_set_mono subset_closure)
  · suffices h : ∀ᶠ r : ℝ in 𝓝[>] 1,
        r⁻¹ * davisFigielGauge W n x ≤ davisFigielGauge (closure W) n x by
      simpa using le_of_tendsto
        (((continuousAt_inv₀ one_ne_zero).mul continuousAt_const).tendsto.mono_left
          nhdsWithin_le_nhds) h
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    have hsub : davisFigielSet (closure W) n ⊆ r • davisFigielSet W n := by
      rintro z hz; rw [davisFigielSet_def] at hz; rcases hz with ⟨_, ⟨v, hv, rfl⟩, b, hb, rfl⟩
      have hv_cl : (2 : ℝ) ^ n • v ∈ closure ((2 : ℝ) ^ n • W) :=
        image_closure_subset_closure_image (continuous_const_smul ((2 : ℝ) ^ n)) ⟨v, hv, rfl⟩
      obtain ⟨y, hyW, hy_dist⟩ := Metric.mem_closure_iff.1 hv_cl _
        (mul_pos (sub_pos.2 hr) (by positivity) : 0 < (r - 1) * (2 : ℝ) ^ (-(n : ℤ)))
      let u : F := (r - 1)⁻¹ • ((2 : ℝ) ^ n • v - y)
      have hu_norm : ‖u‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sub_pos.2 hr).le),
          inv_mul_le_iff₀ (sub_pos.2 hr)]
        simpa [dist_eq_norm] using hy_dist.le
      have hmem : (1 : ℝ) • (y + b) + (r - 1) • u ∈
          (1 : ℝ) • davisFigielSet W n + (r - 1) • davisFigielSet W n := by
        refine add_mem_add (smul_mem_smul_set ?_) (smul_mem_smul_set
          (closedBall_subset_davisFigielSet' n (mem_closedBall_zero_iff.2 hu_norm)))
        rw [davisFigielSet_def]; exact ⟨y, hyW, b, hb, rfl⟩
      rw [← (convex_davisFigielSet' n).add_smul zero_le_one (sub_pos.2 hr).le,
        show (1 : ℝ) + (r - 1) = r by ring] at hmem
      rwa [show (1 : ℝ) • (y + b) + (r - 1) • u = (2 : ℝ) ^ n • v + b by
        dsimp only [u]; rw [one_smul, smul_smul, mul_inv_cancel₀ (sub_pos.2 hr).ne', one_smul]
        abel] at hmem
    rw [davisFigielGauge_def, davisFigielGauge_def]
    have hg := gauge_mono (absorbent_davisFigielSet' (W := closure W) n) hsub x
    rwa [gauge_smul_left_of_nonneg (zero_le_one.trans hr.le)] at hg

end GaugeClosure

/-! ### Complex structure on `DavisFigielStep` -/

namespace DavisFigielStep

section ComplexModule

variable {E : Type*} {W : Set E} {n : ℕ}

/-- Complex scalar multiplication on `DavisFigielStep W n` inherited from `E`. -/
instance instSMulComplex [SMul ℂ E] : SMul ℂ (DavisFigielStep W n) where
  smul c x := ⟨c • x.toCarrier⟩

@[simp, grind =]
theorem toCarrier_smul_complex [SMul ℂ E] (c : ℂ) (x : DavisFigielStep W n) :
    (c • x).toCarrier = c • x.toCarrier := by rfl

/-- Complex vector space structure on `DavisFigielStep W n`. -/
instance instModuleComplex [AddCommGroup E] [Module ℂ E] : Module ℂ (DavisFigielStep W n) where
  one_smul x := DavisFigielStep.ext (one_smul ℂ x.toCarrier)
  mul_smul c₁ c₂ x := DavisFigielStep.ext (mul_smul c₁ c₂ x.toCarrier)
  smul_zero c := DavisFigielStep.ext (smul_zero c)
  smul_add c x y := DavisFigielStep.ext (smul_add c x.toCarrier y.toCarrier)
  add_smul c₁ c₂ x := DavisFigielStep.ext (add_smul c₁ c₂ x.toCarrier)
  zero_smul x := DavisFigielStep.ext (zero_smul ℂ x.toCarrier)

/-- Compatibility of `ℝ` and `ℂ` scalar multiplication on `DavisFigielStep W n`. -/
instance instIsScalarTowerRealComplex [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] : IsScalarTower ℝ ℂ (DavisFigielStep W n) where
  smul_assoc r c x := DavisFigielStep.ext (smul_assoc r c x.toCarrier)

end ComplexModule

section ComplexEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] {W : Set E}

variable (W) in
/-- The canonical `ℂ`-linear topological equivalence `E ≃L[ℂ] DavisFigielStep W n`. -/
noncomputable def toStepEquivC [IsBoundedDisk W] (n : ℕ) : E ≃L[ℂ] DavisFigielStep W n :=
  let C := (exists_pos_mul_norm_le_davisFigielGauge (W := W) n).choose
  have hC := (exists_pos_mul_norm_le_davisFigielGauge (W := W) n).choose_spec
  let fwd : E →L[ℂ] DavisFigielStep W n :=
    ({ toFun := mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      E →ₗ[ℂ] DavisFigielStep W n).mkContinuous ((2 : ℝ) ^ n)
      fun x ↦ davisFigielGauge_le_two_pow_mul_norm n x
  let inv : DavisFigielStep W n →L[ℂ] E :=
    ({ toFun := toCarrier, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      DavisFigielStep W n →ₗ[ℂ] E).mkContinuous C fun x ↦ hC.2 x.toCarrier
  ContinuousLinearEquiv.equivOfInverse fwd inv (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Unfolding equality for `DavisFigielStep.toStepEquivC`. -/
theorem toStepEquivC_def [IsBoundedDisk W] (n : ℕ) :
    ⇑(toStepEquivC W n) = DavisFigielStep.mk := by rfl

@[simp, grind =]
theorem toStepEquivC_apply [IsBoundedDisk W] (n : ℕ) (x : E) :
    (toStepEquivC W n x).toCarrier = x := by rfl

@[simp, grind =]
theorem toStepEquivC_symm_apply [IsBoundedDisk W] (n : ℕ) (x : DavisFigielStep W n) :
    (toStepEquivC W n).symm x = x.toCarrier := by rfl

end ComplexEquiv

section ComplexNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {W : Set E}

/-- Complex normed space structure on `DavisFigielStep W n` for `ℂ`-balanced `W`. -/
noncomputable instance instNormedSpaceComplex [IsBoundedDisk W] [Fact (Balanced ℂ W)] (n : ℕ) :
    NormedSpace ℂ (DavisFigielStep W n) where
  norm_smul_le c x := by
    rw [norm_def, toCarrier_smul_complex, davisFigielGauge_smul_complex Fact.out, norm_def]

end ComplexNormed

end DavisFigielStep

/-! ### Complex structure on `DavisFigielSpace` and complex inclusion -/

namespace DavisFigielSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {W : Set E}

/-- Complex scalar multiplication on `DavisFigielSpace W` for `ℂ`-balanced `W`. -/
instance instSMulComplex [hbal : Fact (Balanced ℂ W)] :
    SMul ℂ (DavisFigielSpace W) where
  smul c x := ⟨c • x.toCarrier, by
    refine (x.summable_sq_gauge.mul_left (‖c‖ ^ 2)).congr fun n ↦ ?_
    rw [davisFigielGauge_smul_complex hbal.out, mul_pow]⟩

@[simp, grind =]
theorem toCarrier_smul_complex [Fact (Balanced ℂ W)]
    (c : ℂ) (x : DavisFigielSpace W) : (c • x).toCarrier = c • x.toCarrier := by rfl

/-- Complex vector space structure on `DavisFigielSpace W`. -/
instance instModuleComplex [IsBoundedDisk W] [Fact (Balanced ℂ W)] :
    Module ℂ (DavisFigielSpace W) where
  one_smul x := DavisFigielSpace.ext (one_smul ℂ x.toCarrier)
  mul_smul c₁ c₂ x := DavisFigielSpace.ext (mul_smul c₁ c₂ x.toCarrier)
  smul_zero c := DavisFigielSpace.ext (smul_zero c)
  smul_add c x y := DavisFigielSpace.ext (smul_add c x.toCarrier y.toCarrier)
  add_smul c₁ c₂ x := DavisFigielSpace.ext (add_smul c₁ c₂ x.toCarrier)
  zero_smul x := DavisFigielSpace.ext (zero_smul ℂ x.toCarrier)

/-- Compatibility of `ℝ` and `ℂ` scalar multiplication on `DavisFigielSpace W`. -/
instance instIsScalarTowerRealComplex [IsBoundedDisk W] [Fact (Balanced ℂ W)] :
    IsScalarTower ℝ ℂ (DavisFigielSpace W) where
  smul_assoc r c x := DavisFigielSpace.ext (smul_assoc r c x.toCarrier)

variable (W) in
/-- The canonical `ℂ`-linear diagonal map
`DavisFigielSpace W →ₗ[ℂ] lp (fun n : ℕ ↦ DavisFigielStep W n) 2`. -/
def toLpC [IsBoundedDisk W] [Fact (Balanced ℂ W)] :
    DavisFigielSpace W →ₗ[ℂ] lp (fun n : ℕ ↦ DavisFigielStep W n) 2 where
  toFun x := toLp W x
  map_add' x y := (toLp W).map_add x y
  map_smul' _ _ := by apply lp.ext; funext n; rfl

/-- Unfolding equality for `DavisFigielSpace.toLpC`. -/
theorem toLpC_def [IsBoundedDisk W] [Fact (Balanced ℂ W)] : ⇑(toLpC W) = ⇑(toLp W) := by rfl

@[simp, grind =]
theorem toLpC_apply [IsBoundedDisk W] [Fact (Balanced ℂ W)] (x : DavisFigielSpace W) (n : ℕ) :
    toLpC W x n = ⟨x.toCarrier⟩ := by rfl

/-- Complex normed space structure on `DavisFigielSpace W`. -/
noncomputable instance instNormedSpaceComplex [IsBoundedDisk W] [Fact (Balanced ℂ W)] :
    NormedSpace ℂ (DavisFigielSpace W) where
  norm_smul_le c x := by
    rw [← norm_toLp, ← norm_toLp]
    change ‖toLpC W (c • x)‖ ≤ ‖c‖ * ‖toLpC W x‖
    rw [map_smul, norm_smul]

variable (W) in
/-- The canonical `ℂ`-linear diagonal isometry
`DavisFigielSpace W →ₗᵢ[ℂ] lp (fun n : ℕ ↦ DavisFigielStep W n) 2`. -/
noncomputable def toLpLiC [IsBoundedDisk W] [Fact (Balanced ℂ W)] :
    DavisFigielSpace W →ₗᵢ[ℂ] lp (fun n : ℕ ↦ DavisFigielStep W n) 2 where
  toLinearMap := toLpC W
  norm_map' x := norm_toLp x

/-- Unfolding equality for `DavisFigielSpace.toLpLiC`. -/
theorem toLpLiC_def [IsBoundedDisk W] [Fact (Balanced ℂ W)] :
    ⇑(toLpLiC W) = ⇑(toLpLi W) := by rfl

@[simp, grind =]
theorem toLpLiC_apply [IsBoundedDisk W] [Fact (Balanced ℂ W)] (x : DavisFigielSpace W) (n : ℕ) :
    toLpLiC W x n = ⟨x.toCarrier⟩ := by rfl

end DavisFigielSpace

section ComplexInclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] (W : Set E) [IsBoundedDisk W] [Fact (Balanced ℂ W)]

/-- The canonical continuous `ℂ`-linear inclusion
`davisFigielInclusionC W : DavisFigielSpace W →L[ℂ] E`. -/
noncomputable def davisFigielInclusionC : DavisFigielSpace W →L[ℂ] E where
  toFun := DavisFigielSpace.toCarrier
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have h : DavisFigielSpace.toCarrier = ⇑(davisFigielInclusion W) :=
      funext fun x ↦ (davisFigielInclusion_apply W x).symm
    rw [h]; exact (davisFigielInclusion W).continuous

/-- Unfolding equality for `davisFigielInclusionC`. -/
theorem davisFigielInclusionC_def :
    ⇑(davisFigielInclusionC W) = DavisFigielSpace.toCarrier := by rfl

/-- Restricting scalars of `davisFigielInclusionC W` to `ℝ` recovers `davisFigielInclusion W`. -/
theorem davisFigielInclusionC_restrictScalars :
    (davisFigielInclusionC W).restrictScalars ℝ = davisFigielInclusion W := by
  ext x; change davisFigielInclusionC W x = davisFigielInclusion W x
  rw [davisFigielInclusion_apply]; rfl

@[simp, grind =]
theorem davisFigielInclusionC_apply (x : DavisFigielSpace W) :
    davisFigielInclusionC W x = x.toCarrier := by rfl

/-- The complex DFJP inclusion `davisFigielInclusionC W : DavisFigielSpace W →L[ℂ] E` is
injective. -/
theorem davisFigielInclusionC_injective : Function.Injective (davisFigielInclusionC W) :=
  fun _ _ h ↦ DavisFigielSpace.ext (by simpa using h)

/-- Every element of `W` lies in the image of the closed ball of radius `2` under
`davisFigielInclusionC W`. -/
theorem subset_image_davisFigielInclusionC_closedBall_two :
    W ⊆ davisFigielInclusionC W '' Metric.closedBall (0 : DavisFigielSpace W) 2 := by
  simpa only [← davisFigielInclusionC_restrictScalars, ContinuousLinearMap.coe_restrictScalars']
    using subset_image_davisFigielInclusion_closedBall_two W

end ComplexInclusion

/-! ### Complex reflexivity via real-complex dual equivalence -/

section ComplexReflexivity

/-- A complex seminormed space is reflexive over `ℂ` if and only if it is reflexive over `ℝ`. -/
theorem surjective_inclusionInDoubleDual_complex_iff_real {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] :
    Function.Surjective (inclusionInDoubleDual ℂ Y) ↔
      Function.Surjective (inclusionInDoubleDual ℝ Y) := by
  let e : StrongDual ℝ Y ≃ₗᵢ[ℝ] StrongDual ℂ Y := StrongDual.extendRCLikeₗᵢ
  constructor
  · intro hC Ψ
    let Ψ' : StrongDual ℝ (StrongDual ℂ Y) :=
      Ψ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let Φ : StrongDual ℂ (StrongDual ℂ Y) := StrongDual.extendRCLike (𝕜 := ℂ) Ψ'
    obtain ⟨y, hy⟩ := hC Φ
    refine ⟨y, ContinuousLinearMap.ext fun g ↦ ?_⟩
    have hy_eg := congrArg (fun χ : StrongDual ℂ (StrongDual ℂ Y) ↦ (χ (e g)).re) hy
    rw [dual_def] at hy_eg
    have h1 : RCLike.re (e g y) = g y := StrongDual.re_extendRCLike_apply g y
    have h2 : RCLike.re (Φ (e g)) = Ψ' (e g) := StrongDual.re_extendRCLike_apply Ψ' (e g)
    rw [dual_def, ← h1]; exact hy_eg.trans (h2.trans (by simp [Ψ']))
  · intro hR Φ
    let Φ_re : StrongDual ℝ (StrongDual ℂ Y) := Complex.reCLM.comp (Φ.restrictScalars ℝ)
    let Ψ : StrongDual ℝ (StrongDual ℝ Y) :=
      Φ_re.comp e.toContinuousLinearEquiv.toContinuousLinearMap
    obtain ⟨y, hy⟩ := hR Ψ
    refine ⟨y, ContinuousLinearMap.ext fun f ↦ Complex.ext ?_ ?_⟩
    · have hy_symm := congrArg (fun χ : StrongDual ℝ (StrongDual ℝ Y) ↦ χ (e.symm f)) hy
      have hR' : Ψ (e.symm f) = (Φ f).re := by simp [Ψ, Φ_re, e.apply_symm_apply]
      rw [dual_def] at hy_symm ⊢; exact hy_symm.trans hR'
    · have hy_I := congrArg
        (fun χ : StrongDual ℝ (StrongDual ℝ Y) ↦ χ (e.symm (Complex.I • f))) hy
      have hL : e.symm (Complex.I • f) y = -(f y).im := by
        change ((Complex.I • f) y).re = -(f y).im; simp [Complex.mul_re]
      have hR' : Ψ (e.symm (Complex.I • f)) = -(Φ f).im := by
        simp [Ψ, Φ_re, e.apply_symm_apply, map_smul, Complex.mul_re]
      rw [dual_def, hL, hR'] at hy_I; rw [dual_def]; linarith

namespace DavisFigielSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two bounded disks with identical DFJP gauges determine linearly isometric
`DavisFigielSpace`s. -/
noncomputable def congrOfGaugeEq (W₁ W₂ : Set E) [IsBoundedDisk W₁] [IsBoundedDisk W₂]
    (h : ∀ n x, davisFigielGauge W₁ n x = davisFigielGauge W₂ n x) :
    DavisFigielSpace W₁ ≃ₗᵢ[ℝ] DavisFigielSpace W₂ where
  toFun x := ⟨x.toCarrier, x.summable_sq_gauge.congr fun n ↦ by rw [h]⟩
  invFun x := ⟨x.toCarrier, x.summable_sq_gauge.congr fun n ↦ by rw [h]⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' x := by simp [norm_def, h]

/-- Unfolding equality for `DavisFigielSpace.congrOfGaugeEq`. -/
theorem congrOfGaugeEq_def (W₁ W₂ : Set E) [IsBoundedDisk W₁] [IsBoundedDisk W₂]
    (h : ∀ n x, davisFigielGauge W₁ n x = davisFigielGauge W₂ n x) :
    ⇑(congrOfGaugeEq W₁ W₂ h) = fun x : DavisFigielSpace W₁ ↦
      (⟨x.toCarrier, x.summable_sq_gauge.congr fun n ↦ by rw [h]⟩ : DavisFigielSpace W₂) := by
  rfl

@[simp, grind =]
theorem congrOfGaugeEq_apply (W₁ W₂ : Set E) [IsBoundedDisk W₁] [IsBoundedDisk W₂]
    (h : ∀ n x, davisFigielGauge W₁ n x = davisFigielGauge W₂ n x) (x : DavisFigielSpace W₁) :
    (congrOfGaugeEq W₁ W₂ h x).toCarrier = x.toCarrier := by rfl

@[simp, grind =]
theorem congrOfGaugeEq_symm_apply (W₁ W₂ : Set E) [IsBoundedDisk W₁] [IsBoundedDisk W₂]
    (h : ∀ n x, davisFigielGauge W₁ n x = davisFigielGauge W₂ n x) (x : DavisFigielSpace W₂) :
    ((congrOfGaugeEq W₁ W₂ h).symm x).toCarrier = x.toCarrier := by rfl

/-- **Complex DFJP Reflexivity**: if `W` is a relatively weakly compact `ℂ`-balanced bounded disk
in a complex Banach space `E`, then `DavisFigielSpace W` is reflexive over `ℂ`. -/
theorem surjective_inclusionInDoubleDual_complex [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] (W : Set E) [hW : IsBoundedDisk W] [Fact (Balanced ℂ W)]
    (hWc : IsWeaklyCompactSet W) :
    Function.Surjective (inclusionInDoubleDual ℂ (DavisFigielSpace W)) := by
  have : IsBoundedDisk (closure W) := hW.closure.isBoundedDisk
  have hWc_cl : IsCompact (toWeakSpace ℝ E '' closure W) := by
    rw [hW.convex.toWeakSpace_closure ℝ]
    exact (isCompact_closure_toWeakSpace_iff_real ℂ).1 ((isWeaklyCompactSet_iff W).1 hWc)
  let e : DavisFigielSpace W ≃L[ℝ] DavisFigielSpace (closure W) :=
    (congrOfGaugeEq W (closure W)
      (fun n x ↦ (davisFigielGauge_closure n x).symm)).toContinuousLinearEquiv
  exact (surjective_inclusionInDoubleDual_complex_iff_real (Y := DavisFigielSpace W)).2
    (e.surjective_inclusionInDoubleDual_iff.2
      (surjective_inclusionInDoubleDual (closure W) hWc_cl))

end DavisFigielSpace

end ComplexReflexivity

/-! ### Complex DFJP factorization theorems and concrete witness -/

section ComplexFactorization

universe u

/-- **Complex DFJP factorization theorem for weakly compact operators**: every weakly compact
continuous `ℂ`-linear operator `T : X →L[ℂ] E` from a complex seminormed space `X` into a
complex Banach space `E` factors as `J.comp S = T` through a reflexive complex Banach space `Y`
with `J : Y →L[ℂ] E` injective. -/
theorem davisFigiel_complex_factorization_of_isWeaklyCompact {X : Type*} {E : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : X →L[ℂ] E} (hT : T.IsWeaklyCompact) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y) (_ : CompleteSpace Y)
      (_ : Function.Surjective (inclusionInDoubleDual ℂ Y))
      (J : Y →L[ℂ] E) (S : X →L[ℂ] Y),
      Function.Injective J ∧ J.comp S = T := by
  let W₀ : Set E := T '' Metric.closedBall (0 : X) 1
  let W : Set E := closure W₀
  have hW₀_balC : Balanced ℂ W₀ := by
    rw [balanced_iff_smul_mem]; rintro c hc _ ⟨x, hx, rfl⟩
    refine ⟨c • x, ?_, map_smul T c x⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (norm_smul c x).le.trans ((mul_le_mul hc hx (norm_nonneg x) zero_le_one).trans_eq
      (one_mul 1))
  have hW₀_balR : Balanced ℝ W₀ := balanced_iff_smul_mem.mpr fun r hr _ hx ↦ by
    rw [← Complex.coe_smul]; exact hW₀_balC.smul_mem (by simpa using hr) hx
  have : IsBoundedDisk W :=
    { zero_mem := subset_closure ⟨0, mem_closedBall_self zero_le_one, map_zero T⟩
      balanced := hW₀_balR.closure
      convex := ((convex_closedBall (0 : X) 1).linear_image
        (T.toLinearMap.restrictScalars ℝ)).closure
      isVonNBounded := ((NormedSpace.isVonNBounded_iff ℝ).2
        (T.lipschitzWith.isBounded_image isBounded_closedBall)).closure }
  have : Fact (Balanced ℂ W) := ⟨hW₀_balC.closure⟩
  have hW_wc : IsWeaklyCompactSet W := isWeaklyCompactSet_closure.mpr
    ((isWeaklyCompactSet_iff W₀).mpr (ContinuousLinearMap.isWeaklyCompact_def.1 hT))
  have hcongr (n : ℕ) : ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 = (1 / 4 : ℝ) ^ n := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm n 2, pow_mul, one_div, inv_pow]
    norm_num
  have hgauge_bound (x : X) (n : ℕ) :
      davisFigielGauge W n (T x) ≤ ‖x‖ * (2 : ℝ) ^ (-(n : ℤ)) := by
    by_cases hx0 : ‖x‖ = 0
    · have hTx : T x = 0 := norm_le_zero_iff.1 ((T.le_opNorm x).trans_eq (by rw [hx0, mul_zero]))
      simp [hTx, hx0]
    · have hmem : ‖x‖⁻¹ • T x ∈ W := subset_closure ⟨‖x‖⁻¹ • x,
        by simp [norm_smul, inv_mul_cancel₀ hx0],
        by rw [← Complex.coe_smul, map_smul, Complex.coe_smul]⟩
      have hg := davisFigielGauge_le_two_pow_neg_of_mem n hmem
      rw [davisFigielGauge_smul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x))] at hg
      rwa [inv_mul_le_iff₀ ((norm_nonneg x).lt_of_ne' hx0)] at hg
  have hsum_geom (x : X) : Summable fun n : ℕ ↦ (‖x‖ * (2 : ℝ) ^ (-(n : ℤ))) ^ 2 :=
    ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (‖x‖ ^ 2)).congr fun n ↦ by rw [mul_pow, hcongr n]
  have hsum_S (x : X) : Summable fun n : ℕ ↦ davisFigielGauge W n (T x) ^ 2 :=
    (hsum_geom x).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦
      pow_le_pow_left₀ (davisFigielGauge_nonneg n _) (hgauge_bound x n) 2
  let S_lin : X →ₗ[ℂ] DavisFigielSpace W :=
    { toFun := fun x ↦ ⟨T x, hsum_S x⟩
      map_add' := fun x y ↦ DavisFigielSpace.ext (map_add T x y)
      map_smul' := fun c x ↦ DavisFigielSpace.ext (map_smul T c x) }
  let S : X →L[ℂ] DavisFigielSpace W := S_lin.mkContinuous 2 fun x ↦ by
    rw [DavisFigielSpace.norm_def, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have htsum_geom : ∑' n : ℕ, (‖x‖ * (2 : ℝ) ^ (-(n : ℤ))) ^ 2 = ‖x‖ ^ 2 * (4 / 3 : ℝ) := by
      simp_rw [mul_pow, hcongr, tsum_mul_left]
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hbound := (hsum_S x).tsum_le_tsum (fun n ↦ pow_le_pow_left₀
      (davisFigielGauge_nonneg n _) (hgauge_bound x n) 2) (hsum_geom x)
    change ∑' n : ℕ, davisFigielGauge W n (T x) ^ 2 ≤ (2 * ‖x‖) ^ 2
    nlinarith [sq_nonneg ‖x‖]
  refine ⟨DavisFigielSpace W, inferInstance, inferInstance, inferInstance,
    DavisFigielSpace.surjective_inclusionInDoubleDual_complex W hW_wc,
    davisFigielInclusionC W, S, davisFigielInclusionC_injective W, ?_⟩
  ext x; change davisFigielInclusionC W (S x) = T x; rw [davisFigielInclusionC_apply]; rfl

/-- **Complex DFJP factorization theorem for compact operators**: every compact `ℂ`-linear
operator `T : X →L[ℂ] E` from a complex seminormed space `X` into a complex Banach space `E`
factors as `J.comp S = T` through a reflexive complex Banach space `Y` with `J : Y →L[ℂ] E`
injective. -/
theorem davisFigiel_complex_factorization_of_isCompactOperator {X : Type*} {E : Type u}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : X →L[ℂ] E} (hT : IsCompactOperator T) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y) (_ : CompleteSpace Y)
      (_ : Function.Surjective (inclusionInDoubleDual ℂ Y))
      (J : Y →L[ℂ] E) (S : X →L[ℂ] Y),
      Function.Injective J ∧ J.comp S = T :=
  davisFigiel_complex_factorization_of_isWeaklyCompact hT.isWeaklyCompact

/-- Concrete nontrivial complex DFJP factorization witness: the nonzero rank-one projection
`T(x) = x₀ e₀` on the non-reflexive complex Banach space `ℓ¹(ℕ; ℂ)` is compact and factors
injectively through a reflexive complex Banach space `Y`. -/
theorem davisFigiel_complex_compact_witness_lp_one :
    let L := lp (fun _ : ℕ ↦ ℂ) 1
    let T : L →L[ℂ] L := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 0).smulRight (lp.single 1 0 (1 : ℂ))
    T ≠ 0 ∧ ¬ Function.Surjective (inclusionInDoubleDual ℂ L) ∧ IsCompactOperator T ∧
      ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y) (_ : CompleteSpace Y)
        (_ : Function.Surjective (inclusionInDoubleDual ℂ Y))
        (J : Y →L[ℂ] L) (S : L →L[ℂ] Y),
        Function.Injective J ∧ J.comp S = T := by
  intro L T
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have h1 : (T (lp.single 1 0 (1 : ℂ))) 0 = 0 := by
      simpa using congrArg (fun f : L →L[ℂ] L ↦ (f (lp.single 1 0 (1 : ℂ)) : ℕ → ℂ) 0) h0
    have h2 : (T (lp.single 1 0 (1 : ℂ))) 0 = (1 : ℂ) := by
      change ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 0 (lp.single (E := fun _ : ℕ ↦ ℂ) 1 0 (1 : ℂ))) •
        lp.single (E := fun _ : ℕ ↦ ℂ) 1 0 (1 : ℂ)) 0 = 1
      rw [lp.evalCLM_apply, lp.single_apply_self, one_smul, lp.single_apply_self]
    exact one_ne_zero (h2.symm.trans h1)
  have hT_comp : IsCompactOperator T := by
    refine (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).2 ?_
    let K : Set L := (fun t : ℂ ↦ t • lp.single (E := fun _ : ℕ ↦ ℂ) 1 0 1) ''
      Metric.closedBall 0 ‖lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 0‖
    refine ⟨K, (isCompact_closedBall _ _).image (continuous_id.smul continuous_const), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 0 x, mem_closedBall_zero_iff.2
      (((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 0).le_opNorm x).trans
        (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 hx))), rfl⟩
  exact ⟨hT_ne, lp.not_surjective_inclusionInDoubleDual_one, hT_comp,
    davisFigiel_complex_factorization_of_isCompactOperator hT_comp⟩

end ComplexFactorization

end NormedSpace
