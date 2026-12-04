/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Invex Sets and Preinvex Functions

Algebraic and geometric foundations for invex sets and preinvex (and preincave) functions over
ordered semirings, rings, and fields, together with exact bridges to Mathlib's `Convex`,
`ConvexOn`, and `ConcaveOn`:

1. **Core definitions**: `IsInvexAt`, `IsInvex`, `IsPreinvexOn`, and `IsPreincaveOn` with respect
   to a bifunction `η : E → E → E`, along with the canonical scaled-difference bifunctions
   `scaledDiffBifun` and `cosScaleBifun`.
2. **Interval characterizations and convexity bridges**: `[0, 1]`-parametrized characterizations
   (`isPreinvexOn_iff_Icc`, `isPreincaveOn_iff_Icc`, `IsPreinvexOn.le_sub_mul_add_mul`), exact
   equivalences with `Convex`, `ConvexOn`, and `ConcaveOn` when `η y x = y - x`, and preservation
   of convexity under scaled differences (`c ∈ [0, 1]`) and nonnegative cosine scalings
   (`0 ≤ Real.cos φ`).
3. **Geometry and closure calculus**: empty/univ/intersection closure of invex sets, segment and
   interval inclusions (`IsInvexAt.segment_subset`, `IsInvexAt.Icc_subset`,
   `IsInvexAt.uIcc_subset`, `IsInvex.Icc_subset`, `IsInvex.uIcc_subset`), closure of preinvexity
   under constants, addition, nonnegative scalar multiplication, pointwise supremum, congruence,
   restriction to invex subsets, negation duality, composition with monotone convex maps, real
   powers (`q ≥ 1`), and real-line chord bounds.
4. **Non-vacuity and sharpness witnesses**: a non-convex invex set `[-2, -1] ∪ [1, 2]` on `ℝ`, a
   non-convex preinvex function `x ↦ -|x|` on `ℝ`, and sharp cosine-scaling thresholds on `[0, 1]`
   showing invexity fails for `cos φ < 0` (in particular `φ = π`) and preinvexity of `id` fails
   whenever `cos φ ≠ 1`.

## Main declarations

* Core definitions & simp API: `IsInvexAt`, `IsInvex`, `IsPreinvexOn`, `IsPreincaveOn`,
  `scaledDiffBifun`, `cosScaleBifun`, `isInvexAt_iff`, `isInvex_iff`, `isPreinvexOn_iff`,
  `isPreincaveOn_iff`, `scaledDiffBifun_apply`, `cosScaleBifun_apply`,
  `cosScaleBifun_eq_scaledDiffBifun`, `scaledDiffBifun_one`, `scaledDiffBifun_zero`,
  `cosScaleBifun_zero`, `isPreinvexOn_iff_Icc`, `isPreincaveOn_iff_Icc`,
  `IsPreinvexOn.le_sub_mul_add_mul`.
* Bridges to `Convex` / `ConvexOn` / `ConcaveOn`: `isInvex_sub_iff_convex`,
  `isPreinvexOn_sub_iff_convexOn`, `isPreincaveOn_sub_iff_concaveOn`,
  `isInvex_scaledDiffBifun_one_iff_convex`, `isPreinvexOn_scaledDiffBifun_one_iff_convexOn`,
  `isInvex_cosScaleBifun_zero_iff_convex`, `isPreinvexOn_cosScaleBifun_zero_iff_convexOn`,
  `Convex.isInvex_scaledDiffBifun`, `Convex.isInvex_cosScaleBifun`.
* Geometry & closure: `isInvex_empty`, `isInvex_univ`, `isInvex_inter`, `isInvex_iInter`,
  `isInvex_sInter`, `IsInvexAt.segment_subset`, `IsInvexAt.Icc_subset`, `IsInvexAt.uIcc_subset`,
  `IsInvex.Icc_subset`, `IsInvex.uIcc_subset`, `IsPreinvexOn.const`, `IsPreinvexOn.add`,
  `IsPreinvexOn.smul`, `IsPreinvexOn.sup`, `IsPreinvexOn.congr`, `IsPreinvexOn.mono_set`,
  `isPreincaveOn_neg_iff`, `isPreinvexOn_neg_iff`, `IsPreinvexOn.comp_convexOn_monotoneOn`,
  `IsPreinvexOn.rpow`, `IsPreinvexOn.abs_rpow`, `IsPreinvexOn.apply_add_mul_le`,
  `IsPreinvexOn.le_chord_of_mem_Icc`.
* Witnesses: `exists_isInvex_not_convex_Icc_union`, `exists_isPreinvexOn_neg_abs_not_convexOn`,
  `isInvex_cosScaleBifun_Icc_zero_one_iff`, `not_isInvex_cosScaleBifun_pi_Icc`,
  `isPreinvexOn_cosScaleBifun_Icc_zero_one_id_iff`,
  `not_isPreinvexOn_cosScaleBifun_Icc_zero_one_id`.
-/

@[expose] public section

open Set

/-! ### Core definitions -/

section CoreDefs

variable (𝕜 : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]

/-- A set `s` is invex at a basepoint `x` with respect to a bifunction `η : E → E → E` over `𝕜`
if for every `y ∈ s` and every scalar `t` with `0 ≤ t ≤ 1`, the point `x + t • η y x` lies in
`s`. -/
def IsInvexAt (η : E → E → E) (x : E) (s : Set E) : Prop :=
  ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : 𝕜⦄, 0 ≤ t → t ≤ 1 → x + t • η y x ∈ s

/-- A set `s` is invex with respect to a bifunction `η : E → E → E` over `𝕜` if it is invex at
every point `x ∈ s`. -/
def IsInvex (η : E → E → E) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → IsInvexAt 𝕜 η x s

variable {β : Type*} [AddCommMonoid β] [PartialOrder β] [Module 𝕜 β]

/-- A function `f : E → β` is preinvex on `s` with respect to `η : E → E → E` over `𝕜` if `s` is
invex with respect to `η` and `f (x + b • η y x) ≤ a • f x + b • f y` for all `x, y ∈ s` and
nonnegative `a, b : 𝕜` with `a + b = 1`. -/
def IsPreinvexOn (η : E → E → E) (s : Set E) (f : E → β) : Prop :=
  IsInvex 𝕜 η s ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : 𝕜⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (x + b • η y x) ≤ a • f x + b • f y

/-- A function `f : E → β` is preincave on `s` with respect to `η : E → E → E` over `𝕜` if `s` is
invex with respect to `η` and `a • f x + b • f y ≤ f (x + b • η y x)` for all `x, y ∈ s` and
nonnegative `a, b : 𝕜` with `a + b = 1`. -/
def IsPreincaveOn (η : E → E → E) (s : Set E) (f : E → β) : Prop :=
  IsInvex 𝕜 η s ∧
    ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : 𝕜⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • f x + b • f y ≤ f (x + b • η y x)

end CoreDefs

section Bifunctions

/-- The scalar-scaled difference bifunction `(v, u) ↦ c • (v - u)`. -/
def scaledDiffBifun {𝕜 E : Type*} [Sub E] [SMul 𝕜 E] (c : 𝕜) (v u : E) : E :=
  c • (v - u)

/-- The cosine-scaled difference bifunction `(v, u) ↦ Real.cos φ • (v - u)`. -/
noncomputable def cosScaleBifun {E : Type*} [AddCommMonoid E] [Sub E] [Module ℝ E]
    (φ : ℝ) (v u : E) : E :=
  Real.cos φ • (v - u)

@[simp]
theorem scaledDiffBifun_apply {𝕜 E : Type*} [Sub E] [SMul 𝕜 E] (c : 𝕜) (v u : E) :
    scaledDiffBifun c v u = c • (v - u) :=
  rfl

@[simp]
theorem cosScaleBifun_apply {E : Type*} [AddCommMonoid E] [Sub E] [Module ℝ E]
    (φ : ℝ) (v u : E) :
    cosScaleBifun φ v u = Real.cos φ • (v - u) :=
  rfl

/-- `cosScaleBifun φ` coincides with `scaledDiffBifun (Real.cos φ)`. -/
theorem cosScaleBifun_eq_scaledDiffBifun {E : Type*} [AddCommMonoid E] [Sub E] [Module ℝ E]
    (φ : ℝ) :
    (cosScaleBifun φ : E → E → E) = scaledDiffBifun (Real.cos φ) :=
  rfl

@[simp]
theorem scaledDiffBifun_one {𝕜 E : Type*} [Monoid 𝕜] [Sub E] [MulAction 𝕜 E] :
    (scaledDiffBifun (1 : 𝕜) : E → E → E) = (· - ·) := by
  ext v u
  exact one_smul 𝕜 (v - u)

@[simp]
theorem scaledDiffBifun_zero {𝕜 E : Type*} [Zero 𝕜] [Zero E] [Sub E] [SMulWithZero 𝕜 E] :
    (scaledDiffBifun (0 : 𝕜) : E → E → E) = fun _ _ ↦ 0 := by
  ext v u
  exact zero_smul 𝕜 (v - u)

@[simp]
theorem cosScaleBifun_zero {E : Type*} [AddCommMonoid E] [Sub E] [Module ℝ E] :
    (cosScaleBifun (0 : ℝ) : E → E → E) = (· - ·) := by
  ext v u
  simp [cosScaleBifun]

end Bifunctions

/-! ### Basic characterizations and accessors -/

section BasicAPI

variable {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
variable {η : E → E → E} {x : E} {s : Set E}

theorem isInvexAt_iff :
    IsInvexAt 𝕜 η x s ↔ ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : 𝕜⦄, 0 ≤ t → t ≤ 1 → x + t • η y x ∈ s :=
  Iff.rfl

theorem isInvex_iff : IsInvex 𝕜 η s ↔ ∀ ⦃x⦄, x ∈ s → IsInvexAt 𝕜 η x s :=
  Iff.rfl

/-- Extract point-invexity at `x ∈ s` from invexity of `s`. -/
theorem IsInvex.isInvexAt (hs : IsInvex 𝕜 η s) (hx : x ∈ s) : IsInvexAt 𝕜 η x s :=
  hs hx

variable {β : Type*} [AddCommMonoid β] [PartialOrder β] [Module 𝕜 β] {f : E → β}

theorem isPreinvexOn_iff :
    IsPreinvexOn 𝕜 η s f ↔
      IsInvex 𝕜 η s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : 𝕜⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (x + b • η y x) ≤ a • f x + b • f y :=
  Iff.rfl

theorem isPreincaveOn_iff :
    IsPreincaveOn 𝕜 η s f ↔
      IsInvex 𝕜 η s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : 𝕜⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • f x + b • f y ≤ f (x + b • η y x) :=
  Iff.rfl

/-- A preinvex function on `s` has an invex domain `s`. -/
theorem IsPreinvexOn.isInvex (hf : IsPreinvexOn 𝕜 η s f) : IsInvex 𝕜 η s :=
  hf.1

/-- A preincave function on `s` has an invex domain `s`. -/
theorem IsPreincaveOn.isInvex (hf : IsPreincaveOn 𝕜 η s f) : IsInvex 𝕜 η s :=
  hf.1

end BasicAPI

section RingIntervalAPI

variable {𝕜 : Type*} [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
variable {β : Type*} [AddCommMonoid β] [PartialOrder β] [Module 𝕜 β]
variable {η : E → E → E} {s : Set E} {f : E → β}

/-- Over an ordered ring, preinvexity is equivalent to the one-parameter inequality
`f (x + t • η y x) ≤ (1 - t) • f x + t • f y` for `t ∈ [0, 1]`. -/
theorem isPreinvexOn_iff_Icc :
    IsPreinvexOn 𝕜 η s f ↔
      IsInvex 𝕜 η s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : 𝕜⦄, t ∈ Icc (0 : 𝕜) 1 →
          f (x + t • η y x) ≤ (1 - t) • f x + t • f y := by
  refine ⟨fun hf ↦ ⟨hf.1, fun x hx y hy t ht ↦ ?_⟩,
    fun hf ↦ ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · exact hf.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  · have hb1 : b ≤ 1 := hab ▸ le_add_of_nonneg_left ha
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha_eq]
    exact hf.2 hx hy ⟨hb, hb1⟩

/-- Over an ordered ring, preincavity is equivalent to the one-parameter inequality
`(1 - t) • f x + t • f y ≤ f (x + t • η y x)` for `t ∈ [0, 1]`. -/
theorem isPreincaveOn_iff_Icc :
    IsPreincaveOn 𝕜 η s f ↔
      IsInvex 𝕜 η s ∧
        ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : 𝕜⦄, t ∈ Icc (0 : 𝕜) 1 →
          (1 - t) • f x + t • f y ≤ f (x + t • η y x) := by
  refine ⟨fun hf ↦ ⟨hf.1, fun x hx y hy t ht ↦ ?_⟩,
    fun hf ↦ ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  · exact hf.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  · have hb1 : b ≤ 1 := hab ▸ le_add_of_nonneg_left ha
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha_eq]
    exact hf.2 hx hy ⟨hb, hb1⟩

end RingIntervalAPI

/-- Real-valued preinvex inequality in explicit `(1 - t) * f x + t * f y` form for `t ∈ [0, 1]`. -/
theorem IsPreinvexOn.le_sub_mul_add_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {η : E → E → E} {s : Set E} {f : E → ℝ} (hf : IsPreinvexOn ℝ η s f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (x + t • η y x) ≤ (1 - t) * f x + t * f y := by
  simpa only [smul_eq_mul] using (isPreinvexOn_iff_Icc.mp hf).2 hx hy ⟨ht0, ht1⟩

/-! ### Exact bridges to `Convex`, `ConvexOn`, and `ConcaveOn` -/

section ConvexBridge

private lemma add_smul_sub_eq_combo {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (t : 𝕜) (x y : E) : x + t • (y - x) = (1 - t) • x + t • y := by
  rw [sub_smul, one_smul, smul_sub]
  abel

section OrderedRingAdd

variable {𝕜 : Type*} [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E]
variable {s : Set E}

/-- Invexity with respect to the difference bifunction `(y, x) ↦ y - x` is equivalent to
convexity. -/
theorem isInvex_sub_iff_convex : IsInvex 𝕜 (· - ·) s ↔ Convex 𝕜 s := by
  rw [convex_iff_add_mem]
  refine ⟨fun hs x hx y hy a b ha hb hab ↦ ?_, fun hs x hx y hy t ht0 ht1 ↦ ?_⟩
  · have hb1 : b ≤ 1 := hab ▸ le_add_of_nonneg_left ha
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha_eq, ← add_smul_sub_eq_combo]
    exact hs hx hy hb hb1
  · rw [add_smul_sub_eq_combo]
    exact hs hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Invexity with respect to `scaledDiffBifun 1` is equivalent to convexity. -/
theorem isInvex_scaledDiffBifun_one_iff_convex :
    IsInvex 𝕜 (scaledDiffBifun (1 : 𝕜)) s ↔ Convex 𝕜 s := by
  rw [scaledDiffBifun_one, isInvex_sub_iff_convex]

variable {β : Type*} [AddCommMonoid β] [PartialOrder β] [Module 𝕜 β] {f : E → β}

/-- Preinvexity with respect to `(y, x) ↦ y - x` is equivalent to `ConvexOn`. -/
theorem isPreinvexOn_sub_iff_convexOn : IsPreinvexOn 𝕜 (· - ·) s f ↔ ConvexOn 𝕜 s f := by
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨isInvex_sub_iff_convex.mp hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    have hpt : a • x + b • y = x + b • (y - x) := by
      rw [ha_eq, add_smul_sub_eq_combo]
    rw [hpt]
    exact hf hx hy ha hb hab
  · rintro ⟨hs, hf⟩
    refine ⟨isInvex_sub_iff_convex.mpr hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    have hpt : x + b • (y - x) = a • x + b • y := by
      rw [ha_eq, add_smul_sub_eq_combo]
    rw [hpt]
    exact hf hx hy ha hb hab

/-- Preincavity with respect to `(y, x) ↦ y - x` is equivalent to `ConcaveOn`. -/
theorem isPreincaveOn_sub_iff_concaveOn : IsPreincaveOn 𝕜 (· - ·) s f ↔ ConcaveOn 𝕜 s f := by
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨isInvex_sub_iff_convex.mp hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    have hpt : a • x + b • y = x + b • (y - x) := by
      rw [ha_eq, add_smul_sub_eq_combo]
    rw [hpt]
    exact hf hx hy ha hb hab
  · rintro ⟨hs, hf⟩
    refine ⟨isInvex_sub_iff_convex.mpr hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    have hpt : x + b • (y - x) = a • x + b • y := by
      rw [ha_eq, add_smul_sub_eq_combo]
    rw [hpt]
    exact hf hx hy ha hb hab

/-- Preinvexity with respect to `scaledDiffBifun 1` is equivalent to `ConvexOn`. -/
theorem isPreinvexOn_scaledDiffBifun_one_iff_convexOn :
    IsPreinvexOn 𝕜 (scaledDiffBifun (1 : 𝕜)) s f ↔ ConvexOn 𝕜 s f := by
  rw [scaledDiffBifun_one, isPreinvexOn_sub_iff_convexOn]

end OrderedRingAdd

section OrderedRingScale

variable {𝕜 : Type*} [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E]

/-- Every convex set is invex with respect to `scaledDiffBifun c` whenever `c ∈ [0, 1]`. -/
theorem Convex.isInvex_scaledDiffBifun {s : Set E} (hs : Convex 𝕜 s) {c : 𝕜}
    (hc : c ∈ Icc (0 : 𝕜) 1) : IsInvex 𝕜 (scaledDiffBifun c) s := by
  intro x hx y hy t ht0 ht1
  have htc0 : 0 ≤ t * c := mul_nonneg ht0 hc.1
  have htc1 : t * c ≤ 1 :=
    (mul_le_mul_of_nonneg_right ht1 hc.1).trans (by simpa only [one_mul] using hc.2)
  rw [scaledDiffBifun_apply, smul_smul, add_smul_sub_eq_combo]
  exact hs hx hy (sub_nonneg.mpr htc1) htc0 (sub_add_cancel 1 (t * c))

end OrderedRingScale

section RealCosBridge

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}

/-- Invexity with respect to `cosScaleBifun 0` is equivalent to real convexity. -/
theorem isInvex_cosScaleBifun_zero_iff_convex :
    IsInvex ℝ (cosScaleBifun (0 : ℝ)) s ↔ Convex ℝ s := by
  rw [cosScaleBifun_zero, isInvex_sub_iff_convex]

/-- Preinvexity with respect to `cosScaleBifun 0` is equivalent to real `ConvexOn`. -/
theorem isPreinvexOn_cosScaleBifun_zero_iff_convexOn {β : Type*} [AddCommMonoid β]
    [PartialOrder β] [Module ℝ β] {f : E → β} :
    IsPreinvexOn ℝ (cosScaleBifun (0 : ℝ)) s f ↔ ConvexOn ℝ s f := by
  rw [cosScaleBifun_zero, isPreinvexOn_sub_iff_convexOn]

/-- Every real convex set is invex with respect to `cosScaleBifun φ` whenever `0 ≤ Real.cos φ`. -/
theorem Convex.isInvex_cosScaleBifun (hs : Convex ℝ s) {φ : ℝ} (hφ : 0 ≤ Real.cos φ) :
    IsInvex ℝ (cosScaleBifun φ) s := by
  rw [cosScaleBifun_eq_scaledDiffBifun]
  exact hs.isInvex_scaledDiffBifun ⟨hφ, Real.cos_le_one φ⟩

end RealCosBridge

end ConvexBridge

/-! ### Set geometry and intersection closure -/

section SetGeometry

section BasicClosure

variable {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
variable {η : E → E → E}

/-- The empty set is invex for every bifunction `η`. -/
@[simp]
theorem isInvex_empty : IsInvex 𝕜 η (∅ : Set E) :=
  fun _ hx ↦ hx.elim

/-- The universal set is invex for every bifunction `η`. -/
@[simp]
theorem isInvex_univ : IsInvex 𝕜 η (Set.univ : Set E) :=
  fun _ _ _ _ _ _ _ ↦ trivial

/-- The intersection of two `η`-invex sets is `η`-invex. -/
theorem isInvex_inter {s t : Set E} (hs : IsInvex 𝕜 η s) (ht : IsInvex 𝕜 η t) :
    IsInvex 𝕜 η (s ∩ t) :=
  fun _ hx _ hy _ ht0 ht1 ↦ ⟨hs hx.1 hy.1 ht0 ht1, ht hx.2 hy.2 ht0 ht1⟩

/-- Any arbitrary intersection of `η`-invex sets is `η`-invex. -/
theorem isInvex_sInter {S : Set (Set E)} (h : ∀ s ∈ S, IsInvex 𝕜 η s) :
    IsInvex 𝕜 η (⋂₀ S) :=
  fun _ hx _ hy _ ht0 ht1 s hs ↦ h s hs (hx s hs) (hy s hs) ht0 ht1

/-- Any indexed intersection of `η`-invex sets is `η`-invex. -/
theorem isInvex_iInter {ι : Sort*} {s : ι → Set E} (h : ∀ i, IsInvex 𝕜 η (s i)) :
    IsInvex 𝕜 η (⋂ i, s i) :=
  sInter_range s ▸ isInvex_sInter (forall_mem_range.mpr h)

end BasicClosure

section SegmentInclusion

variable {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
variable {η : E → E → E} {s : Set E}

/-- If `s` is invex at `x` with respect to `η` and `y ∈ s`, then the closed segment from `x` to
`x + η y x` is contained in `s`. -/
theorem IsInvexAt.segment_subset {x y : E} (hx : IsInvexAt 𝕜 η x s) (hy : y ∈ s) :
    segment 𝕜 x (x + η y x) ⊆ s := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  have hb1 : b ≤ 1 := hab ▸ le_add_of_nonneg_left ha
  have hpt : a • x + b • (x + η y x) = x + b • η y x := by
    rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul]
  rw [hpt]
  exact hx hy hb hb1

end SegmentInclusion

section OrderedFieldIntervals

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {η : 𝕜 → 𝕜 → 𝕜} {s : Set 𝕜}

/-- If `s ⊆ 𝕜` is invex at `x` with respect to `η`, `y ∈ s`, and `0 ≤ η y x`, then the closed
interval `[x, x + η y x]` is contained in `s`. -/
theorem IsInvexAt.Icc_subset {x y : 𝕜} (hx : IsInvexAt 𝕜 η x s) (hy : y ∈ s)
    (hη : 0 ≤ η y x) : Icc x (x + η y x) ⊆ s := by
  rw [← segment_eq_Icc (le_add_of_nonneg_right hη)]
  exact hx.segment_subset hy

/-- If `s ⊆ 𝕜` is invex at `x` with respect to `η` and `y ∈ s`, then the unordered closed interval
`uIcc x (x + η y x)` is contained in `s`. -/
theorem IsInvexAt.uIcc_subset {x y : 𝕜} (hx : IsInvexAt 𝕜 η x s) (hy : y ∈ s) :
    uIcc x (x + η y x) ⊆ s := by
  rw [← segment_eq_uIcc]
  exact hx.segment_subset hy

/-- If `s ⊆ 𝕜` is invex with respect to `η`, `x, y ∈ s`, and `0 ≤ η y x`, then the closed interval
`[x, x + η y x]` is contained in `s`. -/
theorem IsInvex.Icc_subset (hs : IsInvex 𝕜 η s) {x y : 𝕜} (hx : x ∈ s) (hy : y ∈ s)
    (hη : 0 ≤ η y x) : Icc x (x + η y x) ⊆ s :=
  (hs hx).Icc_subset hy hη

/-- If `s ⊆ 𝕜` is invex with respect to `η` and `x, y ∈ s`, then the unordered closed interval
`uIcc x (x + η y x)` is contained in `s`. -/
theorem IsInvex.uIcc_subset (hs : IsInvex 𝕜 η s) {x y : 𝕜} (hx : x ∈ s) (hy : y ∈ s) :
    uIcc x (x + η y x) ⊆ s :=
  (hs hx).uIcc_subset hy

end OrderedFieldIntervals

end SetGeometry

/-! ### Closure rules for preinvex functions -/

section PreinvexClosure

section SemiringClosure

variable {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
variable {η : E → E → E} {s : Set E}

/-- Every constant function on an `η`-invex set is `η`-preinvex. -/
theorem IsPreinvexOn.const {β : Type*} [AddCommMonoid β] [PartialOrder β] [Module 𝕜 β]
    (hs : IsInvex 𝕜 η s) (c : β) : IsPreinvexOn 𝕜 η s (fun _ ↦ c) :=
  ⟨hs, fun _ _ _ _ a b _ _ hab ↦ by rw [← add_smul, hab, one_smul]⟩

/-- The sum of two `η`-preinvex functions on `s` is `η`-preinvex on `s`. -/
theorem IsPreinvexOn.add {β : Type*} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] {f g : E → β} (hf : IsPreinvexOn 𝕜 η s f) (hg : IsPreinvexOn 𝕜 η s g) :
    IsPreinvexOn 𝕜 η s (f + g) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    calc
      (f + g) (x + b • η y x) = f (x + b • η y x) + g (x + b • η y x) := rfl
      _ ≤ (a • f x + b • f y) + (a • g x + b • g y) :=
        add_le_add (hf.2 hx hy ha hb hab) (hg.2 hx hy ha hb hab)
      _ = a • (f + g) x + b • (f + g) y := by
        rw [add_add_add_comm, ← smul_add, ← smul_add]; rfl⟩

/-- The pointwise supremum of two `η`-preinvex functions on `s` is `η`-preinvex on `s`. -/
theorem IsPreinvexOn.sup {β : Type*} [AddCommMonoid β] [SemilatticeSup β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] [PosSMulMono 𝕜 β] {f g : E → β}
    (hf : IsPreinvexOn 𝕜 η s f) (hg : IsPreinvexOn 𝕜 η s g) :
    IsPreinvexOn 𝕜 η s (f ⊔ g) :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb hab ↦ sup_le
    ((hf.2 hx hy ha hb hab).trans <|
      add_le_add (smul_le_smul_of_nonneg_left le_sup_left ha)
        (smul_le_smul_of_nonneg_left le_sup_left hb))
    ((hg.2 hx hy ha hb hab).trans <|
      add_le_add (smul_le_smul_of_nonneg_left le_sup_right ha)
        (smul_le_smul_of_nonneg_left le_sup_right hb))⟩

/-- Restricting an `η`-preinvex function to an `η`-invex subset preserves preinvexity. -/
theorem IsPreinvexOn.mono_set {β : Type*} [AddCommMonoid β] [PartialOrder β] [Module 𝕜 β]
    {f : E → β} {t : Set E} (hf : IsPreinvexOn 𝕜 η s f) (hts : t ⊆ s) (ht : IsInvex 𝕜 η t) :
    IsPreinvexOn 𝕜 η t f :=
  ⟨ht, fun _ hx _ hy _ _ ha hb hab ↦ hf.2 (hts hx) (hts hy) ha hb hab⟩

/-- Negating a function interchanges preinvexity and preincavity. -/
@[simp]
theorem isPreincaveOn_neg_iff {β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] {f : E → β} :
    IsPreincaveOn 𝕜 η s (-f) ↔ IsPreinvexOn 𝕜 η s f := by
  constructor
  · rintro ⟨hs, hf⟩
    refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hf hx hy ha hb hab
    rw [← neg_le_neg_iff]
    simpa only [Pi.neg_apply, neg_add, smul_neg] using h
  · rintro ⟨hs, hf⟩
    refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hf hx hy ha hb hab
    rw [← neg_le_neg_iff]
    simpa only [Pi.neg_apply, neg_add, smul_neg, neg_neg] using h

/-- Negating a function interchanges preincavity and preinvexity. -/
@[simp]
theorem isPreinvexOn_neg_iff {β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] {f : E → β} :
    IsPreinvexOn 𝕜 η s (-f) ↔ IsPreincaveOn 𝕜 η s f := by
  rw [← isPreincaveOn_neg_iff, neg_neg]

end SemiringClosure

section CommSemiringClosure

variable {𝕜 : Type*} [CommSemiring 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
variable {β : Type*} [AddCommMonoid β] [PartialOrder β] [Module 𝕜 β] [PosSMulMono 𝕜 β]
variable {η : E → E → E} {s : Set E} {f : E → β}

/-- Scaling an `η`-preinvex function by a nonnegative scalar preserves preinvexity. -/
theorem IsPreinvexOn.smul (hf : IsPreinvexOn 𝕜 η s f) {c : 𝕜} (hc : 0 ≤ c) :
    IsPreinvexOn 𝕜 η s (fun x ↦ c • f x) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    calc
      c • f (x + b • η y x) ≤ c • (a • f x + b • f y) :=
        smul_le_smul_of_nonneg_left (hf.2 hx hy ha hb hab) hc
      _ = a • (c • f x) + b • (c • f y) := by
        rw [smul_add, smul_comm c a, smul_comm c b]⟩

end CommSemiringClosure

section OrderedSemiringClosure

variable {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
variable {E : Type*} [AddCommMonoid E] [Module 𝕜 E]
variable {η : E → E → E} {s : Set E}

/-- Congruence of preinvexity for functions agreeing on `s`. -/
theorem IsPreinvexOn.congr {β : Type*} [AddCommMonoid β] [PartialOrder β] [Module 𝕜 β]
    {f g : E → β} (hf : IsPreinvexOn 𝕜 η s f) (hfg : EqOn f g s) :
    IsPreinvexOn 𝕜 η s g :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    have hb1 : b ≤ 1 := hab ▸ le_add_of_nonneg_left ha
    have hmem : x + b • η y x ∈ s := hf.1 hx hy hb hb1
    rw [← hfg hmem, ← hfg hx, ← hfg hy]
    exact hf.2 hx hy ha hb hab⟩

/-- Composing an `η`-preinvex function `f` mapping `s` into `t` with a monotone convex function
`g` on `t` yields an `η`-preinvex function on `s`. -/
theorem IsPreinvexOn.comp_convexOn_monotoneOn {β α : Type*}
    [AddCommMonoid β] [PartialOrder β] [Module 𝕜 β]
    [AddCommMonoid α] [PartialOrder α] [Module 𝕜 α]
    {f : E → β} {g : β → α} {t : Set β}
    (hf : IsPreinvexOn 𝕜 η s f) (hg : ConvexOn 𝕜 t g) (hgm : MonotoneOn g t)
    (hft : MapsTo f s t) :
    IsPreinvexOn 𝕜 η s (g ∘ f) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    have hb1 : b ≤ 1 := hab ▸ le_add_of_nonneg_left ha
    have hmem : x + b • η y x ∈ s := hf.1 hx hy hb hb1
    exact (hgm (hft hmem) (hg.1 (hft hx) (hft hy) ha hb hab) (hf.2 hx hy ha hb hab)).trans
      (hg.2 (hft hx) (hft hy) ha hb hab)⟩

end OrderedSemiringClosure

section RealPowersAndChord

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
variable {η : E → E → E} {s : Set E}

/-- If `f : E → ℝ` is nonnegative and `η`-preinvex on `s`, then `x ↦ (f x) ^ q` is `η`-preinvex
on `s` for every real exponent `q ≥ 1`. -/
theorem IsPreinvexOn.rpow {f : E → ℝ} (hf : IsPreinvexOn ℝ η s f)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) {q : ℝ} (hq : 1 ≤ q) :
    IsPreinvexOn ℝ η s (fun x ↦ (f x) ^ q) :=
  hf.comp_convexOn_monotoneOn (convexOn_rpow hq)
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (zero_le_one.trans hq)) hf0

/-- If `x ↦ |f x|` is `η`-preinvex on `s`, then `x ↦ |f x| ^ q` is `η`-preinvex on `s` for every
real exponent `q ≥ 1`. -/
theorem IsPreinvexOn.abs_rpow {f : E → ℝ} (hf : IsPreinvexOn ℝ η s (fun x ↦ |f x|))
    {q : ℝ} (hq : 1 ≤ q) :
    IsPreinvexOn ℝ η s (fun x ↦ |f x| ^ q) :=
  hf.rpow (fun x _ ↦ abs_nonneg (f x)) hq

/-- Real-line preinvexity endpoint bound `f (x + t * η y x) ≤ (1 - t) * f x + t * f y` for
`t ∈ [0, 1]`. -/
theorem IsPreinvexOn.apply_add_mul_le {η : ℝ → ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPreinvexOn ℝ η s f) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (x + t * η y x) ≤ (1 - t) * f x + t * f y :=
  hf.le_sub_mul_add_mul hx hy ht0 ht1

/-- Real-line chord bound on `[x, x + η y x]` when `0 < η y x`: every `z ∈ [x, x + η y x]`
satisfies `f z ≤ ((x + η y x - z) / η y x) * f x + ((z - x) / η y x) * f y`. -/
theorem IsPreinvexOn.le_chord_of_mem_Icc {η : ℝ → ℝ → ℝ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPreinvexOn ℝ η s f) {x y z : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hη : 0 < η y x) (hz : z ∈ Icc x (x + η y x)) :
    f z ≤ ((x + η y x - z) / η y x) * f x + ((z - x) / η y x) * f y := by
  set t : ℝ := (z - x) / η y x
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) hη.le
  have ht1 : t ≤ 1 := (div_le_one hη).mpr (sub_le_iff_le_add'.mpr hz.2)
  have h1t : 1 - t = (x + η y x - z) / η y x := by
    have hne : η y x ≠ 0 := hη.ne'
    dsimp only [t]
    field_simp
    ring
  have hz_eq : x + t * η y x = z := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ hη.ne']
    ring
  simpa only [hz_eq, h1t] using hf.apply_add_mul_le hx hy ht0 ht1

end RealPowersAndChord

end PreinvexClosure

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity of invexity beyond convexity: the disconnected set `[-2, -1] ∪ [1, 2] ⊆ ℝ` is
invex with respect to a piecewise difference bifunction, yet not convex. -/
theorem exists_isInvex_not_convex_Icc_union :
    ∃ η : ℝ → ℝ → ℝ,
      IsInvex ℝ η (Icc (-2 : ℝ) (-1) ∪ Icc 1 2) ∧
        ¬ Convex ℝ (Icc (-2 : ℝ) (-1) ∪ Icc 1 2) := by
  let η : ℝ → ℝ → ℝ := fun y x ↦
    if (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) then y - x else 0
  refine ⟨η, ?_, ?_⟩
  · intro x hx y hy t ht0 ht1
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · have hcond : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := Or.inr ⟨by linarith, by linarith⟩
      have hη : η y x = y - x := by simp only [η, hcond, ↓reduceIte]
      rw [hη, smul_eq_mul]
      left
      exact ⟨by nlinarith, by nlinarith⟩
    · have hcond : ¬ ((0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) := by
        rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
      have hη : η y x = 0 := by simp only [η, hcond, ↓reduceIte]
      rw [hη, smul_zero, add_zero]
      exact Or.inl ⟨hx1, hx2⟩
    · have hcond : ¬ ((0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) := by
        rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
      have hη : η y x = 0 := by simp only [η, hcond, ↓reduceIte]
      rw [hη, smul_zero, add_zero]
      exact Or.inr ⟨hx1, hx2⟩
    · have hcond : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := Or.inl ⟨by linarith, by linarith⟩
      have hη : η y x = y - x := by simp only [η, hcond, ↓reduceIte]
      rw [hη, smul_eq_mul]
      right
      exact ⟨by nlinarith, by nlinarith⟩
  · intro hconv
    have h0 : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) ∈
        Icc (-2 : ℝ) (-1) ∪ Icc 1 2 := by
      refine hconv (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inr ⟨by norm_num, by norm_num⟩)
        (by norm_num) (by norm_num) (by norm_num)
    have hval : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
    rw [hval] at h0
    rcases h0 with ⟨_, hle⟩ | ⟨hle, _⟩ <;> linarith

/-- Non-vacuity of preinvexity beyond convexity: `x ↦ -|x|` is preinvex on `ℝ` with respect to
the Weir–Mond piecewise bifunction, yet not convex on `ℝ`. -/
theorem exists_isPreinvexOn_neg_abs_not_convexOn :
    ∃ η : ℝ → ℝ → ℝ,
      IsPreinvexOn ℝ η Set.univ (fun x : ℝ ↦ -|x|) ∧
        ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ -|x|) := by
  let η : ℝ → ℝ → ℝ := fun y x ↦
    if (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) then y - x else -y - x
  refine ⟨η, isPreinvexOn_iff_Icc.mpr ⟨isInvex_univ, ?_⟩, ?_⟩
  · intro x _ y _ t ⟨ht0, ht1⟩
    simp only [smul_eq_mul]
    by_cases hcond : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)
    · have hη : η y x = y - x := by simp only [η, hcond, ↓reduceIte]
      rw [hη]
      rcases hcond with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [abs_of_nonneg hx, abs_of_nonneg hy,
          abs_of_nonneg (show 0 ≤ x + t * (y - x) by nlinarith)]
        linarith
      · rw [abs_of_nonpos hx, abs_of_nonpos hy,
          abs_of_nonpos (show x + t * (y - x) ≤ 0 by nlinarith)]
        linarith
    · have hη : η y x = -y - x := by simp only [η, hcond, ↓reduceIte]
      rw [hη]
      rcases lt_or_ge 0 x with hx | hx
      · have hy : y < 0 := lt_of_not_ge fun hy0 ↦ hcond (Or.inl ⟨hx.le, hy0⟩)
        rw [abs_of_pos hx, abs_of_neg hy,
          abs_of_nonneg (show 0 ≤ x + t * (-y - x) by nlinarith)]
        linarith
      · have hx' : x < 0 := lt_of_le_of_ne hx fun hx0 ↦
          (le_total 0 y).elim
            (fun hy0 ↦ hcond (Or.inl ⟨hx0.symm.le, hy0⟩))
            (fun hy0 ↦ hcond (Or.inr ⟨hx0.le, hy0⟩))
        have hy : 0 < y := lt_of_not_ge fun hy0 ↦ hcond (Or.inr ⟨hx'.le, hy0⟩)
        rw [abs_of_neg hx', abs_of_pos hy,
          abs_of_nonpos (show x + t * (-y - x) ≤ 0 by nlinarith)]
        linarith
  · intro hconv
    have h := hconv.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num at h

/-- Sharpness of the nonnegative cosine threshold for invexity: the convex interval `[0, 1]` is
invex with respect to `cosScaleBifun φ` if and only if `0 ≤ Real.cos φ`. -/
theorem isInvex_cosScaleBifun_Icc_zero_one_iff {φ : ℝ} :
    IsInvex ℝ (cosScaleBifun φ) (Icc (0 : ℝ) 1) ↔ 0 ≤ Real.cos φ := by
  refine ⟨fun h ↦ ?_, fun hφ ↦ (convex_Icc (0 : ℝ) 1).isInvex_cosScaleBifun hφ⟩
  have hmem := h (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (0 : ℝ) ≤ 1 by norm_num) le_rfl
  simpa only [cosScaleBifun_apply, smul_eq_mul, sub_zero, mul_one, one_mul, zero_add] using hmem.1

/-- Concrete negative-cosine sharpness witness: the convex interval `[0, 1]` is not invex with
respect to `cosScaleBifun Real.pi`. -/
theorem not_isInvex_cosScaleBifun_pi_Icc :
    ¬ IsInvex ℝ (cosScaleBifun Real.pi) (Icc (0 : ℝ) 1) := by
  rw [isInvex_cosScaleBifun_Icc_zero_one_iff, Real.cos_pi]
  norm_num

/-- Sharpness of `cos φ = 1` for preinvexity of the identity on `[0, 1]`: `id` is preinvex on
`[0, 1]` with respect to `cosScaleBifun φ` if and only if `Real.cos φ = 1`. -/
theorem isPreinvexOn_cosScaleBifun_Icc_zero_one_id_iff {φ : ℝ} :
    IsPreinvexOn ℝ (cosScaleBifun φ) (Icc (0 : ℝ) 1) id ↔ Real.cos φ = 1 := by
  constructor
  · intro h
    have hle := h.2 (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (0 : ℝ) ≤ 0 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) (by norm_num)
    simp only [cosScaleBifun_apply, id_eq, smul_eq_mul, zero_sub, mul_neg, mul_one, one_mul,
      add_zero] at hle
    exact le_antisymm (Real.cos_le_one φ) (by linarith)
  · intro hφ
    have hEq : (cosScaleBifun φ : ℝ → ℝ → ℝ) = (· - ·) := by
      ext v u
      rw [cosScaleBifun_apply, hφ, one_smul]
    rw [hEq, isPreinvexOn_sub_iff_convexOn]
    exact convexOn_id (convex_Icc (0 : ℝ) 1)

/-- Concrete sharpness witness for cosine-scaled preinvexity: the convex function `id` on `[0, 1]`
fails to be preinvex with respect to `cosScaleBifun φ` whenever `Real.cos φ ≠ 1`. -/
theorem not_isPreinvexOn_cosScaleBifun_Icc_zero_one_id {φ : ℝ} (hφ : Real.cos φ ≠ 1) :
    ¬ IsPreinvexOn ℝ (cosScaleBifun φ) (Icc (0 : ℝ) 1) id :=
  mt isPreinvexOn_cosScaleBifun_Icc_zero_one_id_iff.mp hφ

end Witnesses
