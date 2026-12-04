/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Rat.Floor
public import PaperLib.AlgebraicGeometry.Positivity.Cones
public import
  PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.SharpExtension
public import
  PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.RemovableLelong

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Data.EReal.Lattice
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Big & Nef `ℚ`-Divisors, Kodaira Decomposition, Perturbed Metrics, and `L²` Extension

Standalone core for Kawamata–Viehweg vanishing:
1. `ℚ`-divisors, rounding (`⌊L⌋`, `⌈L⌉`, `{L}`, `⌈L⌉ - L`), and exact SNC threshold.
2. Nefness, bigness, Kodaira's lemma (section growth & cones), and rational perturbation.
3. Perturbed singular metrics `φ_δ = (1 - δ) φ_nef + δ φ_A + δ φ_E`, strict Levi positivity
   `≥ δ ε ω`, sub-unit Lelong numbers `< 1`, polydisc `L²`-integrability, and sharpness.
4. Log-canonical `L²`-extension compatibility (`SharpExtension`, `BlockiWeight`,
   `TwistedHormander`).
5. Concrete closed examples (`Bl_p ℙ²`, `𝔽₂`, unit bidisc) and sharpness counterexamples.

## References
* Y. Kawamata, *Math. Ann.* **261** (1982), 43–46; E. Viehweg, *Crelle* **335** (1982), 1–8.
* A. M. Nadel, *Ann. of Math.* **132** (1990), 549–596; J.-P. Demailly, *JDG* **37** (1993).
* R. Lazarsfeld, *Positivity in Algebraic Geometry I–II*, Springer, 2004.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Set TauCeti
open PaperLib.SeveralComplexVariables
open scoped ContDiff ENNReal NNReal TensorProduct Topology

namespace PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing

/-! ### Part 1: `ℚ`-Divisors, Rounding, Fractional Parts, and SNC Thresholds -/

section QDivisorRounding
universe u
variable {P : Type u}

/-- Canonical additive embedding of integral divisors `P →₀ ℤ` into `ℚ`-divisors. -/
def intToQDiv : (P →₀ ℤ) →+ (P →₀ ℚ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

/-- Coefficientwise evaluation of `intToQDiv`. -/
@[simp] theorem intToQDiv_apply (D : P →₀ ℤ) (p : P) : intToQDiv D p = (D p : ℚ) :=
  Finsupp.mapRange_apply (hf := map_zero _)

/-- Round-down `⌊D⌋` of a `ℚ`-divisor `D : P →₀ ℚ`. -/
def qDivRoundDown (D : P →₀ ℚ) : P →₀ ℤ := D.mapRange Int.floor Int.floor_zero

/-- Coefficientwise evaluation of `qDivRoundDown`. -/
@[simp] theorem qDivRoundDown_apply (D : P →₀ ℚ) (p : P) : qDivRoundDown D p = ⌊D p⌋ :=
  Finsupp.mapRange_apply

/-- Round-up `⌈D⌉` of a `ℚ`-divisor `D : P →₀ ℚ`. -/
def qDivRoundUp (D : P →₀ ℚ) : P →₀ ℤ := D.mapRange Int.ceil Int.ceil_zero

/-- Coefficientwise evaluation of `qDivRoundUp`. -/
@[simp] theorem qDivRoundUp_apply (D : P →₀ ℚ) (p : P) : qDivRoundUp D p = ⌈D p⌉ :=
  Finsupp.mapRange_apply

/-- Fractional part `{D} = D - ⌊D⌋` of a `ℚ`-divisor `D : P →₀ ℚ`. -/
def qDivFract (D : P →₀ ℚ) : P →₀ ℚ := D.mapRange Int.fract Int.fract_zero

/-- Coefficientwise evaluation of `qDivFract`. -/
@[simp] theorem qDivFract_apply (D : P →₀ ℚ) (p : P) : qDivFract D p = Int.fract (D p) :=
  Finsupp.mapRange_apply

/-- Round-up deficit `⌈D⌉ - D`, the Kawamata–Viehweg boundary `Δ = ⌈L⌉ - L = {-L}`. -/
def qDivRoundUpDeficit (D : P →₀ ℚ) : P →₀ ℚ := intToQDiv (qDivRoundUp D) - D

/-- Coefficientwise evaluation of `qDivRoundUpDeficit`. -/
@[simp] theorem qDivRoundUpDeficit_apply (D : P →₀ ℚ) (p : P) :
    qDivRoundUpDeficit D p = (⌈D p⌉ : ℚ) - D p := by simp [qDivRoundUpDeficit]

/-- Every `ℚ`-divisor decomposes as `⌊D⌋ + {D} = D`. -/
theorem intToQDiv_roundDown_add_fract (D : P →₀ ℚ) :
    intToQDiv (qDivRoundDown D) + qDivFract D = D := Finsupp.ext fun _ ↦ by simp

/-- Round-up satisfies `⌈D⌉ = -⌊-D⌋`. -/
theorem qDivRoundUp_eq_neg_roundDown_neg (D : P →₀ ℚ) :
    qDivRoundUp D = -qDivRoundDown (-D) := Finsupp.ext fun _ ↦ by simp [Int.floor_neg]

/-- The round-up deficit `⌈D⌉ - D` equals the fractional part `{-D}` of `-D`. -/
theorem qDivRoundUpDeficit_eq_fract_neg (D : P →₀ ℚ) :
    qDivRoundUpDeficit D = qDivFract (-D) :=
  Finsupp.ext fun _ ↦ by simp [Int.fract, Int.floor_neg]; ring

/-- Every coefficient of `{D}` lies in `[0, 1)`. -/
theorem qDivFract_coeff_mem_Ico (D : P →₀ ℚ) (p : P) :
    0 ≤ qDivFract D p ∧ qDivFract D p < 1 :=
  ⟨by simp, by simpa using Int.fract_lt_one (D p)⟩

/-- Every coefficient of `⌈D⌉ - D` lies in `[0, 1)`. -/
theorem qDivRoundUpDeficit_coeff_mem_Ico (D : P →₀ ℚ) (p : P) :
    0 ≤ qDivRoundUpDeficit D p ∧ qDivRoundUpDeficit D p < 1 := by
  rw [qDivRoundUpDeficit_eq_fract_neg]; exact qDivFract_coeff_mem_Ico (-D) p

/-- The support of `{D}` is contained in the support of `D`. -/
theorem qDivFract_support_subset (D : P →₀ ℚ) : (qDivFract D).support ⊆ D.support :=
  fun _ hp ↦ Finsupp.mem_support_iff.mpr fun h0 ↦
    Finsupp.mem_support_iff.mp hp (by rw [qDivFract_apply, h0, Int.fract_zero])

/-- The support of `⌈D⌉ - D` is contained in the support of `D`. -/
theorem qDivRoundUpDeficit_support_subset (D : P →₀ ℚ) :
    (qDivRoundUpDeficit D).support ⊆ D.support := by
  rw [qDivRoundUpDeficit_eq_fract_neg]; simpa using qDivFract_support_subset (-D)

/-- A `ℚ`-divisor `D : P →₀ ℚ` is **effective** when `0 ≤ D`. -/
def IsEffectiveQDiv (D : P →₀ ℚ) : Prop := 0 ≤ D

/-- A `ℚ`-divisor `Δ : P →₀ ℚ` is **sub-unit** when every coefficient lies in `[0, 1)`. -/
def IsSubUnitQDiv (Δ : P →₀ ℚ) : Prop := ∀ p : P, 0 ≤ Δ p ∧ Δ p < 1

/-- A `ℚ`-divisor `D` has **simple normal-crossings support in `S`** when `supp(D) ⊆ S`. -/
def HasSNCSupportIn (S : Set P) (D : P →₀ ℚ) : Prop := (D.support : Set P) ⊆ S

/-- An effective `ℚ`-divisor has vanishing round-down iff it is sub-unit. -/
theorem qDivRoundDown_eq_zero_iff_of_effective {Δ : P →₀ ℚ} (hΔ : IsEffectiveQDiv Δ) :
    qDivRoundDown Δ = 0 ↔ IsSubUnitQDiv Δ := by
  refine ⟨fun h0 p ↦ ⟨hΔ p, ?_⟩, fun hs ↦ Finsupp.ext fun p ↦ by
    simp [Int.floor_eq_zero_iff.mpr (hs p)]⟩
  have hfl : ⌊Δ p⌋ = 0 := by simpa using congrArg (fun f : P →₀ ℤ ↦ f p) h0
  simpa [hfl] using Int.lt_floor_add_one (Δ p)

/-- Exact rational SNC perturbation threshold
`min ({1} ∪ {(1 - Δ p) / E p | p ∈ E.support})`. -/
def sncPerturbThreshold (Δ E : P →₀ ℚ) : ℚ :=
  (insert (1 : ℚ) (E.support.image fun p ↦ (1 - Δ p) / E p)).min' (Finset.insert_nonempty _ _)

/-- The SNC perturbation threshold is always at most `1`. -/
theorem sncPerturbThreshold_le_one (Δ E : P →₀ ℚ) : sncPerturbThreshold Δ E ≤ 1 :=
  Finset.min'_le _ 1 (Finset.mem_insert_self _ _)

/-- For sub-unit `Δ` and effective `E`, `sncPerturbThreshold Δ E` is strictly positive. -/
theorem sncPerturbThreshold_pos {Δ E : P →₀ ℚ} (hΔ : IsSubUnitQDiv Δ)
    (hE : IsEffectiveQDiv E) : 0 < sncPerturbThreshold Δ E :=
  (Finset.lt_min'_iff _ _).mpr fun _ hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | himg
    · exact zero_lt_one
    · rcases Finset.mem_image.mp himg with ⟨p, hp, rfl⟩
      exact div_pos (sub_pos.mpr (hΔ p).2)
        (lt_of_le_of_ne (hE p) (Ne.symm (Finsupp.mem_support_iff.mp hp)))

/-- Any perturbation `Δ + δ • E` with `0 ≤ δ < sncPerturbThreshold Δ E` remains sub-unit. -/
theorem isSubUnitQDiv_add_smul_of_lt_threshold {Δ E : P →₀ ℚ} (hΔ : IsSubUnitQDiv Δ)
    (hE : IsEffectiveQDiv E) {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ : δ < sncPerturbThreshold Δ E) :
    IsSubUnitQDiv (Δ + δ • E) := fun p ↦ by
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (hΔ p).1 (mul_nonneg hδ0 (hE p)), ?_⟩
  by_cases hp : p ∈ E.support
  · have hEp : 0 < E p := lt_of_le_of_ne (hE p) (Ne.symm (Finsupp.mem_support_iff.mp hp))
    have hle := Finset.min'_le (insert (1 : ℚ) (E.support.image fun q ↦ (1 - Δ q) / E q)) _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
    linarith [(lt_div_iff₀ hEp).mp (lt_of_lt_of_le hδ hle)]
  · rw [Finsupp.notMem_support_iff.mp hp, mul_zero, add_zero]; exact (hΔ p).2

/-- Support in an SNC family `S` is preserved under `Δ + δ • E`. -/
theorem hasSNCSupportIn_add_smul {S : Set P} {Δ E : P →₀ ℚ} (hΔ : HasSNCSupportIn S Δ)
    (hE : HasSNCSupportIn S E) (δ : ℚ) : HasSNCSupportIn S (Δ + δ • E) := by
  classical
  exact fun _ hp ↦ (Finset.mem_union.mp (Finsupp.support_add hp)).elim
    (fun h ↦ hΔ h) (fun h ↦ hE (Finsupp.support_smul h))

/-- **Sharpness of `sncPerturbThreshold`**: if `p₀ ∈ E.support` satisfies
`(1 - Δ p₀) / E p₀ ≤ 1`, then the threshold attains coefficient `1` on `E`. -/
theorem exists_coeff_eq_one_at_sncPerturbThreshold {Δ E : P →₀ ℚ} {p₀ : P}
    (hp₀ : p₀ ∈ E.support) (hcap : (1 - Δ p₀) / E p₀ ≤ 1) :
    ∃ p ∈ E.support, (Δ + sncPerturbThreshold Δ E • E) p = 1 := by
  let s : Finset ℚ := insert 1 (E.support.image fun p ↦ (1 - Δ p) / E p)
  have hle0 : sncPerturbThreshold Δ E ≤ (1 - Δ p₀) / E p₀ :=
    Finset.min'_le s _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp₀))
  rcases Finset.mem_insert.mp (Finset.min'_mem s (Finset.insert_nonempty _ _)) with h1 | himg
  · have hthr1 : sncPerturbThreshold Δ E = 1 := h1
    have hsub := (div_eq_one_iff_eq (Finsupp.mem_support_iff.mp hp₀)).mp
      (le_antisymm hcap (hthr1 ▸ hle0))
    exact ⟨p₀, hp₀, by simp [hthr1]; linarith⟩
  · rcases Finset.mem_image.mp himg with ⟨p, hp, hpe⟩
    refine ⟨p, hp, ?_⟩
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show sncPerturbThreshold Δ E = (1 - Δ p) / E p from hpe.symm,
      div_mul_cancel₀ _ (Finsupp.mem_support_iff.mp hp)]; ring

end QDivisorRounding

/-! ### Part 2: Nefness, Bigness, Kodaira's Lemma, and Rational Perturbation -/

section KodairaAndPositivity
universe u v
variable {P : Type u} {C : Type v} [AddCommGroup C] [Module ℚ C]

/-- Two `ℚ`-divisors are **`ℚ`-numerically equivalent** when they pair identically with `C`. -/
def IsQNumEquiv (pair : (P →₀ ℚ) →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    (D₁ D₂ : P →₀ ℚ) : Prop := ∀ c : C, pair D₁ c = pair D₂ c

/-- A `ℚ`-divisor is **nef** relative to `curves ⊆ C` when `pair D c ≥ 0` on `curves`. -/
def IsNefQDiv (pair : (P →₀ ℚ) →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    (curves : Set C) (D : P →₀ ℚ) : Prop := ∀ c ∈ curves, 0 ≤ pair D c

/-- A `ℚ`-divisor is **strictly positive** (Kleiman ample) when `pair D c > 0` on `curves`. -/
def IsStrictlyPositiveQDiv (pair : (P →₀ ℚ) →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    (curves : Set C) (D : P →₀ ℚ) : Prop := ∀ c ∈ curves, 0 < pair D c

/-- A `ℚ`-divisor `L` admits a **Kodaira decomposition** when `L ≡_ℚ A + E` with `A` strictly
positive and `E` effective. -/
def HasKodairaDecomposition (pair : (P →₀ ℚ) →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    (curves : Set C) (L : P →₀ ℚ) : Prop :=
  ∃ A E : P →₀ ℚ, IsStrictlyPositiveQDiv pair curves A ∧ IsEffectiveQDiv E ∧
    IsQNumEquiv pair L (A + E)

/-- **Kodaira's Lemma (section-growth proof)**: if `dim_k V_m ≥ c₁ m^n` (`c₁ > 0`, `n ≥ 1`)
and `dim_k W_m ≤ c₂ m^(n - 1)` for `m ≥ m₀`, then some `res m` has nontrivial kernel. -/
theorem kodaira_lemma_section_growth {k : Type*} [Field k] {n m₀ : ℕ} (hn : 1 ≤ n)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) {V W : ℕ → Type*}
    [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)] [∀ m, FiniteDimensional k (V m)]
    [∀ m, AddCommGroup (W m)] [∀ m, Module k (W m)] [∀ m, FiniteDimensional k (W m)]
    (res : ∀ m, V m →ₗ[k] W m)
    (hV : ∀ m, m₀ ≤ m → c₁ * (m : ℝ) ^ n ≤ (Module.finrank k (V m) : ℝ))
    (hW : ∀ m, m₀ ≤ m → (Module.finrank k (W m) : ℝ) ≤ c₂ * (m : ℝ) ^ (n - 1)) :
    ∃ m : ℕ, 0 < m ∧ m₀ ≤ m ∧ 0 < Module.finrank k (LinearMap.ker (res m)) ∧
      ∃ s : V m, s ≠ 0 ∧ res m s = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c₂ / c₁)
  let m : ℕ := max (max m₀ 1) N
  have hm_pos : 0 < m :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right m₀ 1) (le_max_left _ N))
  have hm₀ : m₀ ≤ m := le_trans (le_max_left m₀ 1) (le_max_left _ N)
  have hcm : c₂ < c₁ * (m : ℝ) := by
    linarith [(div_lt_iff₀ hc₁).mp (lt_of_lt_of_le hN
      (Nat.cast_le.mpr (le_max_right (max m₀ 1) N)))]
  have hnat : Module.finrank k (W m) < Module.finrank k (V m) := Nat.cast_lt.mp <|
    calc (Module.finrank k (W m) : ℝ) ≤ c₂ * (m : ℝ) ^ (n - 1) := hW m hm₀
      _ < (c₁ * (m : ℝ)) * (m : ℝ) ^ (n - 1) :=
        mul_lt_mul_of_pos_right hcm (pow_pos (Nat.cast_pos.mpr hm_pos) _)
      _ = c₁ * (m : ℝ) ^ n := by
        rw [show (m : ℝ) ^ n = (m : ℝ) * (m : ℝ) ^ (n - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']]; ring
      _ ≤ (Module.finrank k (V m) : ℝ) := hV m hm₀
  have hker : 0 < Module.finrank k (LinearMap.ker (res m)) := by
    have := LinearMap.finrank_range_add_finrank_ker (res m)
    have : Module.finrank k (LinearMap.range (res m)) ≤ Module.finrank k (W m) :=
      Submodule.finrank_le _
    omega
  have _ : Nontrivial (LinearMap.ker (res m)) := Module.nontrivial_of_finrank_pos hker
  obtain ⟨⟨s, hs⟩, hne⟩ := exists_ne (0 : LinearMap.ker (res m))
  exact ⟨m, hm_pos, hm₀, hker, s, fun h ↦ hne (Subtype.ext h), hs⟩

/-- **Cone-theoretic Kodaira's Lemma**: every `x ∈ bigCone b E_eff` splits as
`x = m⁻¹ • a + e` for `a ∈ ampleCone b A_amp`, `m > 0`, and `e ∈ effectiveCone b E_eff`. -/
theorem kodaira_lemma_cone_decomposition {L M : Type*} [AddCommGroup L] [AddCommGroup M]
    (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ) [TopologicalSpace (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
    [IsTopologicalAddGroup (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
    [ContinuousSMul ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
    {E_eff A_amp : Set L} {x a : ℝ ⊗[ℤ] LeftNumericalQuotient b}
    (hx : x ∈ TauCeti.bigCone b E_eff) (ha : a ∈ TauCeti.ampleCone b A_amp) :
    ∃ m : ℕ, 0 < m ∧ ∃ e ∈ TauCeti.effectiveCone b E_eff,
      ((m : ℝ)⁻¹ • a) ∈ TauCeti.ampleCone b A_amp ∧ x = ((m : ℝ)⁻¹ • a) + e := by
  obtain ⟨m, hm, hmem⟩ := PointedCone.exists_nat_pos_smul_sub_mem
    (TauCeti.effectiveCone b E_eff) ((TauCeti.mem_bigCone_iff b).mp hx) a
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨m, hm, (m : ℝ)⁻¹ • ((m : ℝ) • x - a),
    (TauCeti.effectiveCone b E_eff).smul_mem (inv_pos.mpr hm_pos).le hmem,
    (TauCeti.ampleCone b A_amp).smul_mem (inv_pos.mpr hm_pos) ha, ?_⟩
  rw [smul_sub, inv_smul_smul₀ hm_pos.ne']; abel

/-- Perturbing a nef class `x ∈ nefCone b S` toward an interior nef class `a` by `δ ∈ (0, 1]`
lands in `interior (nefCone b S)`. -/
theorem perturbed_nef_add_ample_mem_interior_nefCone {L M : Type*} [AddCommGroup L]
    [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)
    [TopologicalSpace (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
    [IsTopologicalAddGroup (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
    [ContinuousSMul ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b)]
    {S : Set M} {x a : ℝ ⊗[ℤ] LeftNumericalQuotient b} (hx : x ∈ TauCeti.nefCone b S)
    (ha : a ∈ _root_.interior (TauCeti.nefCone b S : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 - δ) • x + δ • a ∈
      _root_.interior (TauCeti.nefCone b S : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) :=
  PointedCone.add_mem_interior_right (TauCeti.nefCone b S)
    ((TauCeti.nefCone b S).smul_mem (sub_nonneg.mpr hδ1) hx)
    (PointedCone.smul_mem_interior (TauCeti.nefCone b S) hδ0 ha)

/-- **Kawamata–Viehweg Rational Perturbation Decomposition**: for nef `L` with `L ≡_ℚ A + E`
(`A` strictly positive, `E` effective) and SNC support in `S`, every `0 < δ < threshold` yields
strictly positive `A_δ = (1 - δ) L + δ A` and sub-unit SNC `Δ_δ = (⌈L⌉ - L) + δ E`. -/
theorem kawamata_viehweg_qDiv_perturbation (pair : (P →₀ ℚ) →ₗ[ℚ] C →ₗ[ℚ] ℚ)
    (curves : Set C) (S : Set P) {L A E : P →₀ ℚ}
    (hL_nef : IsNefQDiv pair curves L) (hA_pos : IsStrictlyPositiveQDiv pair curves A)
    (hE_eff : IsEffectiveQDiv E) (hL_eq : IsQNumEquiv pair L (A + E))
    (hS_L : HasSNCSupportIn S (qDivRoundUpDeficit L)) (hS_E : HasSNCSupportIn S E)
    {δ : ℚ} (hδ0 : 0 < δ) (hδ : δ < sncPerturbThreshold (qDivRoundUpDeficit L) E) :
    let Aδ : P →₀ ℚ := (1 - δ) • L + δ • A
    let Δδ : P →₀ ℚ := qDivRoundUpDeficit L + δ • E
    IsQNumEquiv pair (intToQDiv (qDivRoundUp L)) (Aδ + Δδ) ∧
      IsStrictlyPositiveQDiv pair curves Aδ ∧ IsSubUnitQDiv Δδ ∧ HasSNCSupportIn S Δδ := by
  have hδ1 : δ < 1 := lt_of_lt_of_le hδ (sncPerturbThreshold_le_one _ _)
  refine ⟨fun c ↦ ?_, fun c hc ↦ ?_,
    isSubUnitQDiv_add_smul_of_lt_threshold (qDivRoundUpDeficit_coeff_mem_Ico L) hE_eff hδ0.le hδ,
    hasSNCSupportIn_add_smul hS_L hS_E δ⟩
  · have hEq := hL_eq c
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      qDivRoundUpDeficit, map_sub, LinearMap.sub_apply] at hEq ⊢
    linear_combination δ * hEq
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith [mul_nonneg (sub_nonneg.mpr hδ1.le) (hL_nef c hc), mul_pos hδ0 (hA_pos c hc)]

/-- Existence of a valid rational Kawamata–Viehweg perturbation parameter `δ ∈ (0, 1)`. -/
theorem exists_kawamata_viehweg_qDiv_perturbation
    (pair : (P →₀ ℚ) →ₗ[ℚ] C →ₗ[ℚ] ℚ) (curves : Set C) (S : Set P)
    {L : P →₀ ℚ} (hL_nef : IsNefQDiv pair curves L)
    (hS_L : HasSNCSupportIn S (qDivRoundUpDeficit L))
    (hL_kod : ∃ A E : P →₀ ℚ, IsStrictlyPositiveQDiv pair curves A ∧ IsEffectiveQDiv E ∧
      IsQNumEquiv pair L (A + E) ∧ HasSNCSupportIn S E) :
    ∃ (δ : ℚ) (Aδ Δδ : P →₀ ℚ), 0 < δ ∧ δ < 1 ∧
      IsQNumEquiv pair (intToQDiv (qDivRoundUp L)) (Aδ + Δδ) ∧
      IsStrictlyPositiveQDiv pair curves Aδ ∧ IsSubUnitQDiv Δδ ∧ HasSNCSupportIn S Δδ := by
  obtain ⟨A, E, hA, hE, hEq, hSE⟩ := hL_kod
  have ht := sncPerturbThreshold_pos (qDivRoundUpDeficit_coeff_mem_Ico L) hE
  have h := kawamata_viehweg_qDiv_perturbation pair curves S hL_nef hA hE hEq hS_L hSE
    (half_pos ht) (half_lt_self ht)
  exact ⟨_, _, _, half_pos ht, lt_of_lt_of_le (half_lt_self ht) (sncPerturbThreshold_le_one _ _),
    h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end KodairaAndPositivity

/-! ### Part 3: Perturbed Strictly Positive Singular Metrics, Lelong Numbers, and `L²` Bounds -/

section PerturbedSingularMetrics
variable {V : Type*} [NormedAddCommGroup V]

/-- Real-valued perturbed weight `φ_δ(z) = (1 - δ) φ_nef(z) + δ φ_A(z) + δ φ_E(z)`. -/
def perturbedMetric (φ_nef φ_A φ_E : V → ℝ) (δ : ℝ) (z : V) : ℝ :=
  (1 - δ) * φ_nef z + δ * φ_A z + δ * φ_E z

/-- Singular `EReal`-valued perturbed weight
`((1 - δ) φ_nef(z) + δ φ_A(z) : EReal) + (δ : EReal) * φ_E(z)`. -/
def singularPerturbedMetric (φ_nef φ_A : V → ℝ) (φ_E : V → EReal) (δ : ℝ)
    (z : V) : EReal :=
  (((1 - δ) * φ_nef z + δ * φ_A z : ℝ) : EReal) + (δ : EReal) * φ_E z

/-- Extended-real logarithmic pole `log ‖w‖` on `ℂ`, equal to `⊥` at `w = 0`. -/
def erealLogNorm (w : ℂ) : EReal := if w = 0 then ⊥ else (Real.log ‖w‖ : EReal)

/-- Simple normal-crossings singular potential `∑ j, c j * log ‖z j‖` on `Fin d → ℂ`. -/
def sncSingularPotential {d : ℕ} (c : Fin d → ℝ) (z : Fin d → ℂ) : EReal :=
  ∑ j : Fin d, (c j : EReal) * erealLogNorm (z j)

/-- Smooth `τ`-regularized SNC potential `∑ j, (c j / 2) log(‖z j‖² + τ²)`. -/
def sncRegPotential {d : ℕ} (c : Fin d → ℝ) (τ : ℝ) (z : Fin d → ℂ) : ℝ :=
  ∑ j : Fin d, c j * ((1 / 2 : ℝ) * Real.log (‖z j‖ ^ 2 + τ ^ 2))

/-- **Strict Levi positivity of `φ_δ` under Demailly `η`-almost semipositivity**:
`Re L(φ_δ)(z)(v, v) ≥ (δ ε - (1 - δ) η) q(v)` for `δ ∈ [0, 1]`. -/
theorem re_leviForm_perturbedMetric_ge [NormedSpace ℂ V] {φ_nef φ_A φ_E : V → ℝ}
    {δ η ε : ℝ} {q : V → ℝ} {z v : V} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : ContDiffAt ℝ 2 φ_nef z) (h2 : ContDiffAt ℝ 2 φ_A z) (h3 : ContDiffAt ℝ 2 φ_E z)
    (hnef : -(η * q v) ≤ (TauCeti.leviForm φ_nef z v v).re)
    (hA : ε * q v ≤ (TauCeti.leviForm φ_A z v v).re)
    (hE : 0 ≤ (TauCeti.leviForm φ_E z v v).re) :
    (δ * ε - (1 - δ) * η) * q v ≤
      (TauCeti.leviForm (perturbedMetric φ_nef φ_A φ_E δ) z v v).re := by
  have hs1 : ContDiffAt ℝ 2 ((1 - δ) • φ_nef) z := contDiffAt_const.smul h1
  have hs2 : ContDiffAt ℝ 2 (δ • φ_A) z := contDiffAt_const.smul h2
  have hs12 : ContDiffAt ℝ 2 ((1 - δ) • φ_nef + δ • φ_A) z := hs1.add hs2
  have hs3 : ContDiffAt ℝ 2 (δ • φ_E) z := contDiffAt_const.smul h3
  have hf : perturbedMetric φ_nef φ_A φ_E δ =
      ((1 - δ) • φ_nef + δ • φ_A) + δ • φ_E := by ext y; simp [perturbedMetric]
  rw [hf, TauCeti.leviForm_add hs12 hs3, TauCeti.leviForm_add hs1 hs2,
    TauCeti.leviForm_smul, TauCeti.leviForm_smul, TauCeti.leviForm_smul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith [mul_le_mul_of_nonneg_left hnef (sub_nonneg.mpr hδ1),
    mul_le_mul_of_nonneg_left hA hδ0, mul_nonneg hδ0 hE]

/-- **Strict Levi positivity for semipositive `φ_nef`**: `Re L(φ_δ)(z)(v, v) ≥ δ ε q(v)`. -/
theorem re_leviForm_perturbedMetric_ge_of_semipositive [NormedSpace ℂ V]
    {φ_nef φ_A φ_E : V → ℝ} {δ ε : ℝ} {q : V → ℝ} {z v : V}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h1 : ContDiffAt ℝ 2 φ_nef z)
    (h2 : ContDiffAt ℝ 2 φ_A z) (h3 : ContDiffAt ℝ 2 φ_E z)
    (hnef : 0 ≤ (TauCeti.leviForm φ_nef z v v).re)
    (hA : ε * q v ≤ (TauCeti.leviForm φ_A z v v).re)
    (hE : 0 ≤ (TauCeti.leviForm φ_E z v v).re) :
    δ * ε * q v ≤ (TauCeti.leviForm (perturbedMetric φ_nef φ_A φ_E δ) z v v).re := by
  simpa using re_leviForm_perturbedMetric_ge (η := 0) hδ0 hδ1 h1 h2 h3
    (by simpa using hnef) hA hE

/-- Every smooth `τ`-regularized SNC potential (`c ≥ 0`, `τ > 0`) is `C²` with nonnegative Levi
diagonal everywhere on `Fin d → ℂ`. -/
theorem re_leviForm_sncRegPotential_nonneg {d : ℕ} {c : Fin d → ℝ} (hc : ∀ j, 0 ≤ c j)
    {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ 2 (sncRegPotential c τ) ∧
      ∀ z v : Fin d → ℂ, 0 ≤ (TauCeti.leviForm (sncRegPotential c τ) z v v).re := by
  have hterm : ∀ j : Fin d, ContDiff ℝ 2
      (fun z : Fin d → ℂ ↦ c j * ((1 / 2 : ℝ) * Real.log (‖z j‖ ^ 2 + τ ^ 2))) := by
    intro j
    exact contDiff_const.mul (contDiff_const.mul ((((contDiff_norm_sq ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) j).contDiff).add
        contDiff_const).log fun z ↦ by change ‖z j‖ ^ 2 + τ ^ 2 ≠ 0; positivity))
  refine ⟨ContDiff.sum fun j _ ↦ hterm j, fun z v ↦ ?_⟩
  rw [show sncRegPotential c τ = ∑ j : Fin d, (fun y : Fin d → ℂ ↦
      c j * ((1 / 2 : ℝ) * Real.log (‖y j‖ ^ 2 + τ ^ 2))) by ext y; simp [sncRegPotential],
    TauCeti.leviForm_sum Finset.univ (fun j _ ↦ (hterm j).contDiffAt)]
  simp only [LinearMap.sum_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [show (fun y : Fin d → ℂ ↦ c j * ((1 / 2 : ℝ) * Real.log (‖y j‖ ^ 2 + τ ^ 2))) =
      (c j * (1 / 2 : ℝ)) • (fun y : Fin d → ℂ ↦ Real.log (‖y j‖ ^ 2 + τ ^ 2)) by
        ext y; simp [mul_assoc], TauCeti.leviForm_smul]
  simp only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (mul_nonneg (hc j) (by norm_num))
    (re_leviForm_log_coordNormSq_add_nonneg hτ j z v)

/-- **Strict positivity of `ψ_δ`**: for `ε ≥ 0`, `δ ∈ [0, 1]`, `Re L(φ_nef) ≥ 0`,
`Re L(φ_A) ≥ ε ‖v‖²`, and `φ_E` psh on open `Ω ⊆ E`, both `ψ_δ` and
`z ↦ ψ_δ(z) - (δ ε ‖z‖² : EReal)` are plurisubharmonic on `Ω`. -/
theorem isPlurisubharmonicOn_singularPerturbedMetric_strict {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Ω : Set E} (hΩ : IsOpen Ω)
    {φ_nef φ_A : E → ℝ} {φ_E : E → EReal}
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε)
    (hnef_c2 : ContDiffOn ℝ 2 φ_nef Ω) (hA_c2 : ContDiffOn ℝ 2 φ_A Ω)
    (hnef_pos : ∀ z ∈ Ω, ∀ v : E, 0 ≤ (TauCeti.leviForm φ_nef z v v).re)
    (hA_pos : ∀ z ∈ Ω, ∀ v : E, ε * ‖v‖ ^ 2 ≤ (TauCeti.leviForm φ_A z v v).re)
    (hE_psh : Complex.IsPlurisubharmonicOn φ_E Ω) :
    Complex.IsPlurisubharmonicOn (singularPerturbedMetric φ_nef φ_A φ_E δ) Ω ∧
      Complex.IsPlurisubharmonicOn (fun z ↦ singularPerturbedMetric φ_nef φ_A φ_E δ z -
        ((δ * ε * ‖z‖ ^ 2 : ℝ) : EReal)) Ω := by
  have hnorm_c2 : ContDiff ℝ 2 (fun z : E ↦ ‖z‖ ^ 2) := by
    rw [show (fun z : E ↦ ‖z‖ ^ 2) = fun z ↦ (inner ℂ z z).re from
      funext fun z ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) z).symm]
    exact Complex.reCLM.contDiff.comp (contDiff_id.inner ℂ contDiff_id)
  have hsub : ∀ c : ℝ, c ≤ δ * ε → Complex.IsPlurisubharmonicOn
      (fun z : E ↦ (((1 - δ) * φ_nef z + δ * φ_A z - c * ‖z‖ ^ 2 : ℝ) : EReal)) Ω :=
    fun c hc ↦ (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hΩ
      (((contDiffOn_const.mul hnef_c2).add (contDiffOn_const.mul hA_c2)).sub
        (contDiffOn_const.mul hnorm_c2.contDiffOn))).mpr fun z hz v ↦ by
      have hs1 : ContDiffAt ℝ 2 ((1 - δ) • φ_nef) z :=
        contDiffAt_const.smul (hnef_c2.contDiffAt (hΩ.mem_nhds hz))
      have hs2 : ContDiffAt ℝ 2 (δ • φ_A) z :=
        contDiffAt_const.smul (hA_c2.contDiffAt (hΩ.mem_nhds hz))
      have hs12 : ContDiffAt ℝ 2 ((1 - δ) • φ_nef + δ • φ_A) z := hs1.add hs2
      have hs3 : ContDiffAt ℝ 2 ((-c) • (fun y : E ↦ ‖y‖ ^ 2)) z :=
        contDiffAt_const.smul hnorm_c2.contDiffAt
      have hgf : (fun y : E ↦ (1 - δ) * φ_nef y + δ * φ_A y - c * ‖y‖ ^ 2) =
          ((1 - δ) • φ_nef + δ • φ_A) + (-c) • (fun y : E ↦ ‖y‖ ^ 2) := by
        ext y; simp; ring
      rw [hgf, TauCeti.leviForm_add hs12 hs3, TauCeti.leviForm_add hs1 hs2,
        TauCeti.leviForm_smul, TauCeti.leviForm_smul, TauCeti.leviForm_smul,
        TauCeti.leviForm_norm_sq]
      have hv : (((innerₛₗ ℂ) v) v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv]
      nlinarith [mul_nonneg (sub_nonneg.mpr hδ1) (hnef_pos z hz v),
        mul_le_mul_of_nonneg_left (hA_pos z hz v) hδ0, sq_nonneg ‖v‖]
  have hδE := hE_psh.const_mul hδ0
  refine ⟨((hsub 0 (mul_nonneg hδ0 hε)).add hδE).congr fun _ _ ↦ by
      simp [singularPerturbedMetric],
    ((hsub (δ * ε) le_rfl).add hδE).congr fun z hz ↦ ?_⟩
  simp only [Pi.add_apply, singularPerturbedMetric]
  have hlt := hδE.lt_top hz; generalize ((δ : EReal) * φ_E z) = x at hlt ⊢
  induction x with
  | bot => simp
  | top => exact False.elim ((lt_irrefl (⊤ : EReal)) hlt)
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring

private lemma ereal_le_of_forall_pos_le_add {x y : EReal}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ (ε : EReal) + y) : x ≤ y := by
  induction y with
  | bot => simpa using h 1 zero_lt_one
  | top => exact le_top
  | coe s =>
    induction x with
    | bot => exact bot_le
    | top =>
      have h1 := h 1 zero_lt_one; rw [← EReal.coe_add] at h1
      exact False.elim (not_le_of_gt (EReal.coe_lt_top (1 + s)) h1)
    | coe r => exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ by
        have := h ε hε; rw [← EReal.coe_add, EReal.coe_le_coe_iff] at this; linarith)

private lemma ereal_liminf_const_add {α : Type*} {l : Filter α} (c : ℝ) (F : α → EReal) :
    Filter.liminf (fun z ↦ (c : EReal) + F z) l = (c : EReal) + Filter.liminf F l := by
  have hle : ∀ (a : ℝ) (G : α → EReal),
      Filter.liminf (fun z ↦ (a : EReal) + G z) l ≤ (a : EReal) + Filter.liminf G l :=
    fun a G ↦ Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
      have hb' : ∀ᶠ z in l, -(a : EReal) + b ≤ G z := hb.mono fun z hz ↦ by
        simpa [EReal.neg_coe_add_cancel_left] using add_le_add (le_rfl : -(a : EReal) ≤ _) hz
      simpa [EReal.coe_add_neg_cancel_left] using
        add_le_add (le_rfl : (a : EReal) ≤ _) (Filter.le_liminf_of_le (by isBoundedDefault) hb')
  refine le_antisymm (hle c F) ?_
  have hb := hle (-c) (fun z ↦ (c : EReal) + F z)
  simp only [EReal.coe_neg, EReal.neg_coe_add_cancel_left] at hb
  simpa [EReal.coe_add_neg_cancel_left] using add_le_add (le_rfl : (c : EReal) ≤ _) hb

/-- Adding a locally bounded real-valued function does not change the Lelong number at `z₀`. -/
theorem lelongNumber_coe_add_eq {g : V → ℝ} {u : V → EReal} {z₀ : V}
    (hg : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] z₀, |g z| ≤ C) :
    Complex.lelongNumber (fun z ↦ (g z : EReal) + u z) z₀ = Complex.lelongNumber u z₀ := by
  obtain ⟨C, hC⟩ := hg
  have h0 : ContinuousAt (fun z : V ↦ ‖z - z₀‖) z₀ :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt
  have hlog : Tendsto (fun z : V ↦ Real.log ‖z - z₀‖) (𝓝[≠] z₀) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using h0.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun z hz ↦ norm_pos_iff.mpr (sub_ne_zero.mpr hz)))
  have hneg := hlog.eventually (Iio_mem_atBot (0 : ℝ))
  have hdiv0 : Tendsto (fun z : V ↦ g z / Real.log ‖z - z₀‖) (𝓝[≠] z₀) (𝓝 0) :=
    squeeze_zero_norm' (by
      filter_upwards [hC, hneg] with z hzC hzneg
      rw [Real.norm_eq_abs, abs_div, abs_of_neg hzneg]
      exact div_le_div_of_nonneg_right hzC (neg_pos.mpr hzneg).le)
      (tendsto_const_nhds.div_atTop (tendsto_neg_atBot_atTop.comp hlog) :
        Tendsto (fun z : V ↦ C / (-Real.log ‖z - z₀‖)) _ _)
  have hsplit : ∀ᶠ z in 𝓝[≠] z₀,
      ((g z : EReal) + u z) / (Real.log ‖z - z₀‖ : EReal) =
      ((g z / Real.log ‖z - z₀‖ : ℝ) : EReal) + u z / (Real.log ‖z - z₀‖ : EReal) :=
    hneg.mono fun z hz ↦ by
      have hi : (Real.log ‖z - z₀‖ : EReal)⁻¹ < 0 := by
        rw [← EReal.coe_inv]; exact EReal.coe_neg'.mpr (inv_lt_zero.mpr hz)
      induction u z with
      | bot => simp only [div_eq_mul_inv, EReal.add_bot, EReal.bot_mul_of_neg hi,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      | top => simp only [div_eq_mul_inv, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_mul_of_neg hi, EReal.add_bot]
      | coe r =>
        rw [← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add, add_div]
  rw [Complex.lelongNumber_def, Complex.lelongNumber_def, Filter.liminf_congr hsplit]
  refine le_antisymm (ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · rw [← ereal_liminf_const_add ε]
    refine Filter.liminf_le_liminf ((hdiv0.eventually (Metric.ball_mem_nhds 0 hε)).mono
      fun z hz ↦ by
        rw [Real.dist_eq, sub_zero, abs_lt] at hz
        exact add_le_add (EReal.coe_le_coe_iff.mpr hz.2.le) le_rfl)
  · have hle : -(ε : EReal) + Filter.liminf (fun z ↦ u z / (Real.log ‖z - z₀‖ : EReal)) (𝓝[≠] z₀) ≤
        Filter.liminf (fun z ↦ ((g z / Real.log ‖z - z₀‖ : ℝ) : EReal) +
          u z / (Real.log ‖z - z₀‖ : EReal)) (𝓝[≠] z₀) := by
      rw [← EReal.coe_neg, ← ereal_liminf_const_add (-ε)]
      refine Filter.liminf_le_liminf ((hdiv0.eventually (Metric.ball_mem_nhds 0 hε)).mono
        fun z hz ↦ by
          rw [Real.dist_eq, sub_zero, abs_lt] at hz
          exact add_le_add (EReal.coe_le_coe_iff.mpr hz.1.le) le_rfl)
    simpa [EReal.coe_add_neg_cancel_left] using add_le_add (le_rfl : (ε : EReal) ≤ _) hle

/-- For continuous `φ_nef, φ_A` at `z₀` and `δ > 0`, the Lelong number of
`singularPerturbedMetric φ_nef φ_A φ_E δ` equals `δ * lelongNumber φ_E z₀`. -/
theorem lelongNumber_singularPerturbedMetric {φ_nef φ_A : V → ℝ}
    {φ_E : V → EReal} {δ : ℝ} (hδ : 0 < δ) {z₀ : V}
    (h1 : ContinuousAt φ_nef z₀) (h2 : ContinuousAt φ_A z₀) :
    Complex.lelongNumber (singularPerturbedMetric φ_nef φ_A φ_E δ) z₀ =
      (δ : EReal) * Complex.lelongNumber φ_E z₀ := by
  let g : V → ℝ := fun z ↦ (1 - δ) * φ_nef z + δ * φ_A z
  have hg : ContinuousAt g z₀ := (continuousAt_const.mul h1).add (continuousAt_const.mul h2)
  have hbdd : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] z₀, |g z| ≤ C := ⟨|g z₀| + 1, by
    filter_upwards [nhdsWithin_le_nhds
      (hg.eventually (Metric.ball_mem_nhds (g z₀) zero_lt_one))] with z hz
    rw [Real.dist_eq] at hz; linarith [abs_sub_abs_le_abs_sub (g z) (g z₀)]⟩
  rw [show singularPerturbedMetric φ_nef φ_A φ_E δ =
      fun z ↦ (g z : EReal) + (δ : EReal) * φ_E z from rfl,
    lelongNumber_coe_add_eq hbdd, Complex.lelongNumber_const_mul φ_E z₀ hδ]

/-- For `δ > 0` with `δ * M < 1`, if `lelongNumber φ_E z₀ ≤ M`, then
`lelongNumber (singularPerturbedMetric φ_nef φ_A φ_E δ) z₀ < 1`. -/
theorem lelongNumber_singularPerturbedMetric_lt_one {φ_nef φ_A : V → ℝ}
    {φ_E : V → EReal} {δ M : ℝ} (hδ : 0 < δ) (hδM : δ * M < 1) {z₀ : V}
    (h1 : ContinuousAt φ_nef z₀) (h2 : ContinuousAt φ_A z₀)
    (hM : Complex.lelongNumber φ_E z₀ ≤ (M : EReal)) :
    Complex.lelongNumber (singularPerturbedMetric φ_nef φ_A φ_E δ) z₀ < 1 := by
  rw [lelongNumber_singularPerturbedMetric hδ h1 h2]
  generalize Complex.lelongNumber φ_E z₀ = L at hM ⊢
  induction L with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hδ)]; exact EReal.bot_lt_coe 1
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top M) hM)
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_one, EReal.coe_lt_coe_iff]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hM) hδ.le) hδM

/-- The extended-real logarithmic pole `erealLogNorm` is plurisubharmonic on `ℂ`. -/
theorem isPlurisubharmonicOn_erealLogNorm :
    Complex.IsPlurisubharmonicOn erealLogNorm (Set.univ : Set ℂ) := by
  let u : ℕ → ℂ → EReal := fun k w ↦
    (((1 / 2 : ℝ) * Real.log (‖w‖ ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2) : ℝ) : EReal)
  have hu_psh : ∀ k : ℕ, Complex.IsPlurisubharmonicOn (u k) Set.univ := fun k ↦ by
    have hs := re_leviForm_sncRegPotential_nonneg (c := fun _ : Fin 1 ↦ 1) (fun _ ↦ zero_le_one)
      (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
    refine (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
      (contDiff_const.mul (((contDiff_norm_sq ℝ).add contDiff_const).log
        fun _ ↦ by positivity)).contDiffOn).mpr fun z _ v ↦ ?_
    let e : ℂ →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    rw [show (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2)) =
        sncRegPotential (fun _ : Fin 1 ↦ 1) ((k : ℝ) + 1)⁻¹ ∘ e by
          ext w; simp [sncRegPotential, e],
      TauCeti.leviForm_comp_apply hs.1.contDiffAt e.contDiff.contDiffAt,
      ContinuousLinearMap.fderiv]; exact hs.2 (e z) (e v)
  have hu_anti : ∀ k : ℕ, ∀ w ∈ (Set.univ : Set ℂ), u (k + 1) w ≤ u k w := fun k w _ ↦
    EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by
      linarith [pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
        (by push_cast; linarith : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1)) 2])) (by norm_num))
  refine (Complex.isPlurisubharmonicOn_iInf_of_antitone hu_psh hu_anti).congr fun w _ ↦ ?_
  by_cases hw : w = 0
  · subst hw; simp only [erealLogNorm, ↓reduceIte]
    have hle : ∀ r : ℝ, (⨅ k : ℕ, u k 0) ≤ (r : EReal) := fun r ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (-r))
      refine le_trans (iInf_le (fun j ↦ u j 0) k) (EReal.coe_le_coe_iff.mpr ?_)
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.log_pow, Real.log_inv]; push_cast
      linarith [(Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
        (lt_trans hk (by linarith))]
    generalize (⨅ k : ℕ, u k 0) = L at hle ⊢
    induction L with
    | bot => rfl
    | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top 0) (hle 0))
    | coe r =>
      exact False.elim (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith)) (hle (r - 1)))
  · simp only [erealLogNorm, hw, ↓reduceIte]
    have hnp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine le_antisymm (ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_iInf fun k ↦ EReal.coe_le_coe_iff.mpr ?_)
    · have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) *
          Real.log (‖w‖ ^ 2 + ((k : ℝ) + 1)⁻¹ ^ 2)) atTop (𝓝 (Real.log ‖w‖)) := by
        rw [show Real.log ‖w‖ = (1 / 2 : ℝ) * Real.log (‖w‖ ^ 2) by
          rw [Real.log_pow]; push_cast; ring]
        refine (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
          ((Real.continuousAt_log (pow_pos hnp 2).ne').tendsto.comp ?_)
        have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 (0 : ℝ)) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2
        simpa using (tendsto_const_nhds (x := (‖w‖ ^ 2 : ℝ))).add h0
      obtain ⟨k, hk⟩ := (htend.eventually
        (Iio_mem_nhds (by linarith : Real.log ‖w‖ < ε + Real.log ‖w‖))).exists
      exact le_trans (iInf_le (fun j ↦ u j w) k)
        (by rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.mpr hk.le)
    · have hle := Real.log_le_log (pow_pos hnp 2)
        (le_add_of_nonneg_right (sq_nonneg (((k : ℝ) + 1)⁻¹)))
      rw [Real.log_pow] at hle; push_cast at hle; linarith

/-- Any SNC singular potential (`c ≥ 0`) is plurisubharmonic on `Fin d → ℂ`. -/
theorem isPlurisubharmonicOn_sncSingularPotential {d : ℕ} {c : Fin d → ℝ}
    (hc : ∀ j : Fin d, 0 ≤ c j) :
    Complex.IsPlurisubharmonicOn (sncSingularPotential c) (Set.univ : Set (Fin d → ℂ)) := by
  have hterm : ∀ j : Fin d, Complex.IsPlurisubharmonicOn
      (fun z : Fin d → ℂ ↦ (c j : EReal) * erealLogNorm (z j)) Set.univ := fun j ↦ by
    simpa using (isPlurisubharmonicOn_erealLogNorm.comp_continuousLinearMap
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j)).const_mul (hc j)
  suffices h : ∀ s : Finset (Fin d), Complex.IsPlurisubharmonicOn
      (fun z : Fin d → ℂ ↦ ∑ j ∈ s, (c j : EReal) * erealLogNorm (z j)) Set.univ from h _
  intro s; classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Complex.isPlurisubharmonicOn_coe_const (V := Fin d → ℂ) (0 : ℝ) Set.univ)
  | insert a s ha ih =>
    rw [show (fun z : Fin d → ℂ ↦ ∑ j ∈ insert a s, (c j : EReal) * erealLogNorm (z j)) =
      (fun z ↦ (c a : EReal) * erealLogNorm (z a)) +
        (fun z ↦ ∑ j ∈ s, (c j : EReal) * erealLogNorm (z j)) by
          ext z; simp [Finset.sum_insert ha]]
    exact (hterm a).add ih

/-- At the depth-`d` SNC intersection point `0 ∈ ℂ^d`, the Lelong number of
`sncSingularPotential c` (`c ≥ 0`) equals `∑ j, c j`. -/
theorem lelongNumber_sncSingularPotential_zero {d : ℕ} [Nonempty (Fin d)] {c : Fin d → ℝ}
    (hc : ∀ j : Fin d, 0 ≤ c j) :
    Complex.lelongNumber (sncSingularPotential c) 0 = ((∑ j : Fin d, c j : ℝ) : EReal) := by
  have hcoe_sum : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ),
      ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
  set S : ℝ := ∑ j : Fin d, c j
  apply le_antisymm
  · let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
    let seq : ℕ → Fin d → ℂ := fun k _ ↦ Complex.ofReal (a k)
    have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp [a]; positivity
    have hseq_tend : Tendsto seq atTop (𝓝[≠] (0 : Fin d → ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_pi_nhds.mpr fun _ ↦ by
        simpa [seq, a, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (2 : ℝ))))))
        (Eventually.of_forall fun k h ↦ (ha_pos k).ne' <| by
          simpa [seq] using congrFun h (Classical.arbitrary (Fin d)))
    have hseq_val : ∀ k : ℕ,
        sncSingularPotential c (seq k) / (Real.log ‖seq k - 0‖ : EReal) = (S : EReal) := by
      intro k
      have hnorm : ‖seq k - 0‖ = a k := by simp [seq, pi_norm_const, abs_of_pos (ha_pos k)]
      have hlog_ne : Real.log (a k) ≠ 0 :=
        (Real.log_neg (ha_pos k) (inv_lt_one_of_one_lt₀ (by linarith))).ne
      have hpot : sncSingularPotential c (seq k) = ((S * Real.log (a k) : ℝ) : EReal) := by
        dsimp only [sncSingularPotential, S]; rw [Finset.sum_mul, hcoe_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp [seq, erealLogNorm, Complex.ofReal_ne_zero.mpr (ha_pos k).ne',
            abs_of_pos (ha_pos k), EReal.coe_mul]
      rw [hpot, hnorm, ← EReal.coe_div, mul_div_cancel_right₀ _ hlog_ne]
    rw [Complex.lelongNumber_def]
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨k, hk⟩ := (hseq_tend.eventually hb).exists; rwa [hseq_val k] at hk
  · have hle_ev : sncSingularPotential c ≤ᶠ[𝓝[≠] (0 : Fin d → ℂ)]
        fun z ↦ ((S * Real.log ‖z‖ : ℝ) : EReal) := Filter.Eventually.of_forall fun z ↦ by
      dsimp only [sncSingularPotential, S]; rw [Finset.sum_mul, hcoe_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hzj : z j = 0
      · rcases eq_or_lt_of_le (hc j) with hc0 | hcp
        · simp [erealLogNorm, hzj, ← hc0]
        · simp [erealLogNorm, hzj, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hcp)]
      · simp only [erealLogNorm, hzj, ↓reduceIte, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (norm_pos_iff.mpr hzj)
          (norm_le_pi_norm z j)) (hc j)
    have hanti := Complex.lelongNumber_anti_of_eventually_le hle_ev
    rcases eq_or_lt_of_le (show 0 ≤ S from Finset.sum_nonneg fun j _ ↦ hc j) with hS0 | hSp
    · rw [← hS0] at hanti ⊢
      have h0 : Complex.lelongNumber (fun _ : Fin d → ℂ ↦ ((0 : ℝ) : EReal)) 0 = 0 :=
        Complex.lelongNumber_coe_eq_zero_of_isBounded ⟨0, by simp⟩
      simp only [zero_mul] at hanti; rw [h0] at hanti; simpa using hanti
    · have hconst := Complex.lelongNumber_const_mul_log_norm (0 : Fin d → ℂ) hSp
      simp only [sub_zero] at hconst; exact hconst ▸ hanti

/-- **1D polar-coordinate local `L²`-integrability**: for `r > 0` and `α < 1`,
`w ↦ ‖w‖ ^ (-2 * α)` is integrable on `ball 0 r`. -/
theorem integrableOn_rpow_norm_ball {r α : ℝ} (hr : 0 < r) (hα : α < 1) :
    IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-2 * α)) (Metric.ball (0 : ℂ) r) volume := by
  let f : ℂ → ℝ := (Metric.ball (0 : ℂ) r).indicator fun w ↦ ‖w‖ ^ (-2 * α)
  let g_rad : ℝ → ℝ := (Ioo (0 : ℝ) r).indicator fun ρ ↦ ρ ^ (1 - 2 * α)
  have hf_polar : EqOn (fun p : ℝ × ℝ ↦ p.1 • f (Complex.polarCoord.symm p))
      (fun p : ℝ × ℝ ↦ g_rad p.1 * (1 : ℝ)) Complex.polarCoord.target := fun p hp ↦ by
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      simp [Complex.polarCoord_symm_apply, abs_of_pos hp.1]
    dsimp only [g_rad]
    by_cases hpr : p.1 < r
    · rw [show f (Complex.polarCoord.symm p) = ‖Complex.polarCoord.symm p‖ ^ (-2 * α) from
          Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right, hn]; exact hpr) _,
        Set.indicator_of_mem (show p.1 ∈ Ioo (0 : ℝ) r from ⟨hp.1, hpr⟩), hn, smul_eq_mul, mul_one,
        show p.1 * p.1 ^ (-2 * α) = p.1 ^ ((1 : ℝ) + (-2 * α)) by
          rw [Real.rpow_add hp.1, Real.rpow_one]]; congr 1; ring
    · rw [show f (Complex.polarCoord.symm p) = 0 from
          Set.indicator_of_notMem (by rw [Metric.mem_ball, dist_zero_right, hn]; exact hpr) _,
        Set.indicator_of_notMem (fun h : p.1 ∈ Ioo (0 : ℝ) r ↦ hpr h.2), smul_zero, zero_mul]
  have hrad : IntegrableOn g_rad (Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  have hpolar_int : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (Complex.polarCoord.symm p))
      Complex.polarCoord.target volume :=
    (show IntegrableOn (fun p : ℝ × ℝ ↦ g_rad p.1 * (1 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact hrad.mul_prod (integrableOn_const
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))).congr_fun
      (fun p hp ↦ (hf_polar hp).symm) (measurableSet_Ioi.prod measurableSet_Ioo)
  refine (integrable_indicator_iff measurableSet_ball).mp ⟨((continuous_norm.measurable.pow_const
    (-2 * α)).aestronglyMeasurable).indicator measurableSet_ball, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← Complex.lintegral_comp_polarCoord_symm (fun w ↦ ‖f w‖ₑ)]
  have hle : ∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 • ‖f (Complex.polarCoord.symm p)‖ₑ ∂volume =
      ∫⁻ p in Complex.polarCoord.target, ‖p.1 • f (Complex.polarCoord.symm p)‖ₑ ∂volume :=
    setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ by
      rw [smul_eq_mul, smul_eq_mul, eNorm_mul, Real.eNorm_eq_ofReal hp.1.le]
  exact hle ▸ hasFiniteIntegral_iff_eNorm.mp hpolar_int.2

/-- **Multivariate SNC polydisc `L²`-integrability**: if `α j < 1` for all `j : Fin d` and
`r > 0`, then `z ↦ ∏ j, ‖z j‖ ^ (-2 * α j)` is integrable on `ball 0 r`. -/
theorem integrableOn_sncWeight_polydisc :
    ∀ {d : ℕ} {r : ℝ}, 0 < r → ∀ {α : Fin d → ℝ}, (∀ j, α j < 1) →
      IntegrableOn (fun z : Fin d → ℂ ↦ ∏ j : Fin d, ‖z j‖ ^ (-2 * α j))
        (Metric.ball (0 : Fin d → ℂ) r) volume
  | 0, _, _, _, _ => by simp [integrableOn_const (C := (1 : ℝ)) isBounded_ball.measure_lt_top.ne]
  | d + 1, r, hr, α, hα => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0
    have hprod : IntegrableOn (fun p : ℂ × (Fin d → ℂ) ↦
        ‖p.1‖ ^ (-2 * α 0) * ∏ j : Fin d, ‖p.2 j‖ ^ (-2 * α j.succ))
        (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : Fin d → ℂ) r) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact (integrableOn_rpow_norm_ball hr (hα 0)).mul_prod
        (integrableOn_sncWeight_polydisc hr (fun j ↦ hα j.succ))
    have hpre : e ⁻¹' (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : Fin d → ℂ) r) =
        Metric.ball (0 : Fin (d + 1) → ℂ) r := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Metric.mem_ball, dist_zero_right, e,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      rw [pi_norm_lt_iff hr, pi_norm_lt_iff hr, Fin.forall_fin_succ]; rfl
    have hcomp := ((MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (d + 1) ↦ ℂ) 0).integrableOn_comp_preimage e.measurableEmbedding).mpr hprod
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun z _ ↦
      (Fin.prod_univ_succ fun j : Fin (d + 1) ↦ ‖z j‖ ^ (-2 * α j)).symm) measurableSet_ball

/-- **Trivial multiplier local `L²`-integrability guarantee**: for continuous `φ_sm, h` on
`closedBall 0 r` (`r > 0`) and `(Δ j : ℝ) + δ * (E j : ℝ) < 1`, the perturbed SNC weighted
integrand is integrable on `ball 0 r`. -/
theorem integrableOn_perturbedSncWeight_polydisc {d : ℕ} {r : ℝ} (hr : 0 < r)
    {φ_sm : (Fin d → ℂ) → ℝ} {h : (Fin d → ℂ) → ℂ}
    (hφ : ContinuousOn φ_sm (Metric.closedBall (0 : Fin d → ℂ) r))
    (hh : ContinuousOn h (Metric.closedBall (0 : Fin d → ℂ) r))
    {Δ E : Fin d → ℚ} {δ : ℝ} (hlt : ∀ j : Fin d, (Δ j : ℝ) + δ * (E j : ℝ) < 1) :
    IntegrableOn (fun z : Fin d → ℂ ↦ ‖h z‖ ^ 2 * Real.exp (-2 * φ_sm z) *
        ∏ j : Fin d, ‖z j‖ ^ (-2 * ((Δ j : ℝ) + δ * (E j : ℝ))))
      (Metric.ball (0 : Fin d → ℂ) r) volume := by
  have hw := integrableOn_sncWeight_polydisc hr hlt
  have hc : ContinuousOn (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-2 * φ_sm z))
      (Metric.closedBall (0 : Fin d → ℂ) r) :=
    (hh.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin d → ℂ) r).exists_bound_of_continuousOn hc
  refine (hw.const_mul M).mono'
    (((hc.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball).mul
      hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hwnn : 0 ≤ ∏ j : Fin d, ‖z j‖ ^ (-2 * ((Δ j : ℝ) + δ * (E j : ℝ))) :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hcnn : 0 ≤ ‖h z‖ ^ 2 * Real.exp (-2 * φ_sm z) := by positivity
  have hMz := hM z (Metric.ball_subset_closedBall hz)
  rw [Real.norm_eq_abs, abs_of_nonneg hcnn] at hMz
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcnn hwnn)]
  exact mul_le_mul_of_nonneg_right hMz hwnn

/-- **Sharpness at log-canonical threshold `1`**: if `α ≥ 1`, `r > 0`, and `h : ℂ → ℂ` is
continuous on `ball 0 r` with `‖h w‖² ‖w‖^(-2α)` integrable there, then `h 0 = 0`. -/
theorem eq_zero_of_integrableOn_rpow_norm_ge_one {r α : ℝ} (hr : 0 < r) (hα : 1 ≤ α)
    {h : ℂ → ℂ} (hcont : ContinuousOn h (Metric.ball (0 : ℂ) r))
    (hint : IntegrableOn (fun w : ℂ ↦ ‖h w‖ ^ 2 * ‖w‖ ^ (-2 * α))
      (Metric.ball (0 : ℂ) r) volume) : h 0 = 0 := by
  let r₀ : ℝ := min r 1
  have hsub : Metric.ball (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) r :=
    Metric.ball_subset_ball (min_le_left r 1)
  refine eq_zero_of_continuousOn_integrable_inv_norm_sq (lt_min hr zero_lt_one) (hcont.mono hsub)
    ((hint.mono_set hsub).mono' ((((hcont.mono hsub).norm.pow 2).aestronglyMeasurable
      measurableSet_ball).mul ((continuous_norm.pow 2).measurable.inv.aestronglyMeasurable)) ?_)
  have hne0 : ∀ᵐ w ∂(volume.restrict (Metric.ball (0 : ℂ) r₀)), w ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [ae_restrict_mem measurableSet_ball, hne0] with w hw hw0
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw1 : ‖w‖ ≤ 1 := le_trans
    (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < r₀).le (min_le_right _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [show (‖w‖ ^ 2)⁻¹ = ‖w‖ ^ (-2 : ℝ) by
    rw [Real.rpow_neg hwp.le, ← Real.rpow_natCast]; norm_num]
  exact Real.rpow_le_rpow_of_exponent_ge hwp hw1 (by linarith)

end PerturbedSingularMetrics

/-! ### Part 4: Log-Canonical `L²`-Extension Compatibility along Smooth Centers -/

section LogCanonicalExtensionBridge

/-- Cone closure of plurisubharmonicity for `perturbedMetric φ_nef φ_A φ_E δ`. -/
theorem isPlurisubharmonicOn_perturbedMetric {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {Ω : Set V} {φ_nef φ_A φ_E : V → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hnef : Complex.IsPlurisubharmonicOn (fun z ↦ (φ_nef z : EReal)) Ω)
    (hA : Complex.IsPlurisubharmonicOn (fun z ↦ (φ_A z : EReal)) Ω)
    (hE : Complex.IsPlurisubharmonicOn (fun z ↦ (φ_E z : EReal)) Ω) :
    Complex.IsPlurisubharmonicOn (fun z ↦ (perturbedMetric φ_nef φ_A φ_E δ z : EReal)) Ω :=
  (((hnef.const_mul (sub_nonneg.mpr hδ1)).add (hA.const_mul hδ0)).add (hE.const_mul hδ0)).congr
    fun _ _ ↦ by simp only [Pi.add_apply, perturbedMetric, ← EReal.coe_mul, ← EReal.coe_add]

/-- **Log-canonical `L²` extension along `{0} × E` for `perturbedMetric φ_nef φ_A φ_E δ`** via
`ohsawa_takegoshi_l2_extension_proof`. -/
theorem exists_logCanonical_l2_extension_perturbedMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set (ℂ × E)} (hΩ : Complex.IsPseudoconvex Ω)
    {R : ℝ} (hR : 0 < R) (hΩ_slice : ∀ z ∈ Ω, ‖z.1‖ < R)
    {φ_nef φ_A φ_E : ℂ × E → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hnef_c : ContinuousOn φ_nef Ω) (hA_c : ContinuousOn φ_A Ω) (hE_c : ContinuousOn φ_E Ω)
    (hnef_p : Complex.IsPlurisubharmonicOn (fun z ↦ (φ_nef z : EReal)) Ω)
    (hA_p : Complex.IsPlurisubharmonicOn (fun z ↦ (φ_A z : EReal)) Ω)
    (hE_p : Complex.IsPlurisubharmonicOn (fun z ↦ (φ_E z : EReal)) Ω)
    {f : E → ℂ} (hf_holo : DifferentiableOn ℂ f {z' : E | ((0 : ℂ), z') ∈ Ω})
    (hf_int : IntegrableOn
      (fun z' ↦ ‖f z'‖ ^ 2 * Real.exp (-perturbedMetric φ_nef φ_A φ_E δ (0, z')))
      {z' : E | ((0 : ℂ), z') ∈ Ω} μ) :
    ∃ F : ℂ × E → ℂ, DifferentiableOn ℂ F Ω ∧
      (∀ z' : E, ((0 : ℂ), z') ∈ Ω → F (0, z') = f z') ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-perturbedMetric φ_nef φ_A φ_E δ z))
        Ω (volume.prod μ) ∧
      ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-perturbedMetric φ_nef φ_A φ_E δ z)
          ∂(volume.prod μ) ≤
        Real.pi * R ^ 2 * ∫ z' in {z' : E | ((0 : ℂ), z') ∈ Ω},
          ‖f z'‖ ^ 2 * Real.exp (-perturbedMetric φ_nef φ_A φ_E δ (0, z')) ∂μ :=
  ohsawa_takegoshi_l2_extension_proof μ hΩ hR hΩ_slice
    (((continuousOn_const.mul hnef_c).add (continuousOn_const.mul hA_c)).add
      (continuousOn_const.mul hE_c))
    (isPlurisubharmonicOn_perturbedMetric hδ0 hδ1 hnef_p hA_p hE_p) hf_holo hf_int

/-- Błocki-twisted perturbed weight
`φ_δ(z) + log(‖z j₀‖² + τ²) + blockiG (‖z j₀‖² + ε₀²)`. -/
def blockiPerturbedWeight {ι : Type*} (φ_nef φ_A φ_E : (ι → ℂ) → ℝ) (δ : ℝ)
    (j₀ : ι) (τ ε₀ : ℝ) (z : ι → ℂ) : ℝ :=
  perturbedMetric φ_nef φ_A φ_E δ z +
    Real.log (‖z j₀‖ ^ 2 + τ ^ 2) + blockiG (‖z j₀‖ ^ 2 + ε₀ ^ 2)

/-- **Twisted Hörmander `∂̄`-solvability with Błocki-log-canonical weight and `φ_δ`** via
`blocki_twisted_levi_lower_bound` and `exists_hasWeakDelBarOn_twisted_exhausted_domain`. -/
theorem exists_twisted_dbar_solution_perturbedMetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {D : Set (ι → ℂ)} (hD : IsOpen D)
    {η : (ι → ℂ) → ℝ} (hη_sm : ContDiffOn ℝ ∞ η D)
    (hη_nn : ∀ z ∈ D, 0 ≤ η z) {c_η : ℝ} (hc_η : 0 < c_η)
    (hη_levi : ∀ z ∈ D, ∀ v : ι → ℂ,
      c_η * ∑ j : ι, ‖v j‖ ^ 2 ≤ (TauCeti.leviForm η z v v).re)
    (hη_exh : ∀ r : ℝ, IsCompact {z ∈ D | η z ≤ r})
    (j₀ : ι) {τ ε₀ : ℝ} (hτ : 0 < τ) (hε₀ : 0 < ε₀)
    (hD_slice : ∀ z ∈ D, ‖z j₀‖ ^ 2 + ε₀ ^ 2 < 1)
    {φ_nef φ_A φ_E : (ι → ℂ) → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hnef_c2 : ContDiffOn ℝ 2 φ_nef D) (hA_c2 : ContDiffOn ℝ 2 φ_A D)
    (hE_c2 : ContDiffOn ℝ 2 φ_E D)
    (hnef_l : ∀ z ∈ D, ∀ v : ι → ℂ, 0 ≤ (TauCeti.leviForm φ_nef z v v).re)
    (hA_l : ∀ z ∈ D, ∀ v : ι → ℂ, 0 ≤ (TauCeti.leviForm φ_A z v v).re)
    (hE_l : ∀ z ∈ D, ∀ v : ι → ℂ, 0 ≤ (TauCeti.leviForm φ_E z v v).re)
    {M₀ σ : ℝ} (hM₀ : 0 ≤ M₀) (hσ : 0 < σ)
    {f : ι → (ι → ℂ) → ℂ} (hf_zero : ∀ j, j ≠ j₀ → ∀ z ∈ D, f j z = 0)
    (hf_closed : Complex.IsWeakDelBarClosedOn μ D f)
    (hf_var : IntegrableOn (fun z ↦ ‖f j₀ z‖ ^ 2 /
      (ε₀ ^ 2 / (‖z j₀‖ ^ 2 + ε₀ ^ 2) ^ 2) *
      Real.exp (-blockiPerturbedWeight φ_nef φ_A φ_E δ j₀ τ ε₀ z)) D μ)
    (hf_l2 : ∀ j, IntegrableOn (fun z ↦ ‖f j z‖ ^ 2 *
      Real.exp (-blockiPerturbedWeight φ_nef φ_A φ_E δ j₀ τ ε₀ z)) D μ) :
    ∃ (ρ : (ι → ℂ) → ℝ) (u : (ι → ℂ) → ℂ),
      ContDiffOn ℝ 2 ρ D ∧ (∀ z ∈ D, 0 ≤ ρ z) ∧
      (∀ z ∈ D, η z ≤ M₀ → ρ z = 0) ∧
      AEStronglyMeasurable u (μ.restrict D) ∧ Complex.HasWeakDelBarOn μ D u f ∧
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 /
        (blockiTau (‖z j₀‖ ^ 2 + ε₀ ^ 2) + blockiA (‖z j₀‖ ^ 2 + ε₀ ^ 2)) *
        Real.exp (-(blockiPerturbedWeight φ_nef φ_A φ_E δ j₀ τ ε₀ z + ρ z))) D μ ∧
      ∫ z in D, ‖u z‖ ^ 2 /
        (blockiTau (‖z j₀‖ ^ 2 + ε₀ ^ 2) + blockiA (‖z j₀‖ ^ 2 + ε₀ ^ 2)) *
        Real.exp (-(blockiPerturbedWeight φ_nef φ_A φ_E δ j₀ τ ε₀ z + ρ z)) ∂μ ≤
        (1 + σ) * ∫ z in D, ‖f j₀ z‖ ^ 2 /
          (ε₀ ^ 2 / (‖z j₀‖ ^ 2 + ε₀ ^ 2) ^ 2) *
          Real.exp (-blockiPerturbedWeight φ_nef φ_A φ_E δ j₀ τ ε₀ z) ∂μ := by
  let s_fun : (ι → ℂ) → ℝ := fun z ↦ ‖z j₀‖ ^ 2 + ε₀ ^ 2
  have hs_pos : ∀ z : ι → ℂ, 0 < s_fun z := fun z ↦ by dsimp [s_fun]; positivity
  have hs_mem : ∀ z ∈ D, s_fun z ∈ Ioo (0 : ℝ) 1 :=
    fun z hz ↦ ⟨hs_pos z, hD_slice z hz⟩
  have hproj : ContDiff ℝ 2 (fun z : ι → ℂ ↦ ‖z j₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j₀).contDiff
  have hs_c2 : ContDiff ℝ 2 s_fun := hproj.add contDiff_const
  have hφ_c2 : ContDiffOn ℝ 2 (perturbedMetric φ_nef φ_A φ_E δ) D :=
    ((contDiffOn_const.mul hnef_c2).add (contDiffOn_const.mul hA_c2)).add
      (contDiffOn_const.mul hE_c2)
  exact exists_hasWeakDelBarOn_twisted_exhausted_domain hD hη_sm hη_nn hc_η hη_levi hη_exh
    ((hφ_c2.add ((hproj.add contDiff_const).log fun z ↦ by positivity).contDiffOn).add
      (contDiffOn_blockiG.comp hs_c2.contDiffOn hs_mem))
    (contDiffOn_blockiTau.comp hs_c2.contDiffOn hs_mem) (fun z hz ↦ blockiTau_pos (hs_mem z hz))
    (continuousOn_blockiA.comp hs_c2.continuous.continuousOn hs_mem)
    (fun z hz ↦ blockiA_pos (hs_mem z hz))
    (continuousOn_const.div (hs_c2.continuous.continuousOn.pow 2)
      fun z _ ↦ (pow_pos (hs_pos z) 2).ne')
    (fun z _ ↦ div_pos (sq_pos_of_pos hε₀) (pow_pos (hs_pos z) 2)) j₀
    (fun z hz v ↦ blocki_twisted_levi_lower_bound hτ hε₀ j₀ (hD_slice z hz)
      (hφ_c2.contDiffAt (hD.mem_nhds hz)) v (by
        simpa using re_leviForm_perturbedMetric_ge_of_semipositive (ε := 0) (q := fun _ ↦ 0)
          hδ0 hδ1 (hnef_c2.contDiffAt (hD.mem_nhds hz)) (hA_c2.contDiffAt (hD.mem_nhds hz))
          (hE_c2.contDiffAt (hD.mem_nhds hz)) (hnef_l z hz v) (by simpa using hA_l z hz v)
          (hE_l z hz v)))
    hM₀ hσ hf_zero hf_closed hf_var hf_l2

end LogCanonicalExtensionBridge

/-! ### Part 5: Concrete Ground Examples and Sharpness Counterexamples -/

section GroundExamplesAndSharpness

/-- Intersection pairing on `Bl_p ℙ²` in the prime effective basis `D₀ = H - E` (`D₀² = 0`),
`D₁ = E` (`D₁² = -1`), `D₀ · D₁ = 1`. -/
def blP2Pairing : (Fin 2 →₀ ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun D c ↦ D 1 * c 0 + (D 0 - D 1) * c 1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Big-and-nef non-ample `ℚ`-divisor `L = (5/2) H` on `Bl_p ℙ²` with exact threshold `1/2`,
strictly positive perturbation at `δ = 1/4`, and sharpness at `δ = 1/2`. -/
theorem blP2_big_nef_not_ample_perturbation :
    let curves : Set (Fin 2 → ℚ) := {![1, 0], ![0, 1]}
    let L : Fin 2 →₀ ℚ := Finsupp.single 0 (5 / 2) + Finsupp.single 1 (5 / 2)
    let A : Fin 2 →₀ ℚ := Finsupp.single 0 (5 / 2) + Finsupp.single 1 (3 / 2)
    let E : Fin 2 →₀ ℚ := Finsupp.single 1 1
    let Δ : Fin 2 →₀ ℚ := qDivRoundUpDeficit L
    IsNefQDiv blP2Pairing curves L ∧ ¬ IsStrictlyPositiveQDiv blP2Pairing curves L ∧
      HasKodairaDecomposition blP2Pairing curves L ∧ sncPerturbThreshold Δ E = 1 / 2 ∧
      IsQNumEquiv blP2Pairing (intToQDiv (qDivRoundUp L))
        (((1 - (1 / 4 : ℚ)) • L + (1 / 4 : ℚ) • A) + (Δ + (1 / 4 : ℚ) • E)) ∧
      IsStrictlyPositiveQDiv blP2Pairing curves
        ((1 - (1 / 4 : ℚ)) • L + (1 / 4 : ℚ) • A) ∧
      IsSubUnitQDiv (Δ + (1 / 4 : ℚ) • E) ∧ (Δ + (1 / 2 : ℚ) • E) 1 = 1 := by
  intro curves L A E Δ
  have hΔ1 : Δ 1 = 1 / 2 := by
    simp only [Δ, L, qDivRoundUpDeficit_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
    rw [show ⌈(5 / 2 : ℚ)⌉ = 3 by rw [Int.ceil_eq_iff]; norm_num]; norm_num
  have hL_nef : IsNefQDiv blP2Pairing curves L := fun c hc ↦ by
    rcases hc with rfl | rfl <;> simp [blP2Pairing, L]; norm_num
  have hA_pos : IsStrictlyPositiveQDiv blP2Pairing curves A := fun c hc ↦ by
    rcases hc with rfl | rfl <;> simp [blP2Pairing, A]; norm_num
  have hE_eff : IsEffectiveQDiv E := fun p ↦ by fin_cases p <;> simp [E]
  have hL_eq : IsQNumEquiv blP2Pairing L (A + E) := fun c ↦ by simp [blP2Pairing, L, A, E]; ring
  have hthr : sncPerturbThreshold Δ E = 1 / 2 := by
    have hsupp : E.support = {1} := Finsupp.support_single 1 one_ne_zero
    simp only [sncPerturbThreshold, hsupp, Finset.image_singleton, hΔ1, E, Finsupp.single_eq_same]
    rw [Finset.min'_insert _ _ (Finset.singleton_nonempty _), Finset.min'_singleton]; norm_num
  have hkv := kawamata_viehweg_qDiv_perturbation blP2Pairing curves Set.univ hL_nef hA_pos hE_eff
    hL_eq (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (δ := 1 / 4) (by norm_num)
    (by rw [hthr]; norm_num)
  refine ⟨hL_nef, fun hpos ↦ ?_, ⟨A, E, hA_pos, hE_eff, hL_eq⟩, hthr, hkv.1, hkv.2.1,
    hkv.2.2.1, by simp [hΔ1, E]; norm_num⟩
  have h1 := hpos ![0, 1] (Or.inr rfl); simp [blP2Pairing, L] at h1

/-- Intersection pairing on `𝔽₂` in the prime effective basis `D₀ = C₀` (`C₀² = -2`),
`D₁ = F` (`F² = 0`), `C₀ · F = 1`. -/
def hirzebruchF2Pairing : (Fin 2 →₀ ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun D c ↦ (-2 * D 0 + D 1) * c 0 + D 0 * c 1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Big-and-nef non-ample `ℚ`-divisor `L = (4/3) C₀ + (8/3) F` on `𝔽₂` with exact threshold
`1/2` and strictly positive perturbation at `δ = 1/4`. -/
theorem hirzebruchF2_big_nef_not_ample_perturbation :
    let curves : Set (Fin 2 → ℚ) := {![1, 0], ![0, 1]}
    let L : Fin 2 →₀ ℚ := Finsupp.single 0 (4 / 3) + Finsupp.single 1 (8 / 3)
    let A : Fin 2 →₀ ℚ := Finsupp.single 0 (2 / 3) + Finsupp.single 1 (8 / 3)
    let E : Fin 2 →₀ ℚ := Finsupp.single 0 (2 / 3)
    let Δ : Fin 2 →₀ ℚ := qDivRoundUpDeficit L
    IsNefQDiv hirzebruchF2Pairing curves L ∧
      ¬ IsStrictlyPositiveQDiv hirzebruchF2Pairing curves L ∧
      HasKodairaDecomposition hirzebruchF2Pairing curves L ∧ sncPerturbThreshold Δ E = 1 / 2 ∧
      IsQNumEquiv hirzebruchF2Pairing (intToQDiv (qDivRoundUp L))
        (((1 - (1 / 4 : ℚ)) • L + (1 / 4 : ℚ) • A) + (Δ + (1 / 4 : ℚ) • E)) ∧
      IsStrictlyPositiveQDiv hirzebruchF2Pairing curves
        ((1 - (1 / 4 : ℚ)) • L + (1 / 4 : ℚ) • A) ∧
      IsSubUnitQDiv (Δ + (1 / 4 : ℚ) • E) := by
  intro curves L A E Δ
  have hΔ0 : Δ 0 = 2 / 3 := by
    simp only [Δ, L, qDivRoundUpDeficit_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
    rw [show ⌈(4 / 3 : ℚ)⌉ = 2 by rw [Int.ceil_eq_iff]; norm_num]; norm_num
  have hL_nef : IsNefQDiv hirzebruchF2Pairing curves L := fun c hc ↦ by
    rcases hc with rfl | rfl <;> simp [hirzebruchF2Pairing, L] <;> norm_num
  have hA_pos : IsStrictlyPositiveQDiv hirzebruchF2Pairing curves A := fun c hc ↦ by
    rcases hc with rfl | rfl <;> simp [hirzebruchF2Pairing, A]; norm_num
  have hE_eff : IsEffectiveQDiv E := fun p ↦ by fin_cases p <;> simp [E]; norm_num
  have hL_eq : IsQNumEquiv hirzebruchF2Pairing L (A + E) := fun c ↦ by
    simp [hirzebruchF2Pairing, L, A, E]; ring
  have hthr : sncPerturbThreshold Δ E = 1 / 2 := by
    have hsupp : E.support = {0} := Finsupp.support_single 0 (by norm_num)
    simp only [sncPerturbThreshold, hsupp, Finset.image_singleton, hΔ0, E, Finsupp.single_eq_same]
    rw [Finset.min'_insert _ _ (Finset.singleton_nonempty _), Finset.min'_singleton]; norm_num
  have hkv := kawamata_viehweg_qDiv_perturbation hirzebruchF2Pairing curves Set.univ hL_nef hA_pos
    hE_eff hL_eq (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (δ := 1 / 4) (by norm_num)
    (by rw [hthr]; norm_num)
  refine ⟨hL_nef, fun hpos ↦ ?_, ⟨A, E, hA_pos, hE_eff, hL_eq⟩, hthr, hkv.1,
    hkv.2.1, hkv.2.2.1⟩
  have h0 := hpos ![1, 0] (Or.inl rfl); simp [hirzebruchF2Pairing, L] at h0; norm_num at h0

/-- **Sharpness counterexample (failure without bigness)**: on `𝔽₂`, the fiber `F` is nef yet
admits no Kodaira decomposition. -/
theorem hirzebruchF2_fiber_nef_not_big_no_kodaira :
    let curves : Set (Fin 2 → ℚ) := {![1, 0], ![0, 1]}
    let F : Fin 2 →₀ ℚ := Finsupp.single 1 1
    IsNefQDiv hirzebruchF2Pairing curves F ∧
      ¬ HasKodairaDecomposition hirzebruchF2Pairing curves F := by
  intro curves F
  refine ⟨fun c hc ↦ by rcases hc with rfl | rfl <;> simp [hirzebruchF2Pairing, F], ?_⟩
  rintro ⟨A, E, hA, hE, hEq⟩
  have hF := hEq ![0, 1]; have hAF := hA ![0, 1] (Or.inr rfl); have hE0 : 0 ≤ E 0 := hE 0
  simp only [hirzebruchF2Pairing, LinearMap.mk₂_apply, F, Finsupp.single_eq_of_ne
    (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add,
    mul_one, Finsupp.coe_add, Pi.add_apply] at hF hAF
  linarith

/-- **Sharpness counterexample (failure without nefness)**: on `Bl_p ℙ²`, `H + E = D₀ + 2 D₁`
admits a Kodaira decomposition yet fails nefness since `(H + E) · E = -1`. -/
theorem blP2_big_not_nef_fails_nef :
    let curves : Set (Fin 2 → ℚ) := {![1, 0], ![0, 1]}
    let D : Fin 2 →₀ ℚ := Finsupp.single 0 1 + Finsupp.single 1 2
    HasKodairaDecomposition blP2Pairing curves D ∧ ¬ IsNefQDiv blP2Pairing curves D := by
  intro curves D
  let A : Fin 2 →₀ ℚ := Finsupp.single 0 1 + Finsupp.single 1 (1 / 2)
  let E : Fin 2 →₀ ℚ := Finsupp.single 1 (3 / 2)
  refine ⟨⟨A, E, fun c hc ↦ by rcases hc with rfl | rfl <;> simp [blP2Pairing, A]; norm_num,
    fun p ↦ by fin_cases p <;> simp [E]; norm_num,
    fun c ↦ by simp [blP2Pairing, D, A, E]; ring⟩, fun hnef ↦ ?_⟩
  have h1 := hnef ![0, 1] (Or.inr rfl); simp [blP2Pairing, D] at h1

/-- **Analytic threshold sharpness**: on `ball 0 (1/2)`, `1` is `L²`-integrable against
`‖w‖^(-2*(3/4))` (Lelong number `3/4 < 1`), but not against `‖w‖^(-2)`. -/
theorem logCanonical_threshold_sharpness_unit_pole :
    IntegrableOn (fun w : ℂ ↦ ‖(1 : ℂ)‖ ^ 2 * ‖w‖ ^ (-2 * (3 / 4 : ℝ)))
      (Metric.ball (0 : ℂ) (1 / 2)) volume ∧
    Complex.lelongNumber
      (fun w : ℂ ↦ (((3 / 4 : ℝ) * Real.log ‖w‖ : ℝ) : EReal)) 0 < 1 ∧
    ¬ IntegrableOn (fun w : ℂ ↦ ‖(1 : ℂ)‖ ^ 2 * ‖w‖ ^ (-2 * (1 : ℝ)))
      (Metric.ball (0 : ℂ) (1 / 2)) volume := by
  refine ⟨by simpa using (integrableOn_rpow_norm_ball (r := 1 / 2) (α := 3 / 4)
      (by norm_num) (by norm_num)), ?_, fun hint ↦ one_ne_zero
      (eq_zero_of_integrableOn_rpow_norm_ge_one (r := 1 / 2) (α := 1) (by norm_num)
        le_rfl (h := fun _ : ℂ ↦ (1 : ℂ)) continuousOn_const hint)⟩
  have h := Complex.lelongNumber_const_mul_log_norm (V := ℂ) (0 : ℂ) (c := 3 / 4) (by norm_num)
  simp only [sub_zero] at h; rw [h]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- **Unit-bidisc perturbed-metric and log-canonical `L²`-extension ground example** on
`ball 0 1 ×ˢ ball 0 1 ⊆ ℂ × ℂ` at `δ = 1/4`. -/
theorem unitBidisc_perturbedMetric_and_l2_extension :
    let Ω : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1
    let φ_nef : ℂ × ℂ → ℝ := fun _ ↦ 0
    let φ_A : ℂ × ℂ → ℝ := fun z ↦ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
    let φ_E : ℂ × ℂ → ℝ := fun z ↦ ‖z.2‖ ^ 2
    let φ : ℂ × ℂ → ℝ := perturbedMetric φ_nef φ_A φ_E (1 / 4)
    (∀ z v : ℂ × ℂ,
      (1 / 4 : ℝ) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) ≤ (TauCeti.leviForm φ z v v).re) ∧
      ∃ F : ℂ × ℂ → ℂ, DifferentiableOn ℂ F Ω ∧
        (∀ z' ∈ Metric.ball (0 : ℂ) 1, F (0, z') = 1) ∧
        IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) Ω (volume.prod volume) ∧
        ∫ z in Ω, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂(volume.prod volume) ≤
          Real.pi * ∫ z' in Metric.ball (0 : ℂ) 1, Real.exp (-φ (0, z')) ∂volume := by
  intro Ω φ_nef φ_A φ_E φ
  have hA1 : ContDiff ℝ 2 (fun z : ℂ × ℂ ↦ ‖z.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff
  have hA2 : ContDiff ℝ 2 φ_E :=
    (contDiff_norm_sq ℝ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff
  have hA_c2 : ContDiff ℝ 2 φ_A := hA1.add hA2
  have hp : ∀ (p : (ℂ × ℂ) →L[ℂ] ℂ) (z v : ℂ × ℂ),
      (TauCeti.leviForm ((fun w : ℂ ↦ ‖w‖ ^ 2) ∘ p) z v v).re = ‖p v‖ ^ 2 := by
    intro p z v
    rw [TauCeti.leviForm_comp_apply (contDiff_norm_sq ℝ).contDiffAt p.contDiff.contDiffAt,
      ContinuousLinearMap.fderiv, TauCeti.leviForm_norm_sq]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (p v)
  have hE_l : ∀ z v : ℂ × ℂ, (TauCeti.leviForm φ_E z v v).re = ‖v.2‖ ^ 2 :=
    hp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hA_l : ∀ z v : ℂ × ℂ,
      (TauCeti.leviForm φ_A z v v).re = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
    intro z v
    change (TauCeti.leviForm ((fun y : ℂ × ℂ ↦ ‖y.1‖ ^ 2) + φ_E) z v v).re = _
    rw [TauCeti.leviForm_add hA1.contDiffAt hA2.contDiffAt]
    simp only [LinearMap.add_apply, Complex.add_re]
    exact congrArg₂ (· + ·) (hp (ContinuousLinearMap.fst ℂ ℂ ℂ) z v) (hE_l z v)
  have hlevi_φ : ∀ z v : ℂ × ℂ, (1 / 4 : ℝ) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) ≤
      (TauCeti.leviForm φ z v v).re := fun z v ↦ by
    simpa [φ] using re_leviForm_perturbedMetric_ge_of_semipositive (φ_nef := φ_nef)
      (φ_A := φ_A) (φ_E := φ_E) (δ := 1 / 4) (ε := 1)
      (q := fun w : ℂ × ℂ ↦ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) (by norm_num) (by norm_num)
      contDiffAt_const hA_c2.contDiffAt hA2.contDiffAt
      (by simp [φ_nef, TauCeti.leviForm_def]) (by rw [hA_l]; linarith) (by rw [hE_l]; positivity)
  have hΩ_pc : Complex.IsPseudoconvex Ω := by
    let e : (Fin 2 → ℂ) ≃L[ℂ] (ℂ × ℂ) :=
      { toFun := fun x ↦ (x 0, x 1), invFun := fun p ↦ ![p.1, p.2]
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun x ↦ by ext i; fin_cases i <;> rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
        continuous_invFun := continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_fst; exact continuous_snd] }
    rw [show Ω = e '' (Set.univ.pi fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1) by
      ext ⟨w, z'⟩
      refine ⟨fun ⟨hw, hz'⟩ ↦ ⟨![w, z'], fun i _ ↦ ?_, rfl⟩,
        fun ⟨x, hx, h⟩ ↦ ?_⟩
      · fin_cases i <;> assumption
      · cases h; exact ⟨hx 0 (Set.mem_univ _), hx 1 (Set.mem_univ _)⟩]
    exact (Complex.isPseudoconvex_image_continuousLinearEquiv e).mpr
      (Complex.hasSmoothStrictlyPshExhaustion_ball_pi (0 : Fin 2 → ℂ) (R := fun _ ↦ 1)
        fun _ ↦ zero_lt_one).isPseudoconvex
  have hslice : {z' : ℂ | ((0 : ℂ), z') ∈ Ω} = Metric.ball (0 : ℂ) 1 := by
    ext z'; simp [Ω, Metric.mem_ball]
  have hφ_c : Continuous φ :=
    ((continuous_const.mul continuous_const).add (continuous_const.mul hA_c2.continuous)).add
      (continuous_const.mul hA2.continuous)
  have hf_int : IntegrableOn (fun z' : ℂ ↦ ‖(1 : ℂ)‖ ^ 2 * Real.exp (-φ (0, z')))
      {z' : ℂ | ((0 : ℂ), z') ∈ Ω} volume := by
    rw [hslice]
    exact (((continuous_const.mul (Real.continuous_exp.comp
      (hφ_c.comp (continuous_const.prodMk continuous_id)).neg)).continuousOn).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  obtain ⟨F, hF_h, hF_r, hF_i, hF_le⟩ :=
    exists_logCanonical_l2_extension_perturbedMetric volume hΩ_pc zero_lt_one
      (fun z hz ↦ by simpa [Metric.mem_ball, dist_zero_right] using hz.1)
      (by norm_num) (by norm_num) continuousOn_const hA_c2.continuous.continuousOn
      hA2.continuous.continuousOn (Complex.isPlurisubharmonicOn_coe_const 0 Ω)
      ((Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg (isOpen_ball.prod isOpen_ball)
        hA_c2.contDiffOn).mpr fun z _ v ↦ by rw [hA_l]; positivity)
      ((Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg (isOpen_ball.prod isOpen_ball)
        hA2.contDiffOn).mpr fun z _ v ↦ by rw [hE_l]; positivity)
      (f := fun _ : ℂ ↦ (1 : ℂ)) (differentiableOn_const 1) hf_int
  refine ⟨hlevi_φ, F, hF_h, fun z' hz' ↦ hF_r z' ⟨by simp, hz'⟩, hF_i, ?_⟩
  rw [hslice] at hF_le; simpa only [norm_one, one_pow, one_mul, mul_one] using hF_le

end GroundExamplesAndSharpness

end PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing
