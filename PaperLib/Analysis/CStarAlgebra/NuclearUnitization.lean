/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import Mathlib.Analysis.CStarAlgebra.Unitization

import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Nuclearity Permanence Under Forced Unitization

This module proves Brown–Ozawa's extension theorem for contractive completely positive (c.c.p.)
maps to the forced unitization $A^+ = \mathbb{C} \oplus A$ of a possibly non-unital complex
$C^*$-algebra $A$ (`PaperLib.CStarAlgebra.unitizationExtendCP`), and deduces that $A$ is nuclear
(`CStarAlgebra.IsNuclearCStarAlgebra`) if and only if its forced unitization `Unitization ℂ A` is
nuclear (`PaperLib.CStarAlgebra.isNuclearCStarAlgebra_unitization_iff`). All proofs use standard
Lean axioms.

## Main definitions

- `PaperLib.CStarAlgebra.unitizationExtendCP`: unital contractive completely positive extension of
  a c.c.p. map `φ : A →CP D` into a unital $C^*$-algebra `D` to `Unitization ℂ A →CP D`.

## Main results

- `PaperLib.CStarAlgebra.unitizationExtendCP_apply`,
  `PaperLib.CStarAlgebra.unitizationExtendCP_one`,
  `PaperLib.CStarAlgebra.unitizationExtendCP_inl`,
  `PaperLib.CStarAlgebra.unitizationExtendCP_inr`,
  `PaperLib.CStarAlgebra.isContractive_unitizationExtendCP`: evaluation, unitality, and
  contractivity API for `unitizationExtendCP`.
- `PaperLib.CStarAlgebra.isNuclearCStarAlgebra_of_unitization`: nuclearity descends from
  `Unitization ℂ A` to `A` via approximate c.c.p. retractions built from
  `CStarAlgebra.approximateUnit A`.
- `PaperLib.CStarAlgebra.isNuclearCStarAlgebra_unitization`: nuclearity ascends from `A` to
  `Unitization ℂ A` via `unitizationExtendCP` and block-diagonal matrix factorizations.
- `PaperLib.CStarAlgebra.isNuclearCStarAlgebra_unitization_iff`: equivalence
  `IsNuclearCStarAlgebra (Unitization ℂ A) ↔ IsNuclearCStarAlgebra A`.

## References

- N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics **88**, Amer. Math. Soc., 2008, Lemma 2.2.1 and Proposition 2.3.8.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Topology

namespace PaperLib.CStarAlgebra

open _root_.CStarAlgebra

section PrivateHelpers

private lemma le_iff_exists_star_mul_self {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (x y : B) :
    x ≤ y ↔ ∃ z : B, y - x = star z * z := by
  rw [← sub_nonneg, CStarAlgebra.nonneg_iff_eq_star_mul_self]

/-- Any two star-ordered partial orders on a non-unital $C^*$-algebra coincide, since both are
determined by `0 ≤ x ↔ ∃ y, x = star y * y`. -/
private lemma partialOrder_eq_of_starOrderedRing {B : Type*} [NonUnitalCStarAlgebra B]
    (p₁ p₂ : PartialOrder B)
    (h₁ : @StarOrderedRing B _ p₁ _) (h₂ : @StarOrderedRing B _ p₂ _) :
    p₁ = p₂ :=
  PartialOrder.ext fun x y ↦
    (@le_iff_exists_star_mul_self B _ p₁ h₁ x y).trans
      (@le_iff_exists_star_mul_self B _ p₂ h₂ x y).symm

/-- Canonical unital $*$-homomorphism `ℂ →⋆ₐ[ℂ] B` sending scalars to scalar multiples of `1`. -/
private def scalarStarAlgHom (B : Type*) [CStarAlgebra B] : ℂ →⋆ₐ[ℂ] B where
  toAlgHom := Algebra.ofId ℂ B
  map_star' z := by simp [Algebra.algebraMap_eq_smul_one]

private lemma scalarStarAlgHom_apply {B : Type*} [CStarAlgebra B] (z : ℂ) :
    scalarStarAlgHom B z = algebraMap ℂ B z := rfl

/-- Canonical scalar quotient `Unitization ℂ A →⋆ₐ[ℂ] ℂ` as a unital $*$-homomorphism. -/
private def unitizationFstStarAlgHom (A : Type*) [NonUnitalCStarAlgebra A] :
    Unitization ℂ A →⋆ₐ[ℂ] ℂ where
  toAlgHom := Unitization.fstHom ℂ A
  map_star' x := Unitization.fst_star x

private lemma unitizationFstStarAlgHom_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (x : Unitization ℂ A) :
    unitizationFstStarAlgHom A x = x.fst := rfl

/-- Along `CStarAlgebra.approximateUnit A`, two-sided multiplication `e ↦ e * a * e` converges to
`a`. -/
private lemma tendsto_mul_mul_approximateUnit {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (a : A) :
    Filter.Tendsto (fun e : A ↦ e * a * e) (CStarAlgebra.approximateUnit A) (𝓝 a) := by
  have hinc := CStarAlgebra.increasingApproximateUnit A
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL := Metric.tendsto_nhds.mp (hinc.tendsto_mul_right a) (ε / 2) (half_pos hε)
  have hR := Metric.tendsto_nhds.mp (hinc.tendsto_mul_left a) (ε / 2) (half_pos hε)
  filter_upwards [hinc.eventually_norm, hL, hR] with e he hLe hRe
  rw [dist_eq_norm] at hLe hRe ⊢
  have hsplit : e * a * e - a = e * (a * e - a) + (e * a - a) := by noncomm_ring
  calc ‖e * a * e - a‖
      = ‖e * (a * e - a) + (e * a - a)‖ := by rw [hsplit]
    _ ≤ ‖e * (a * e - a)‖ + ‖e * a - a‖ := norm_add_le _ _
    _ ≤ ‖e‖ * ‖a * e - a‖ + ‖e * a - a‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ 1 * ‖a * e - a‖ + ‖e * a - a‖ := by gcongr
    _ = ‖a * e - a‖ + ‖e * a - a‖ := by rw [one_mul]
    _ < ε / 2 + ε / 2 := add_lt_add hRe hLe
    _ = ε := add_halves ε

/-- A diagonal `CStarMatrix` with constant entry `b`. -/
private def diagCStarMatrix {B : Type*} [Zero B] (m : ℕ) (b : B) :
    CStarMatrix (Fin m) (Fin m) B :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin m ↦ b)

private lemma diagCStarMatrix_apply {B : Type*} [Zero B] (m : ℕ) (b : B) (i j : Fin m) :
    diagCStarMatrix m b i j = if i = j then b else 0 := rfl

private lemma diagCStarMatrix_nonneg {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (m : ℕ) {b : B} (hb : 0 ≤ b) :
    0 ≤ diagCStarMatrix m b := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  have hsum : (∑ i : Fin m, ∑ j : Fin m, star (v i) * diagCStarMatrix m b i j * v j) =
      ∑ i : Fin m, star (v i) * b * v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [diagCStarMatrix_apply]
  rw [hsum]
  exact Finset.sum_nonneg fun i _ ↦ star_left_conjugate_nonneg hb (v i)

private lemma diagCStarMatrix_le_one {D : Type*} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (m : ℕ) {d : D} (hd : d ≤ 1) :
    diagCStarMatrix m d ≤ (1 : CStarMatrix (Fin m) (Fin m) D) := by
  rw [← sub_nonneg]
  have hsub : (1 : CStarMatrix (Fin m) (Fin m) D) - diagCStarMatrix m d =
      diagCStarMatrix m (1 - d) := by
    ext i j
    by_cases h : i = j <;> simp [diagCStarMatrix_apply, h]
  rw [hsub]
  exact diagCStarMatrix_nonneg m (sub_nonneg.mpr hd)

private lemma cstarMatrix_map_mono {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →CP B) {m : ℕ} {M N : CStarMatrix (Fin m) (Fin m) A} (hMN : M ≤ N) :
    M.map φ ≤ N.map φ := by
  rw [← sub_nonneg] at hMN ⊢
  have hsub : N.map φ - M.map φ = (N - M).map φ := by
    ext i j; simp [map_sub]
  rw [hsub]
  exact φ.map_cstarMatrix_nonneg (N - M) hMN

/-- Step 1 of Brown–Ozawa Prop. 2.2.1: if `φ : A →CP D` is a c.c.p. map into a unital
$C^*$-algebra `D`, then `M.map φ ≤ ‖M‖ • 1` for every positive matrix `M ∈ M_m(A)`. -/
private lemma map_cstarMatrix_le_norm_smul_one {A D : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (φ : A →CP D) (hφ : φ.IsContractive) {m : ℕ}
    (M : CStarMatrix (Fin m) (Fin m) A) (hM : 0 ≤ M) :
    M.map φ ≤ ‖M‖ • (1 : CStarMatrix (Fin m) (Fin m) D) := by
  have hinc := CStarAlgebra.increasingApproximateUnit A
  have hle_ev : ∀ᶠ e : A in CStarAlgebra.approximateUnit A,
      (diagCStarMatrix m e * M * diagCStarMatrix m e).map φ ≤
        ‖M‖ • (1 : CStarMatrix (Fin m) (Fin m) D) := by
    filter_upwards [hinc.eventually_nonneg, hinc.eventually_norm] with e he₀ he₁
    have hE_star : star (diagCStarMatrix m e) = diagCStarMatrix m e := by
      ext i j
      rw [CStarMatrix.star_apply, diagCStarMatrix_apply, diagCStarMatrix_apply]
      by_cases h : j = i
      · subst h; simp [he₀.star_eq]
      · have h' : i ≠ j := Ne.symm h
        simp [h, h']
    have hconj : diagCStarMatrix m e * M * diagCStarMatrix m e ≤
        (‖M‖ : ℂ) • (diagCStarMatrix m e * diagCStarMatrix m e) := by
      have h := CStarAlgebra.star_left_conjugate_le_norm_smul
        (diagCStarMatrix m e) M hM.isSelfAdjoint
      rw [hE_star] at h
      convert h using 1
    have hmap := cstarMatrix_map_mono φ hconj
    have hsmul : ((‖M‖ : ℂ) • (diagCStarMatrix m e * diagCStarMatrix m e)).map φ =
        ‖M‖ • diagCStarMatrix m (φ (e * e)) := by
      ext i j
      rw [CStarMatrix.map_apply, CStarMatrix.smul_apply, map_smul, Complex.coe_smul,
        CStarMatrix.smul_apply]
      congr 1
      by_cases h : i = j
      · subst h; simp [CStarMatrix.mul_apply, diagCStarMatrix_apply]
      · simp [CStarMatrix.mul_apply, diagCStarMatrix_apply, h]
    rw [hsmul] at hmap
    have hee_nonneg : 0 ≤ φ (e * e) := by
      have : 0 ≤ star e * e := star_mul_self_nonneg e
      rw [he₀.star_eq] at this
      exact map_nonneg φ this
    have hee_norm : ‖φ (e * e)‖ ≤ 1 := by
      calc ‖φ (e * e)‖ ≤ ‖e * e‖ := hφ (e * e)
        _ ≤ ‖e‖ * ‖e‖ := norm_mul_le e e
        _ ≤ 1 * 1 := mul_le_mul he₁ he₁ (norm_nonneg e) zero_le_one
        _ = 1 := one_mul 1
    have hee_le : φ (e * e) ≤ 1 :=
      (IsSelfAdjoint.of_nonneg hee_nonneg).le_algebraMap_norm_self.trans <|
        (Algebra.algebraMap_eq_smul_one ‖φ (e * e)‖).le.trans <|
          (smul_le_smul_of_nonneg_right hee_norm zero_le_one).trans_eq (one_smul ℝ 1)
    exact hmap.trans (smul_le_smul_of_nonneg_left (diagCStarMatrix_le_one m hee_le) (norm_nonneg M))
  have htend : Filter.Tendsto
      (fun e : A ↦ (diagCStarMatrix m e * M * diagCStarMatrix m e).map φ)
      (CStarAlgebra.approximateUnit A) (𝓝 (M.map φ)) := by
    have hpi : Filter.Tendsto
        (fun (e : A) (i j : Fin m) ↦ ((diagCStarMatrix m e * M * diagCStarMatrix m e).map φ) i j)
        (CStarAlgebra.approximateUnit A) (𝓝 (fun i j : Fin m ↦ (M.map φ) i j)) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      have hentry : (fun e : A ↦ ((diagCStarMatrix m e * M * diagCStarMatrix m e).map φ) i j) =
          fun e : A ↦ φ (e * M i j * e) := by
        ext e
        simp [CStarMatrix.map_apply, CStarMatrix.mul_apply, diagCStarMatrix_apply]
      rw [hentry]
      exact (hφ.continuous.tendsto (M i j)).comp (tendsto_mul_mul_approximateUnit (M i j))
    exact hpi
  exact isClosed_Iic.mem_of_tendsto htend hle_ev

/-- The linear extension `x ↦ algebraMap ℂ D x.fst + φ x.snd` of `φ : A →ₗ[ℂ] D` to
`Unitization ℂ A`. -/
private def unitizationExtendLinear {A D : Type*} [NonUnitalCStarAlgebra A] [CStarAlgebra D]
    (φ : A →ₗ[ℂ] D) : Unitization ℂ A →ₗ[ℂ] D where
  toFun x := algebraMap ℂ D x.fst + φ x.snd
  map_add' x y := by
    simp [map_add]
    abel
  map_smul' c x := by
    simp [Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]

private lemma unitizationExtendLinear_apply {A D : Type*} [NonUnitalCStarAlgebra A]
    [CStarAlgebra D] (φ : A →ₗ[ℂ] D) (x : Unitization ℂ A) :
    unitizationExtendLinear φ x = algebraMap ℂ D x.fst + φ x.snd := rfl

private lemma unitizationExtendLinear_one {A D : Type*} [NonUnitalCStarAlgebra A]
    [CStarAlgebra D] (φ : A →ₗ[ℂ] D) :
    unitizationExtendLinear φ 1 = 1 := by
  simp [unitizationExtendLinear_apply]

private lemma unitizationExtendLinear_inr {A D : Type*} [NonUnitalCStarAlgebra A]
    [CStarAlgebra D] (φ : A →ₗ[ℂ] D) (a : A) :
    unitizationExtendLinear φ (Unitization.inr a) = φ a := by
  simp [unitizationExtendLinear_apply]

private lemma unitizationExtendLinear_inl {A D : Type*} [NonUnitalCStarAlgebra A]
    [CStarAlgebra D] (φ : A →ₗ[ℂ] D) (c : ℂ) :
    unitizationExtendLinear φ (Unitization.inl c) = algebraMap ℂ D c := by
  simp [unitizationExtendLinear_apply]

/-- `ℂ`-linear maps commute with two-sided multiplication by scalar matrices. -/
private lemma map_scalar_mul_mul_scalar {B D : Type*} [CStarAlgebra B] [CStarAlgebra D]
    (f : B →ₗ[ℂ] D) {m : ℕ}
    (S : CStarMatrix (Fin m) (Fin m) ℂ) (X : CStarMatrix (Fin m) (Fin m) B) :
    (CStarMatrix.mapₙₐ (scalarStarAlgHom B).toNonUnitalStarAlgHom S * X *
        CStarMatrix.mapₙₐ (scalarStarAlgHom B).toNonUnitalStarAlgHom S).map f =
      CStarMatrix.mapₙₐ (scalarStarAlgHom D).toNonUnitalStarAlgHom S * X.map f *
        CStarMatrix.mapₙₐ (scalarStarAlgHom D).toNonUnitalStarAlgHom S := by
  ext i j
  simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.mapₙₐ_apply,
    CStarMatrix.mapₗ_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  change f (algebraMap ℂ B (S i q) * X q p * algebraMap ℂ B (S p j)) =
    algebraMap ℂ D (S i q) * f (X q p) * algebraMap ℂ D (S p j)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one, map_smul, map_smul,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Positive definite scalar matrices bounded below by `δ • 1` (`δ > 0`) admit a positive
self-adjoint inverse square root in `CStarMatrix (Fin m) (Fin m) ℂ`. -/
private lemma exists_inv_sqrt_cstarMatrix_complex {m : ℕ}
    {X₀ : CStarMatrix (Fin m) (Fin m) ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hX₀ : δ • (1 : CStarMatrix (Fin m) (Fin m) ℂ) ≤ X₀) :
    ∃ R S : CStarMatrix (Fin m) (Fin m) ℂ,
      IsSelfAdjoint R ∧ IsSelfAdjoint S ∧ R * S = 1 ∧ S * R = 1 ∧ R * R = X₀ := by
  have : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin m) (Fin m) ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  have hX₀_nonneg : 0 ≤ X₀ := (smul_nonneg hδ.le zero_le_one).trans hX₀
  have hX₀_sa : IsSelfAdjoint X₀ := hX₀_nonneg.isSelfAdjoint
  have hspec : ∀ t ∈ spectrum ℝ X₀, δ ≤ t := by
    intro t ht
    have hsub_nonneg : 0 ≤ X₀ - algebraMap ℝ (CStarMatrix (Fin m) (Fin m) ℂ) δ := by
      rwa [Algebra.algebraMap_eq_smul_one, sub_nonneg]
    have hmem : t - δ ∈ spectrum ℝ (X₀ - algebraMap ℝ (CStarMatrix (Fin m) (Fin m) ℂ) δ) := by
      rw [spectrum.mem_iff] at ht ⊢
      have heq : algebraMap ℝ (CStarMatrix (Fin m) (Fin m) ℂ) (t - δ) -
          (X₀ - algebraMap ℝ (CStarMatrix (Fin m) (Fin m) ℂ) δ) =
          algebraMap ℝ (CStarMatrix (Fin m) (Fin m) ℂ) t - X₀ := by
        rw [map_sub]; abel
      rwa [heq]
    have hnn := spectrum_nonneg_of_nonneg hsub_nonneg hmem
    linarith
  let R : CStarMatrix (Fin m) (Fin m) ℂ := cfc Real.sqrt X₀
  let S : CStarMatrix (Fin m) (Fin m) ℂ := cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) X₀
  have hR_cont : ContinuousOn Real.sqrt (spectrum ℝ X₀) := Real.continuous_sqrt.continuousOn
  have hS_cont : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (spectrum ℝ X₀) :=
    hR_cont.inv₀ fun t ht ↦ (Real.sqrt_pos.mpr (hδ.trans_le (hspec t ht))).ne'
  refine ⟨R, S, cfc_predicate Real.sqrt X₀, cfc_predicate _ X₀, ?_, ?_, ?_⟩
  · change cfc Real.sqrt X₀ * cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) X₀ = 1
    rw [← cfc_mul Real.sqrt (fun t : ℝ ↦ (Real.sqrt t)⁻¹) X₀ hR_cont hS_cont,
      ← cfc_one (R := ℝ) X₀]
    refine cfc_congr fun t ht ↦ ?_
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hδ.trans_le (hspec t ht))).ne'
  · change cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) X₀ * cfc Real.sqrt X₀ = 1
    rw [← cfc_mul (fun t : ℝ ↦ (Real.sqrt t)⁻¹) Real.sqrt X₀ hS_cont hR_cont,
      ← cfc_one (R := ℝ) X₀]
    refine cfc_congr fun t ht ↦ ?_
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hδ.trans_le (hspec t ht))).ne'
  · change cfc Real.sqrt X₀ * cfc Real.sqrt X₀ = X₀
    rw [← cfc_mul Real.sqrt Real.sqrt X₀ hR_cont hR_cont]
    conv_rhs => rw [← cfc_id ℝ X₀]
    refine cfc_congr fun t ht ↦ ?_
    exact Real.mul_self_sqrt (hδ.le.trans (hspec t ht))

/-- Step 2 of Brown–Ozawa Prop. 2.2.1: `unitizationExtendLinear φ` is completely positive when
`φ : A →CP D` is contractive. -/
private lemma unitizationExtendLinear_map_cstarMatrix_nonneg {A D : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (φ : A →CP D) (hφ : φ.IsContractive) (m : ℕ)
    (X : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)) (hX : 0 ≤ X) :
    0 ≤ X.map (unitizationExtendLinear φ.toLinearMap) := by
  let φExt := unitizationExtendLinear φ.toLinearMap
  suffices hpos : ∀ δ : ℝ, 0 < δ →
      0 ≤ (X + δ • (1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A))).map φExt by
    have htend : Filter.Tendsto
        (fun n : ℕ ↦
          (X + (((n : ℝ) + 1)⁻¹) • (1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A))).map φExt)
        Filter.atTop (𝓝 (X.map φExt)) := by
      have heq : (fun n : ℕ ↦
          (X + (((n : ℝ) + 1)⁻¹) • (1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A))).map φExt) =
          fun n : ℕ ↦ X.map φExt + (((n : ℝ) + 1)⁻¹) • (1 : CStarMatrix (Fin m) (Fin m) D) := by
        ext n i j
        simp only [CStarMatrix.map_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply,
          map_add, ← Complex.coe_smul, map_smul]
        congr 1
        by_cases h : i = j
        · subst h
          simp [φExt, unitizationExtendLinear_one]
        · simp [h]
      rw [heq]
      simpa using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat.congr fun (n : ℕ) ↦
            one_div ((n : ℝ) + 1)).smul
          (tendsto_const_nhds (x := (1 : CStarMatrix (Fin m) (Fin m) D))))
    exact CStarAlgebra.isClosed_nonneg.mem_of_tendsto htend
      (Filter.Eventually.of_forall fun n ↦ hpos (((n : ℝ) + 1)⁻¹) (by positivity))
  intro δ hδ
  set X' : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A) := X + δ • 1
  have hX'_nonneg : 0 ≤ X' := add_nonneg hX (smul_nonneg hδ.le zero_le_one)
  let fstM : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A) →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ :=
    CStarMatrix.mapₙₐ (unitizationFstStarAlgHom A).toNonUnitalStarAlgHom
  let inrM : CStarMatrix (Fin m) (Fin m) A →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) (Unitization ℂ A) :=
    CStarMatrix.mapₙₐ (Unitization.inrNonUnitalStarAlgHom ℂ A)
  let inlM : CStarMatrix (Fin m) (Fin m) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) (Unitization ℂ A) :=
    CStarMatrix.mapₙₐ (scalarStarAlgHom (Unitization ℂ A)).toNonUnitalStarAlgHom
  let algM : CStarMatrix (Fin m) (Fin m) ℂ →⋆ₙₐ[ℂ] CStarMatrix (Fin m) (Fin m) D :=
    CStarMatrix.mapₙₐ (scalarStarAlgHom D).toNonUnitalStarAlgHom
  have hfst_one : fstM 1 = 1 := by
    refine CStarMatrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h; simp [fstM, unitizationFstStarAlgHom_apply]
    · simp [fstM, unitizationFstStarAlgHom_apply, h]
  have hinl_one : inlM 1 = 1 := by
    refine CStarMatrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h; simp [inlM, scalarStarAlgHom_apply]
    · simp [inlM, scalarStarAlgHom_apply, h]
  have hfst_inl (M : CStarMatrix (Fin m) (Fin m) ℂ) : fstM (inlM M) = M := by
    refine CStarMatrix.ext fun i j ↦ ?_
    simp [fstM, inlM, unitizationFstStarAlgHom_apply, scalarStarAlgHom_apply,
      Unitization.algebraMap_eq_inl]
  set X₀ : CStarMatrix (Fin m) (Fin m) ℂ := fstM X'
  have hX₀_ge : δ • (1 : CStarMatrix (Fin m) (Fin m) ℂ) ≤ X₀ := by
    have hfstX : 0 ≤ fstM X := map_nonneg fstM hX
    have hX₀_eq : X₀ = fstM X + δ • 1 := by
      rw [show X₀ = fstM (X + δ • 1) from rfl, map_add]
      congr 1
      refine CStarMatrix.ext fun i j ↦ ?_
      change (δ • (1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)) i j).fst =
        δ • (1 : CStarMatrix (Fin m) (Fin m) ℂ) i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hX₀_eq]
    exact le_add_of_nonneg_left hfstX
  obtain ⟨R, S, hR_sa, hS_sa, hRS, hSR, hRR⟩ := exists_inv_sqrt_cstarMatrix_complex hδ hX₀_ge
  set Y : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A) := inlM S * X' * inlM S
  have hY_nonneg : 0 ≤ Y := by
    have hS_inl_sa : star (inlM S) = inlM S := by rw [← map_star, hS_sa.star_eq]
    simpa [Y, hS_inl_sa] using star_left_conjugate_nonneg hX'_nonneg (inlM S)
  have hfstY : fstM Y = 1 := by
    calc fstM Y = fstM (inlM S) * fstM X' * fstM (inlM S) := by simp [Y, map_mul]
      _ = S * X₀ * S := by rw [hfst_inl]
      _ = S * (R * R) * S := by rw [hRR]
      _ = (S * R) * (R * S) := by simp [mul_assoc]
      _ = 1 := by rw [hSR, hRS, one_mul]
  let C : CStarMatrix (Fin m) (Fin m) A := Y.map (fun z : Unitization ℂ A ↦ z.snd)
  have hY_eq : Y = 1 + inrM C := by
    refine CStarMatrix.ext fun i j ↦ ?_
    have hfst_ij : (Y i j).fst = (1 : CStarMatrix (Fin m) (Fin m) ℂ) i j := by
      simpa [fstM, unitizationFstStarAlgHom_apply] using CStarMatrix.ext_iff.mpr hfstY i j
    have h1 : ((1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)) i j).fst =
        (1 : CStarMatrix (Fin m) (Fin m) ℂ) i j := by
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    have h2 : ((1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)) i j).snd = 0 := by
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    apply Unitization.ext
    · simp [inrM, C, hfst_ij, h1]
    · simp [inrM, C, h2]
  have hinr_inj : Function.Injective inrM :=
    CStarMatrix.map_injective (Unitization.inr_injective (R := ℂ) (A := A))
  have hC_sa : IsSelfAdjoint C := by
    have hinrC_sa : IsSelfAdjoint (inrM C) := by
      have : inrM C = Y - 1 := eq_sub_of_add_eq' hY_eq.symm
      rw [this]
      exact hY_nonneg.isSelfAdjoint.sub (IsSelfAdjoint.one _)
    exact hinr_inj (by rw [map_star, hinrC_sa.star_eq])
  have hneg_le : -(1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)) ≤ inrM C := by
    rw [← sub_nonneg, sub_neg_eq_add, add_comm]
    exact hY_eq ▸ hY_nonneg
  have hCneg_norm : ‖C⁻‖ ≤ 1 := by
    have hmap_negPart : inrM (C⁻) = (inrM C)⁻ := by
      rw [CFC.negPart_def, CFC.negPart_def]
      exact inrM.map_cfcₙ (·⁻ : ℝ → ℝ) C
        (by fun_prop : Continuous (·⁻ : ℝ → ℝ)).continuousOn
        (by simp)
        (NonUnitalStarAlgHom.isometry inrM hinr_inj).continuous
        hC_sa (hC_sa.map inrM)
    have hiso : ‖inrM (C⁻)‖ = ‖C⁻‖ := NonUnitalStarAlgHom.norm_map inrM hinr_inj (C⁻)
    have hanti := CStarAlgebra.norm_negPart_anti hneg_le
    have hone_negPart : (-(1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)))⁻ = 1 := by
      rw [CFC.negPart_neg, (CFC.posPart_eq_self _).mpr zero_le_one]
    have hnorm_one : ‖(1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A))‖ ≤ 1 := by
      by_cases hne : Nonempty (Fin m)
      · exact norm_one.le
      · have : Subsingleton (CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)) :=
          ⟨fun a b ↦ CStarMatrix.ext fun i _ ↦ (hne ⟨i⟩).elim⟩
        rw [Subsingleton.elim (1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)) 0, norm_zero]
        exact zero_le_one
    calc ‖C⁻‖ = ‖inrM (C⁻)‖ := hiso.symm
      _ = ‖(inrM C)⁻‖ := by rw [hmap_negPart]
      _ ≤ ‖(-(1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)))⁻‖ := hanti
      _ = ‖(1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A))‖ := by rw [hone_negPart]
      _ ≤ 1 := hnorm_one
  have hY_map_nonneg : 0 ≤ Y.map φExt := by
    have hY_map : Y.map φExt = 1 + C⁺.map φ - C⁻.map φ := by
      have hdecomp : C = C⁺ - C⁻ := (CFC.posPart_sub_negPart C hC_sa).symm
      refine CStarMatrix.ext fun i j ↦ ?_
      rw [hY_eq]
      change φExt ((1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)) i j +
          Unitization.inr (C i j)) =
        (1 : CStarMatrix (Fin m) (Fin m) D) i j + φ (C⁺ i j) - φ (C⁻ i j)
      have h1 : φExt ((1 : CStarMatrix (Fin m) (Fin m) (Unitization ℂ A)) i j) =
          (1 : CStarMatrix (Fin m) (Fin m) D) i j := by
        by_cases h : i = j
        · subst h
          simp only [CStarMatrix.one_apply_eq, φExt, unitizationExtendLinear_one]
        · simp only [CStarMatrix.one_apply_ne h, map_zero]
      have hCij : C i j = C⁺ i j - C⁻ i j := CStarMatrix.ext_iff.mpr hdecomp i j
      rw [map_add, h1, unitizationExtendLinear_inr, hCij, map_sub]
      abel
    rw [hY_map]
    have hpos_part : 0 ≤ C⁺.map φ := φ.map_cstarMatrix_nonneg C⁺ (CFC.posPart_nonneg C)
    have hneg_part : C⁻.map φ ≤ 1 :=
      (map_cstarMatrix_le_norm_smul_one φ hφ C⁻ (CFC.negPart_nonneg C)).trans <|
        (smul_le_smul_of_nonneg_right hCneg_norm zero_le_one).trans_eq (one_smul ℝ 1)
    have h1sub : 0 ≤ (1 : CStarMatrix (Fin m) (Fin m) D) - C⁻.map φ := sub_nonneg.mpr hneg_part
    have hrearr : (1 : CStarMatrix (Fin m) (Fin m) D) + C⁺.map φ - C⁻.map φ =
        (1 - C⁻.map φ) + C⁺.map φ := by abel
    rw [hrearr]
    exact add_nonneg h1sub hpos_part
  have hX'_eq : X' = inlM R * Y * inlM R := by
    symm
    calc inlM R * Y * inlM R
        = (inlM R * inlM S) * X' * (inlM S * inlM R) := by simp [Y, mul_assoc]
      _ = inlM (R * S) * X' * inlM (S * R) := by simp [← map_mul]
      _ = 1 * X' * 1 := by rw [hRS, hSR, hinl_one]
      _ = X' := by simp
  rw [hX'_eq, map_scalar_mul_mul_scalar]
  have hR_alg_sa : star (algM R) = algM R := by rw [← map_star, hR_sa.star_eq]
  have hconj_pos := star_left_conjugate_nonneg hY_map_nonneg (algM R)
  rw [hR_alg_sa] at hconj_pos
  exact hconj_pos

/-- Sum of two completely positive maps. -/
private def cpAdd {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ₁ φ₂ : A →CP B) : A →CP B where
  toLinearMap := φ₁.toLinearMap + φ₂.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h : M.map (φ₁.toLinearMap + φ₂.toLinearMap) = M.map φ₁ + M.map φ₂ := by
      ext i j; rfl
    rw [h]
    exact add_nonneg (φ₁.map_cstarMatrix_nonneg M hM) (φ₂.map_cstarMatrix_nonneg M hM)

end PrivateHelpers

section UnitizationExtension

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [PartialOrder (Unitization ℂ A)] [StarOrderedRing (Unitization ℂ A)]
  {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

/-- Brown–Ozawa unital c.c.p. extension of a contractive completely positive map `φ : A →CP D`
into a unital $C^*$-algebra `D` to the forced unitization `Unitization ℂ A`, defined by
`x ↦ algebraMap ℂ D x.fst + φ x.snd`. -/
def unitizationExtendCP (φ : A →CP D) (hφ : φ.IsContractive) : Unitization ℂ A →CP D where
  toLinearMap := unitizationExtendLinear φ.toLinearMap
  map_cstarMatrix_nonneg' m X hX := by
    have hpo : ‹PartialOrder (Unitization ℂ A)› = Unitization.instPartialOrder :=
      partialOrder_eq_of_starOrderedRing _ _ inferInstance inferInstance
    have hX' : @LE.le (CStarMatrix (Fin m) (Fin m) (Unitization ℂ A))
        (@Preorder.toLE _ (@PartialOrder.toPreorder _
          (@CStarMatrix.instPartialOrder (Unitization ℂ A) _ Unitization.instPartialOrder
            Unitization.instStarOrderedRing (Fin m) _))) 0 X := by
      cases hpo
      exact hX
    exact unitizationExtendLinear_map_cstarMatrix_nonneg φ hφ m X hX'

/-- Pointwise evaluation of `PaperLib.CStarAlgebra.unitizationExtendCP`. -/
@[grind =]
theorem unitizationExtendCP_apply (φ : A →CP D) (hφ : φ.IsContractive) (x : Unitization ℂ A) :
    unitizationExtendCP φ hφ x = algebraMap ℂ D x.fst + φ x.snd := by
  rfl

/-- `PaperLib.CStarAlgebra.unitizationExtendCP` is unital. -/
@[simp, grind =]
theorem unitizationExtendCP_one (φ : A →CP D) (hφ : φ.IsContractive) :
    unitizationExtendCP φ hφ 1 = 1 :=
  unitizationExtendLinear_one φ.toLinearMap

/-- `PaperLib.CStarAlgebra.unitizationExtendCP` restricts to `algebraMap ℂ D` on scalars. -/
@[simp, grind =]
theorem unitizationExtendCP_inl (φ : A →CP D) (hφ : φ.IsContractive) (c : ℂ) :
    unitizationExtendCP φ hφ (Unitization.inl c) = algebraMap ℂ D c :=
  unitizationExtendLinear_inl φ.toLinearMap c

/-- `PaperLib.CStarAlgebra.unitizationExtendCP` restricts to `φ` on `A`. -/
@[simp, grind =]
theorem unitizationExtendCP_inr (φ : A →CP D) (hφ : φ.IsContractive) (a : A) :
    unitizationExtendCP φ hφ (Unitization.inr a) = φ a :=
  unitizationExtendLinear_inr φ.toLinearMap a

/-- `PaperLib.CStarAlgebra.unitizationExtendCP` is contractive. -/
theorem isContractive_unitizationExtendCP (φ : A →CP D) (hφ : φ.IsContractive) :
    (unitizationExtendCP φ hφ).IsContractive :=
  (CompletelyPositiveMap.isContractive_iff_map_one_le_one (unitizationExtendCP φ hφ)).mpr
    (unitizationExtendCP_one φ hφ).le

end UnitizationExtension

section NuclearityPermanence

/-- Nuclearity descends from the forced unitization `Unitization ℂ A` to `A` via approximate
c.c.p. retractions built from the canonical approximate unit `CStarAlgebra.approximateUnit A`. -/
theorem isNuclearCStarAlgebra_of_unitization.{u} {A : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [PartialOrder (Unitization ℂ A)] [StarOrderedRing (Unitization ℂ A)]
    [IsNuclearCStarAlgebra (Unitization ℂ A)] : IsNuclearCStarAlgebra A := by
  refine IsNuclearCStarAlgebra.of_approx_ccp_retract (B := Unitization ℂ A) fun F {δ} hδ ↦ ?_
  have hinc := CStarAlgebra.increasingApproximateUnit A
  have hF_ev : ∀ᶠ e : A in CStarAlgebra.approximateUnit A,
      0 ≤ e ∧ ‖e‖ ≤ 1 ∧ ∀ a ∈ F, ‖e * a * e - a‖ < δ := by
    have hF_all : ∀ᶠ e : A in CStarAlgebra.approximateUnit A, ∀ a ∈ F, ‖e * a * e - a‖ < δ := by
      rw [Filter.eventually_all_finset]
      intro a _
      have h := Metric.tendsto_nhds.mp (tendsto_mul_mul_approximateUnit a) δ hδ
      filter_upwards [h] with e he
      simpa [dist_eq_norm] using he
    filter_upwards [hinc.eventually_nonneg, hinc.eventually_norm, hF_all] with e he₀ he₁ heF
    exact ⟨he₀, he₁, heF⟩
  obtain ⟨e, he₀, he₁, heF⟩ := hF_ev.exists
  let ι : A →CP Unitization ℂ A :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom (Unitization.inrNonUnitalStarAlgHom ℂ A)
  have hι : ι.IsContractive := CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _
  have hconj_eq (x : Unitization ℂ A) :
      (Unitization.inr (x.fst • (e * e) + e * x.snd * e) : Unitization ℂ A) =
        star (Unitization.inr e : Unitization ℂ A) * x * (Unitization.inr e : Unitization ℂ A) := by
    have hx : x = Unitization.inl x.fst + Unitization.inr x.snd :=
      (Unitization.inl_fst_add_inr_snd_eq x).symm
    conv_rhs => rw [hx]
    rw [← Unitization.inr_star, he₀.star_eq]
    simp [mul_add, add_mul, Unitization.inr_mul, Unitization.inr_add, Unitization.inr_smul,
      Unitization.inr_mul_inl, mul_assoc]
  let ρ : Unitization ℂ A →CP A :=
    { toLinearMap :=
        { toFun x := x.fst • (e * e) + e * x.snd * e
          map_add' x y := by
            simp only [Unitization.fst_add, Unitization.snd_add, add_smul, mul_add, add_mul]
            abel
          map_smul' c x := by
            simp only [Unitization.fst_smul, Unitization.snd_smul, RingHom.id_apply, smul_add,
              smul_smul, mul_smul_comm, smul_mul_assoc, smul_eq_mul] }
      map_cstarMatrix_nonneg' k M hM := by
        let inrM : CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ]
            CStarMatrix (Fin k) (Fin k) (Unitization ℂ A) :=
          CStarMatrix.mapₙₐ (Unitization.inrNonUnitalStarAlgHom ℂ A)
        have hinj : Function.Injective inrM :=
          CStarMatrix.map_injective (Unitization.inr_injective (R := ℂ) (A := A))
        rw [← NonUnitalStarAlgHom.map_le_map_iff inrM hinj, map_zero]
        refine le_of_le_of_eq
          ((CompletelyPositiveMap.conj (Unitization.inr e : Unitization ℂ A)).map_cstarMatrix_nonneg
            M hM) ?_
        exact CStarMatrix.ext fun i j ↦ (hconj_eq (M i j)).symm }
  have hρ : ρ.IsContractive := fun x ↦ by
    have hnorm : ‖ρ x‖ = ‖CompletelyPositiveMap.conj (Unitization.inr e : Unitization ℂ A) x‖ := by
      rw [← Unitization.norm_inr (𝕜 := ℂ)]
      exact congrArg norm (hconj_eq x)
    rw [hnorm]
    exact CompletelyPositiveMap.isContractive_conj
      (by simpa [Unitization.norm_inr] using he₁) x
  refine ⟨ι, ρ, hι, hρ, fun a ha ↦ ?_⟩
  have hcomp : ρ (ι a) = e * a * e := by
    change (0 : ℂ) • (e * e) + e * a * e = e * a * e
    simp
  rw [hcomp]
  exact heF a ha

/-- Nuclearity ascends from `A` to its forced unitization `Unitization ℂ A` via
`CStarAlgebra.unitizationExtendCP` and `(k + 1) × (k + 1)` block-diagonal matrix factorizations. -/
theorem isNuclearCStarAlgebra_unitization.{u} {A : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [PartialOrder (Unitization ℂ A)] [StarOrderedRing (Unitization ℂ A)]
    [IsNuclearCStarAlgebra A] : IsNuclearCStarAlgebra (Unitization ℂ A) where
  approx_cpap F {ε} hε := by
    classical
    obtain ⟨k, ψ, η, hψ, hη, hF⟩ :=
      IsNuclearCStarAlgebra.approx_cpap (F.image fun x : Unitization ℂ A ↦ x.snd) hε
    let ψ_ext : Unitization ℂ A →CP CStarMatrix (Fin k) (Fin k) ℂ :=
      unitizationExtendCP ψ hψ
    let fst1 : Unitization ℂ A →CP CStarMatrix (Fin 1) (Fin 1) ℂ :=
      CompletelyPositiveMap.ofNonUnitalStarAlgHom
        ((CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).toNonUnitalStarAlgHom.comp
          (unitizationFstStarAlgHom A).toNonUnitalStarAlgHom)
    let Ψ : Unitization ℂ A →CP CStarMatrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom
        (CStarMatrix.blockDiagStarAlgHom k 1)).comp (ψ_ext.prod fst1)
    have hΨ : Ψ.IsContractive :=
      (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _).comp
        ((isContractive_unitizationExtendCP ψ hψ).prod
          (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _))
    have hη1_nonneg : 0 ≤ η 1 := map_nonneg η zero_le_one
    have hη1_norm : ‖η 1‖ ≤ 1 := by
      refine (hη 1).trans ?_
      by_cases hne : Nonempty (Fin k)
      · exact norm_one.le
      · have : Subsingleton (CStarMatrix (Fin k) (Fin k) ℂ) :=
          ⟨fun a b ↦ CStarMatrix.ext fun i _ ↦ (hne ⟨i⟩).elim⟩
        rw [Subsingleton.elim (1 : CStarMatrix (Fin k) (Fin k) ℂ) 0, norm_zero]
        exact zero_le_one
    have hb_nonneg : 0 ≤ (1 : Unitization ℂ A) - Unitization.inr (η 1) := by
      rw [sub_nonneg]
      have hinr_nn : 0 ≤ (Unitization.inr (η 1) : Unitization ℂ A) :=
        map_nonneg (Unitization.inrNonUnitalStarAlgHom ℂ A) hη1_nonneg
      exact (IsSelfAdjoint.of_nonneg hinr_nn).le_algebraMap_norm_self.trans <|
        (Algebra.algebraMap_eq_smul_one ‖(Unitization.inr (η 1) : Unitization ℂ A)‖).le.trans <|
          (smul_le_smul_of_nonneg_right
            (by simpa [Unitization.norm_inr] using hη1_norm) zero_le_one).trans_eq
            (one_smul ℝ 1)
    obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb_nonneg
    let η₁ : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) ℂ →CP Unitization ℂ A :=
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom
        (Unitization.inrNonUnitalStarAlgHom ℂ A)).comp
          (η.comp (CStarMatrix.compressLeftCP k 1))
    let η₂ : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) ℂ →CP Unitization ℂ A :=
      (CompletelyPositiveMap.conj s).comp
        ((CompletelyPositiveMap.ofNonUnitalStarAlgHom
            (scalarStarAlgHom (Unitization ℂ A)).toNonUnitalStarAlgHom).comp
          ((CompletelyPositiveMap.ofNonUnitalStarAlgHom
              (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm.toNonUnitalStarAlgHom).comp
            (CStarMatrix.compressRightCP k 1)))
    let Η : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) ℂ →CP Unitization ℂ A := cpAdd η₁ η₂
    have hη₂_apply (Z : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
        η₂ Z = (CStarMatrix.compressRightCP k 1 Z 0 0) •
          ((1 : Unitization ℂ A) - Unitization.inr (η 1)) := by
      change star s * algebraMap ℂ (Unitization ℂ A) (CStarMatrix.compressRightCP k 1 Z 0 0) * s = _
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, ← hs]
    have hΗ_one : Η 1 = 1 := by
      have hL1 : CStarMatrix.compressLeftCP k 1 1 = 1 := by
        ext i j; simp [CStarMatrix.one_apply, Fin.castAdd_inj]
      have hR1 : CStarMatrix.compressRightCP k 1 1 0 0 = 1 := by
        simp
      change Unitization.inr (η (CStarMatrix.compressLeftCP k 1 1)) + η₂ 1 = 1
      rw [hL1, hη₂_apply, hR1, one_smul, add_sub_cancel]
    have hΗ : Η.IsContractive :=
      (CompletelyPositiveMap.isContractive_iff_map_one_le_one Η).mpr hΗ_one.le
    refine ⟨k + 1, Ψ, Η, hΨ, hΗ, fun x hx ↦ ?_⟩
    have hΨ_L : CStarMatrix.compressLeftCP k 1 (Ψ x) = ψ_ext x :=
      CStarMatrix.compressLeftCP_blockDiag k 1 (ψ_ext x) (fst1 x)
    have hΨ_R : CStarMatrix.compressRightCP k 1 (Ψ x) 0 0 = x.fst := by
      rw [show CStarMatrix.compressRightCP k 1 (Ψ x) = fst1 x from
        CStarMatrix.compressRightCP_blockDiag k 1 (ψ_ext x) (fst1 x)]
      rfl
    have hΗΨ : Η (Ψ x) - x = Unitization.inr (η (ψ x.snd) - x.snd) := by
      have hx_decomp : x = x.fst • (1 : Unitization ℂ A) + Unitization.inr x.snd := by
        rw [← Algebra.algebraMap_eq_smul_one, Unitization.algebraMap_eq_inl]
        exact (Unitization.inl_fst_add_inr_snd_eq x).symm
      have hψ_ext : ψ_ext x = x.fst • (1 : CStarMatrix (Fin k) (Fin k) ℂ) + ψ x.snd := by
        rw [unitizationExtendCP_apply, Algebra.algebraMap_eq_smul_one]
      have hΗval : Η (Ψ x) = x.fst • (1 : Unitization ℂ A) + Unitization.inr (η (ψ x.snd)) := by
        change Unitization.inr (η (CStarMatrix.compressLeftCP k 1 (Ψ x))) + η₂ (Ψ x) = _
        rw [hΨ_L, hη₂_apply, hΨ_R, hψ_ext, map_add, map_smul, Unitization.inr_add,
          Unitization.inr_smul, smul_sub]
        abel
      calc Η (Ψ x) - x
          = (x.fst • (1 : Unitization ℂ A) + Unitization.inr (η (ψ x.snd))) -
              (x.fst • (1 : Unitization ℂ A) + Unitization.inr x.snd) := by rw [hΗval, ← hx_decomp]
        _ = Unitization.inr (η (ψ x.snd)) - Unitization.inr x.snd := by abel
        _ = Unitization.inr (η (ψ x.snd) - x.snd) := (Unitization.inr_sub ℂ _ _).symm
    rw [hΗΨ, Unitization.norm_inr]
    exact hF x.snd (Finset.mem_image_of_mem (fun z : Unitization ℂ A ↦ z.snd) hx)

/-- A (possibly non-unital) complex $C^*$-algebra `A` is nuclear if and only if its forced
unitization `Unitization ℂ A` is nuclear. -/
theorem isNuclearCStarAlgebra_unitization_iff.{u} {A : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [PartialOrder (Unitization ℂ A)] [StarOrderedRing (Unitization ℂ A)] :
    IsNuclearCStarAlgebra (Unitization ℂ A) ↔ IsNuclearCStarAlgebra A :=
  ⟨fun _ ↦ isNuclearCStarAlgebra_of_unitization, fun _ ↦ isNuclearCStarAlgebra_unitization⟩

end NuclearityPermanence

end PaperLib.CStarAlgebra
