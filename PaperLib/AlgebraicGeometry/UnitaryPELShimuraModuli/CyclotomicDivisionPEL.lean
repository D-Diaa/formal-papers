module

public import PaperLib.AlgebraicGeometry.ShimuraVarieties.ReflexField
public import PaperLib.AlgebraicGeometry.UnitaryPELShimuraModuli.SimplePELDatum
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases

/-!
# Cyclotomic Field CM Decomposition and Cyclic Cubic CM Extension

This module builds the arithmetic foundation for the degree-3 cyclotomic division algebra PEL
datum over `F = CyclotomicField 8 ℚ`, verified strictly from standard Lean axioms:
1. The CM decomposition `cyclotomicEightQuadDecomp` and lifted CM type `cyclotomicEightCMType`.
2. The cyclic cubic CM extension `CyclotomicEightCubicExt = F[X] / (X^3 + X^2 - 4X + 1)` with
   Galois generator `cubicSigma`, complex conjugation `cubicConj`, and `(4 + i)`-adic norm-descent
   obstruction `norm_cubicSigma_ne_cyclicUnit_core`.
3. Ordered real roots `cubicRoot`, complex embeddings `cubicEmb`, and trace positivity
   `algTrace_cubicExt_mul_cubicConj_pos`.

## Main declarations

* `UnitaryPELShimura.isCMField_cyclotomicEight`, `UnitaryPELShimura.cyclotomicEightQuadDecomp`,
  `UnitaryPELShimura.cyclotomicEightCMType`.
* `UnitaryPELShimura.CyclotomicEightCubicExt`, `UnitaryPELShimura.cubicSigma`,
  `UnitaryPELShimura.cubicConj`, `UnitaryPELShimura.norm_cubicSigma_ne_cyclicUnit_core`.
* `UnitaryPELShimura.cubicRoot`, `UnitaryPELShimura.cubicEmb`,
  `UnitaryPELShimura.algTrace_cubicExt_mul_cubicConj_pos`.
-/

public section

open Polynomial NumberField NumberField.IsCMField
open scoped Matrix TensorProduct

namespace UnitaryPELShimura

/-! ### 1. CM Decomposition of `CyclotomicField 8 ℚ` -/

section CyclotomicEightCM

private theorem isCyclotomicExtension_eight :
    IsCyclotomicExtension ({8} : Set ℕ) ℚ (CyclotomicField 8 ℚ) := by
  convert CyclotomicField.isCyclotomicExtension 8 ℚ
  exact Algebra.algebra_ext _ _ fun q ↦ RingHom.congr_fun (Subsingleton.elim _ _) q

local instance instIsCyclotomicExtensionEight :
    IsCyclotomicExtension ({8} : Set ℕ) ℚ (CyclotomicField 8 ℚ) := isCyclotomicExtension_eight

/-- `CyclotomicField 8 ℚ` is a CM number field. -/
theorem isCMField_cyclotomicEight : IsCMField (CyclotomicField 8 ℚ) :=
  IsCyclotomicExtension.Rat.isCMField (CyclotomicField 8 ℚ) (S := ({8} : Set ℕ)) ⟨8, rfl, by decide⟩

local instance instIsCMFieldCyclotomicEight : IsCMField (CyclotomicField 8 ℚ) :=
  isCMField_cyclotomicEight

/-- Primitive 8th root of unity `ζ₈ ∈ CyclotomicField 8 ℚ`. -/
noncomputable def cyclotomicEightZeta : CyclotomicField 8 ℚ :=
  IsCyclotomicExtension.zeta 8 ℚ (CyclotomicField 8 ℚ)

/-- Definitional unfolding of `cyclotomicEightZeta`. -/
theorem cyclotomicEightZeta_def :
    cyclotomicEightZeta = IsCyclotomicExtension.zeta 8 ℚ (CyclotomicField 8 ℚ) := by
  rw [cyclotomicEightZeta]

/-- Canonical primitive 4th root of unity `i = ζ₈^2 ∈ CyclotomicField 8 ℚ`. -/
noncomputable def cyclotomicEightI : CyclotomicField 8 ℚ := cyclotomicEightZeta ^ 2

/-- Definitional unfolding of `cyclotomicEightI`. -/
theorem cyclotomicEightI_def : cyclotomicEightI = cyclotomicEightZeta ^ 2 := by
  rw [cyclotomicEightI]

/-- Canonical square root of `2`: `√2 = ζ₈ - ζ₈^3 ∈ CyclotomicField 8 ℚ`. -/
noncomputable def cyclotomicEightSqrt2 : CyclotomicField 8 ℚ :=
  cyclotomicEightZeta - cyclotomicEightZeta ^ 3

/-- Definitional unfolding of `cyclotomicEightSqrt2`. -/
theorem cyclotomicEightSqrt2_def :
    cyclotomicEightSqrt2 = cyclotomicEightZeta - cyclotomicEightZeta ^ 3 := by
  rw [cyclotomicEightSqrt2]

private theorem minpoly_cyclotomicEightZeta : minpoly ℚ cyclotomicEightZeta = 1 + X ^ 4 := by
  have hζ := IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ)
  have h8 := cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := 2) Nat.prime_two
  norm_num at h8
  rw [cyclotomicEightZeta, ← hζ.minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic.irreducible_rat (by norm_num)), h8]; ring

/-- Relation `ζ₈^4 = -1` in `CyclotomicField 8 ℚ`. -/
theorem cyclotomicEightZeta_pow_four : cyclotomicEightZeta ^ 4 = -1 := by
  have h0 := minpoly.aeval ℚ cyclotomicEightZeta
  rw [minpoly_cyclotomicEightZeta, map_add, map_one, map_pow, aeval_X] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- Nonvanishing of `cyclotomicEightZeta`. -/
theorem cyclotomicEightZeta_ne_zero : cyclotomicEightZeta ≠ 0 := fun h ↦ by
  have h4 := congrArg (· ^ 4) h; rw [cyclotomicEightZeta_pow_four, zero_pow (by norm_num)] at h4
  exact one_ne_zero (neg_eq_zero.mp h4)

/-- Relation `i^2 = -1` for `cyclotomicEightI`. -/
theorem cyclotomicEightI_sq : cyclotomicEightI ^ 2 = -1 := by
  rw [cyclotomicEightI, ← pow_mul]; exact cyclotomicEightZeta_pow_four

/-- Relation `(√2)^2 = 2` for `cyclotomicEightSqrt2`. -/
theorem cyclotomicEightSqrt2_sq : cyclotomicEightSqrt2 ^ 2 = 2 := by
  have h4 := cyclotomicEightZeta_pow_four
  have h6 : cyclotomicEightZeta ^ 6 = -cyclotomicEightZeta ^ 2 := by
    rw [show (6 : ℕ) = 4 + 2 by decide, pow_add, h4, neg_one_mul]
  rw [cyclotomicEightSqrt2]; linear_combination -2 * h4 + h6

/-- Decomposition identity `√2 * (1 + i) = 2 * ζ₈`. -/
theorem cyclotomicEight_two_mul_zeta :
    cyclotomicEightSqrt2 * (1 + cyclotomicEightI) = 2 * cyclotomicEightZeta := by
  have h5 : cyclotomicEightZeta ^ 5 = -cyclotomicEightZeta := by
    rw [show (5 : ℕ) = 4 + 1 by decide, pow_add, cyclotomicEightZeta_pow_four, pow_one, neg_one_mul]
  rw [cyclotomicEightSqrt2, cyclotomicEightI]; linear_combination -h5

/-- Degree `[CyclotomicField 8 ℚ : ℚ] = 4`. -/
theorem finrank_cyclotomicEight : Module.finrank ℚ (CyclotomicField 8 ℚ) = 4 := by
  rw [IsCyclotomicExtension.finrank (CyclotomicField 8 ℚ)
    (cyclotomic.irreducible_rat (by norm_num : 0 < 8))]; decide

private noncomputable def omega1 : ℂ := ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I)

private theorem omega1_sq : omega1 ^ 2 = Complex.I := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  rw [show omega1 ^ 2 = ((Real.sqrt 2 : ℂ) ^ 2 / 4) * (1 + Complex.I) ^ 2 by simp [omega1]; ring,
    hsq2]
  linear_combination Complex.I_sq / 2

private theorem omega1_pow_four : omega1 ^ 4 = -1 := by
  rw [show omega1 ^ 4 = (omega1 ^ 2) ^ 2 by ring, omega1_sq, Complex.I_sq]

private theorem omega1_aeval : aeval omega1 (minpoly ℚ cyclotomicEightZeta) = 0 := by
  rw [minpoly_cyclotomicEightZeta, map_add, map_one, map_pow, aeval_X, omega1_pow_four]; ring

private theorem neg_omega1_aeval : aeval (-omega1) (minpoly ℚ cyclotomicEightZeta) = 0 := by
  rw [minpoly_cyclotomicEightZeta, map_add, map_one, map_pow, aeval_X,
    show (-omega1) ^ 4 = omega1 ^ 4 by ring, omega1_pow_four]; ring

private noncomputable def cyclotomicEightPowerBasis : PowerBasis ℚ (CyclotomicField 8 ℚ) :=
  (IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ)).powerBasis ℚ

private theorem cyclotomicEightPowerBasis_gen :
    cyclotomicEightPowerBasis.gen = cyclotomicEightZeta :=
  (IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ)).powerBasis_gen ℚ

/-- First CM embedding `τ₁ : CyclotomicField 8 ℚ →+* ℂ` sending `ζ₈ ↦ (√2 / 2)(1 + i)`. -/
noncomputable def cyclotomicEightEmb₁ : CyclotomicField 8 ℚ →+* ℂ :=
  (cyclotomicEightPowerBasis.lift omega1
    (by rw [cyclotomicEightPowerBasis_gen]; exact omega1_aeval)).toRingHom

/-- Second CM embedding `τ₂ : CyclotomicField 8 ℚ →+* ℂ` sending `ζ₈ ↦ -(√2 / 2)(1 + i)`. -/
noncomputable def cyclotomicEightEmb₂ : CyclotomicField 8 ℚ →+* ℂ :=
  (cyclotomicEightPowerBasis.lift (-omega1)
    (by rw [cyclotomicEightPowerBasis_gen]; exact neg_omega1_aeval)).toRingHom

/-- Value of `cyclotomicEightEmb₁` on `ζ₈`. -/
theorem cyclotomicEightEmb₁_zeta :
    cyclotomicEightEmb₁ cyclotomicEightZeta = ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I) := by
  rw [cyclotomicEightEmb₁,
    ← cyclotomicEightPowerBasis_gen]; exact cyclotomicEightPowerBasis.lift_gen _ _

/-- Value of `cyclotomicEightEmb₂` on `ζ₈`. -/
theorem cyclotomicEightEmb₂_zeta :
    cyclotomicEightEmb₂ cyclotomicEightZeta = -(((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I)) := by
  rw [cyclotomicEightEmb₂,
    ← cyclotomicEightPowerBasis_gen]; exact cyclotomicEightPowerBasis.lift_gen _ _

/-- Value of `cyclotomicEightEmb₁` on `i`. -/
theorem cyclotomicEightEmb₁_i : cyclotomicEightEmb₁ cyclotomicEightI = Complex.I := by
  rw [cyclotomicEightI, map_pow, cyclotomicEightEmb₁_zeta]; exact omega1_sq

/-- Value of `cyclotomicEightEmb₂` on `i`. -/
theorem cyclotomicEightEmb₂_i : cyclotomicEightEmb₂ cyclotomicEightI = Complex.I := by
  rw [cyclotomicEightI, map_pow, cyclotomicEightEmb₂_zeta, neg_sq]; exact omega1_sq

/-- Value of `cyclotomicEightEmb₁` on `√2`. -/
theorem cyclotomicEightEmb₁_sqrt2 : cyclotomicEightEmb₁ cyclotomicEightSqrt2 =
    (Real.sqrt 2 : ℂ) := by
  rw [cyclotomicEightSqrt2, map_sub, map_pow, cyclotomicEightEmb₁_zeta]
  change omega1 - omega1 ^ 3 = (Real.sqrt 2 : ℂ)
  rw [show omega1 ^ 3 = omega1 * Complex.I by rw [pow_succ', omega1_sq]]
  simp only [omega1]; linear_combination -(Real.sqrt 2 : ℂ) / 2 * Complex.I_sq

/-- Value of `cyclotomicEightEmb₂` on `√2`. -/
theorem cyclotomicEightEmb₂_sqrt2 :
    cyclotomicEightEmb₂ cyclotomicEightSqrt2 = -(Real.sqrt 2 : ℂ) := by
  rw [cyclotomicEightSqrt2, map_sub, map_pow, cyclotomicEightEmb₂_zeta]
  change -omega1 - (-omega1) ^ 3 = -(Real.sqrt 2 : ℂ)
  rw [show (-omega1) ^ 3 =
    -(omega1 * Complex.I) by rw [neg_pow]; norm_num; rw [pow_succ', omega1_sq]]
  simp only [omega1]; linear_combination (Real.sqrt 2 : ℂ) / 2 * Complex.I_sq

/-- CM complex conjugation sends `i ↦ -i` in `CyclotomicField 8 ℚ`. -/
theorem complexConj_cyclotomicEightI :
    complexConj (CyclotomicField 8 ℚ) cyclotomicEightI = -cyclotomicEightI :=
  cyclotomicEightEmb₁.injective <| by
    rw [complexEmbedding_complexConj, map_neg, cyclotomicEightEmb₁_i, Complex.conj_I]

/-- CM complex conjugation fixes `√2` in `CyclotomicField 8 ℚ`. -/
theorem complexConj_cyclotomicEightSqrt2 :
    complexConj (CyclotomicField 8 ℚ) cyclotomicEightSqrt2 = cyclotomicEightSqrt2 :=
  cyclotomicEightEmb₁.injective <| by
    rw [complexEmbedding_complexConj, cyclotomicEightEmb₁_sqrt2, Complex.conj_ofReal]

/-- Canonical lifted CM type `Φ = {τ₁, τ₂}` on `CyclotomicField 8 ℚ`. -/
noncomputable def cyclotomicEightCMType : Finset (CyclotomicField 8 ℚ →+* ℂ) := by
  classical
  exact {cyclotomicEightEmb₁, cyclotomicEightEmb₂}

/-- Definitional unfolding of `cyclotomicEightCMType`. -/
theorem cyclotomicEightCMType_def :
    let _ : DecidableEq (CyclotomicField 8 ℚ →+* ℂ) := Classical.decEq _
    cyclotomicEightCMType = {cyclotomicEightEmb₁, cyclotomicEightEmb₂} := by
  rw [cyclotomicEightCMType]

/-- Membership characterization for `cyclotomicEightCMType`. -/
@[simp, grind =]
theorem mem_cyclotomicEightCMType_iff {τ : CyclotomicField 8 ℚ →+* ℂ} :
    τ ∈ cyclotomicEightCMType ↔ τ = cyclotomicEightEmb₁ ∨ τ = cyclotomicEightEmb₂ := by
  classical
  rw [cyclotomicEightCMType_def, Finset.mem_insert, Finset.mem_singleton]

/-- Distinctness of `cyclotomicEightEmb₁` and `cyclotomicEightEmb₂`. -/
theorem cyclotomicEightEmb₁_ne_emb₂ : cyclotomicEightEmb₁ ≠ cyclotomicEightEmb₂ := fun h ↦ by
  have hre := congrArg (fun φ : CyclotomicField 8 ℚ →+* ℂ ↦ (φ cyclotomicEightZeta).re) h
  rw [cyclotomicEightEmb₁_zeta, cyclotomicEightEmb₂_zeta] at hre
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  simp at hre; linarith

/-- Cardinality `cyclotomicEightCMType.card = 2`. -/
theorem card_cyclotomicEightCMType : cyclotomicEightCMType.card = 2 := by
  classical
  rw [cyclotomicEightCMType_def]
  exact Finset.card_pair cyclotomicEightEmb₁_ne_emb₂

/-- `cyclotomicEightCMType` is a valid CM type on `CyclotomicField 8 ℚ`. -/
theorem isCMType_cyclotomicEightCMType : IsCMType (CyclotomicField 8 ℚ) cyclotomicEightCMType := by
  classical
  have hω₁_conj : starRingEnd ℂ omega1 = ((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I) := by
    simp only [omega1, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, map_add, map_one,
      Complex.conj_I]; ring
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hne_re : ∀ {φ ψ : CyclotomicField 8 ℚ →+* ℂ},
      (φ cyclotomicEightZeta).re ≠ (ψ cyclotomicEightZeta).re → φ ≠ ψ :=
    fun h1 h2 ↦ h1 (congrArg (fun f ↦ (f cyclotomicEightZeta).re) h2)
  have hc12 : conjEmbedding (CyclotomicField 8 ℚ) cyclotomicEightEmb₁ ≠ cyclotomicEightEmb₂ :=
    hne_re <| by
      rw [conjEmbedding_apply, cyclotomicEightEmb₁_zeta, cyclotomicEightEmb₂_zeta]
      change (starRingEnd ℂ omega1).re ≠ (-omega1).re; rw [hω₁_conj]; simp [omega1]; linarith
  have hc21 : conjEmbedding (CyclotomicField 8 ℚ) cyclotomicEightEmb₂ ≠ cyclotomicEightEmb₁ :=
    hne_re <| by
      rw [conjEmbedding_apply, cyclotomicEightEmb₁_zeta, cyclotomicEightEmb₂_zeta]
      change (starRingEnd ℂ (-omega1)).re ≠ omega1.re
      rw [map_neg, hω₁_conj]; simp [omega1]; linarith
  have hdisj : Disjoint cyclotomicEightCMType
      (cyclotomicEightCMType.image (conjEmbedding (CyclotomicField 8 ℚ))) := by
    rw [Finset.disjoint_left]; intro φ hφ him; rcases Finset.mem_image.mp him with ⟨ψ, hψ, rfl⟩
    rw [mem_cyclotomicEightCMType_iff] at hψ hφ
    rcases hψ with rfl | rfl <;> rcases hφ with h1 | h2
    · exact conjEmbedding_ne_self _ cyclotomicEightEmb₁ h1
    · exact hc12 h2
    · exact hc21 h1
    · exact conjEmbedding_ne_self _ cyclotomicEightEmb₂ h2
  refine (isCMType_iff).mpr ⟨hdisj, Finset.eq_univ_of_card _ ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
    (conjEmbedding_injective _), card_cyclotomicEightCMType, NumberField.Embeddings.card,
    finrank_cyclotomicEight]

/-- Canonical imaginary quadratic subfield `ℚ(i) ⊆ CyclotomicField 8 ℚ`. -/
noncomputable def cyclotomicEightImagQuad : IntermediateField ℚ (CyclotomicField 8 ℚ) :=
  IntermediateField.adjoin ℚ {cyclotomicEightI}

/-- Definitional unfolding of `cyclotomicEightImagQuad`. -/
theorem cyclotomicEightImagQuad_def :
    cyclotomicEightImagQuad = IntermediateField.adjoin ℚ {cyclotomicEightI} := by
  rw [cyclotomicEightImagQuad]

/-- Generator `cyclotomicEightI` lies in `cyclotomicEightImagQuad`. -/
theorem cyclotomicEightI_mem_imagQuad : cyclotomicEightI ∈ cyclotomicEightImagQuad :=
  IntermediateField.subset_adjoin ℚ _ rfl

/-- Membership characterization for `cyclotomicEightImagQuad`: `x ∈ ℚ(i) ↔ x = a + b i`. -/
@[simp, grind =]
theorem mem_cyclotomicEightImagQuad_iff {x : CyclotomicField 8 ℚ} :
    x ∈ cyclotomicEightImagQuad ↔
      ∃ a b : ℚ, x = (a : CyclotomicField 8 ℚ) + (b : CyclotomicField 8 ℚ) * cyclotomicEightI := by
  constructor
  · intro hx
    rw [cyclotomicEightImagQuad_def] at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact ⟨0, 1, by simp⟩
    | algebraMap q => exact ⟨q, 0, by simp [eq_ratCast]⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a₁, b₁, rfl⟩ := ha; obtain ⟨a₂, b₂, rfl⟩ := hb
      exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨a₁, b₁, rfl⟩ := ha; obtain ⟨a₂, b₂, rfl⟩ := hb
      exact ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, by
        push_cast; linear_combination (b₁ : CyclotomicField 8 ℚ) * b₂ * cyclotomicEightI_sq⟩
    | inv y _ ha =>
      obtain ⟨a, b, rfl⟩ := ha
      by_cases h0 : a ^ 2 + b ^ 2 = 0
      · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        exact ⟨0, 0, by simp [ha0, hb0]⟩
      · refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), inv_eq_of_mul_eq_one_right ?_⟩
        have hd : (a : CyclotomicField 8 ℚ) ^ 2 + (b : CyclotomicField 8 ℚ) ^ 2 ≠ 0 := by
          exact_mod_cast h0
        push_cast
        have hmul : ((a : CyclotomicField 8 ℚ) + (b : CyclotomicField 8 ℚ) * cyclotomicEightI) *
            ((a : CyclotomicField 8 ℚ) - (b : CyclotomicField 8 ℚ) * cyclotomicEightI) =
            (a : CyclotomicField 8 ℚ) ^ 2 + (b : CyclotomicField 8 ℚ) ^ 2 := by
          linear_combination -(b : CyclotomicField 8 ℚ) ^ 2 * cyclotomicEightI_sq
        calc ((a : CyclotomicField 8 ℚ) + (b : CyclotomicField 8 ℚ) * cyclotomicEightI) *
              ((a : CyclotomicField 8 ℚ) / (a ^ 2 + b ^ 2) +
                -(b : CyclotomicField 8 ℚ) / (a ^ 2 + b ^ 2) * cyclotomicEightI)
            = (((a : CyclotomicField 8 ℚ) + (b : CyclotomicField 8 ℚ) * cyclotomicEightI) *
                ((a : CyclotomicField 8 ℚ) - (b : CyclotomicField 8 ℚ) * cyclotomicEightI)) /
                (a ^ 2 + b ^ 2) := by ring
          _ = 1 := by rw [hmul, div_self hd]
  · rintro ⟨a, b, rfl⟩
    exact cyclotomicEightImagQuad.add_mem
      (by simp)
      (cyclotomicEightImagQuad.mul_mem
        (by simp)
        cyclotomicEightI_mem_imagQuad)

private theorem irreducible_X_sq_add_one_rat : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  have hmon : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr; rw [mem_roots hmon.ne_zero, IsRoot, eval_add, eval_X_pow, eval_one] at hr
  nlinarith [sq_nonneg r]

/-- Degree `[ℚ(i) : ℚ] = 2`. -/
theorem finrank_cyclotomicEightImagQuad : Module.finrank ℚ cyclotomicEightImagQuad = 2 := by
  have hmin : minpoly ℚ cyclotomicEightI = X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_one_rat (by
      simp only [map_add, aeval_X_pow, map_one, cyclotomicEightI_sq, neg_add_cancel])
      (by monicity!)).symm
  rw [cyclotomicEightImagQuad,
    IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral cyclotomicEightI), hmin]
  compute_degree!

private theorem cyclotomicEightQuadDecomp_sup :
    cyclotomicEightImagQuad ⊔
      ((maximalRealSubfield (CyclotomicField 8 ℚ)).toIntermediateField fun q ↦ by
        rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q) = ⊤ := by
  have hadj : Algebra.adjoin ℚ {cyclotomicEightZeta} = (⊤ : Subalgebra ℚ (CyclotomicField 8 ℚ)) :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ)
      (IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ))
  rw [eq_top_iff]; intro x _
  have hs_mem : cyclotomicEightSqrt2 ∈
      ((maximalRealSubfield (CyclotomicField 8 ℚ)).toIntermediateField fun q ↦ by
        rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q) :=
    (mem_maximalRealSubfield_iff _).mpr fun φ ↦ by
      change starRingEnd ℂ (φ cyclotomicEightSqrt2) = φ cyclotomicEightSqrt2
      rw [← complexEmbedding_complexConj, complexConj_cyclotomicEightSqrt2]
  have h1i_mem : (1 + cyclotomicEightI : CyclotomicField 8 ℚ) ∈ cyclotomicEightImagQuad :=
    cyclotomicEightImagQuad.add_mem cyclotomicEightImagQuad.one_mem
      (IntermediateField.subset_adjoin ℚ _ rfl)
  have hzeta_mem : cyclotomicEightZeta ∈ cyclotomicEightImagQuad ⊔
      ((maximalRealSubfield (CyclotomicField 8 ℚ)).toIntermediateField fun q ↦ by
        rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q) := by
    rw [show cyclotomicEightZeta = (cyclotomicEightSqrt2 * (1 + cyclotomicEightI)) / 2 by
      rw [cyclotomicEight_two_mul_zeta]; ring]
    exact div_mem (IntermediateField.mul_mem _ (IsConcreteLE.le_iff.mp le_sup_right hs_mem)
      (IsConcreteLE.le_iff.mp le_sup_left h1i_mem)) (natCast_mem _ 2)
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hzeta_mem) (hadj ▸ Algebra.mem_top)

private theorem isCMField_cyclotomicEightImagQuad : IsCMField cyclotomicEightImagQuad := by
  let iE : cyclotomicEightImagQuad := ⟨cyclotomicEightI, IntermediateField.subset_adjoin ℚ _ rfl⟩
  have hiE4 : IsPrimitiveRoot iE 4 := by
    refine ⟨Subtype.ext (by change cyclotomicEightI ^ 4 = 1; rw [show (4 : ℕ) = 2 * 2 by decide,
      pow_mul, cyclotomicEightI_sq]; ring), fun l hl ↦ ?_⟩
    have hl' : cyclotomicEightI ^ l = 1 := congrArg Subtype.val hl
    have hE1 : cyclotomicEightEmb₁ cyclotomicEightI ^ l = 1 := by
      rw [← map_pow, hl', map_one]
    rw [cyclotomicEightEmb₁_i] at hE1
    exact (Complex.isPrimitiveRoot_I.pow_eq_one_iff_dvd l).mp hE1
  have hmin_iE : minpoly ℚ iE = X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_add_one_rat
      (Subtype.ext (by simp [iE, cyclotomicEightI_sq])) (by monicity!)).symm
  have htop_E : IntermediateField.adjoin ℚ ({iE} : Set cyclotomicEightImagQuad) = ⊤ := by
    have hsub : (IntermediateField.adjoin ℚ ({iE} : Set cyclotomicEightImagQuad)).toSubmodule =
        ⊤ := Submodule.eq_top_of_finrank_eq (by
      change Module.finrank ℚ (IntermediateField.adjoin ℚ ({iE} : Set cyclotomicEightImagQuad)) =
        Module.finrank ℚ cyclotomicEightImagQuad
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral iE), hmin_iE,
        finrank_cyclotomicEightImagQuad]; compute_degree!)
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ (SetLike.ext_iff.mp hsub x).mpr trivial⟩
  have := IsPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension hiE4 (K := ℚ)
  have := IsCyclotomicExtension.equiv {4} ℚ
    (IntermediateField.adjoin ℚ ({iE} : Set cyclotomicEightImagQuad))
    ((IntermediateField.equivOfEq htop_E).trans IntermediateField.topEquiv)
  exact IsCyclotomicExtension.Rat.isCMField cyclotomicEightImagQuad (S :=
    ({4} : Set ℕ)) ⟨4, rfl, by decide⟩

/-- Canonical imaginary quadratic decomposition `ℚ(ζ₈) = ℚ(i) · ℚ(√2)`. -/
noncomputable def cyclotomicEightQuadDecomp : CMFieldQuadDecomposition (CyclotomicField 8 ℚ) where
  imagQuad := cyclotomicEightImagQuad
  isQuadratic := ⟨finrank_cyclotomicEightImagQuad⟩
  isCM := isCMField_cyclotomicEightImagQuad
  sup_eq_top := cyclotomicEightQuadDecomp_sup
  conj_imagQuad := fun x ↦ cyclotomicEightEmb₁.injective <| by
    have _ : IsCMField cyclotomicEightImagQuad := isCMField_cyclotomicEightImagQuad
    rw [complexEmbedding_complexConj]
    exact (complexEmbedding_complexConj (↥cyclotomicEightImagQuad)
      (cyclotomicEightEmb₁.comp cyclotomicEightImagQuad.val.toRingHom) x).symm

/-- Identification of the imaginary quadratic subfield of `cyclotomicEightQuadDecomp`. -/
@[simp] theorem cyclotomicEightQuadDecomp_imagQuad :
    cyclotomicEightQuadDecomp.imagQuad = cyclotomicEightImagQuad := by
  rw [cyclotomicEightQuadDecomp]

/-- The CM type `cyclotomicEightCMType` is lifted from `cyclotomicEightEmb₁` along `ℚ(i)`. -/
theorem cyclotomicEightCMType_lifted :
    ∀ φ ∈ cyclotomicEightCMType, ∀ z ∈ cyclotomicEightQuadDecomp.imagQuad,
      φ z = cyclotomicEightEmb₁ z := by
  intro φ hφ z hz
  rw [cyclotomicEightQuadDecomp_imagQuad, mem_cyclotomicEightImagQuad_iff] at hz
  obtain ⟨a, b, rfl⟩ := hz
  rcases mem_cyclotomicEightCMType_iff.mp hφ with rfl | rfl <;>
    simp [cyclotomicEightEmb₁_i, cyclotomicEightEmb₂_i]

end CyclotomicEightCM

/-! ### 2. Cyclic Cubic CM Extension `L = F[X] / (X^3 + X^2 - 4X + 1)` -/

section CubicExtension

local instance instIsCMFieldCyclotomicEight' : IsCMField (CyclotomicField 8 ℚ) :=
  isCMField_cyclotomicEight

/-- Defining integer polynomial `X^3 + X^2 - 4X + 1 ∈ ℤ[X]`. -/
@[expose] noncomputable def cubicPolyInt : ℤ[X] := X ^ 3 + X ^ 2 - 4 * X + 1

/-- Defining rational polynomial `X^3 + X^2 - 4X + 1 ∈ ℚ[X]`. -/
@[expose] noncomputable def cubicPolyRat : ℚ[X] := X ^ 3 + X ^ 2 - 4 * X + 1

/-- `X^3 + X^2 - 4X + 1` is irreducible over `ℚ`. -/
theorem irreducible_cubicPolyRat : Irreducible cubicPolyRat := by
  have hmon : cubicPolyInt.Monic := by rw [cubicPolyInt]; monicity!
  have hdeg : cubicPolyInt.natDegree = 3 := by rw [cubicPolyInt]; compute_degree!
  have hmon2 : (cubicPolyInt.map (Int.castRingHom (ZMod 2))).Monic := hmon.map _
  have hdeg2 : (cubicPolyInt.map (Int.castRingHom (ZMod 2))).natDegree = 3 := by
    rw [hmon.natDegree_map, hdeg]
  have hirr2 : Irreducible (cubicPolyInt.map (Int.castRingHom (ZMod 2))) := by
    rw [hmon2.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro x hx; rw [mem_roots hmon2.ne_zero, IsRoot] at hx
    simp only [cubicPolyInt, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at hx
    fin_cases x <;> revert hx <;> decide
  have hirrZ := hmon.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) cubicPolyInt hirr2
  rw [show cubicPolyRat = cubicPolyInt.map (Int.castRingHom ℚ) by simp [cubicPolyRat, cubicPolyInt]]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hirrZ

/-- Defining polynomial `X^3 + X^2 - 4X + 1` over `CyclotomicField 8 ℚ`. -/
@[expose] noncomputable def cubicPolyF8 : (CyclotomicField 8 ℚ)[X] :=
  cubicPolyRat.map (algebraMap ℚ (CyclotomicField 8 ℚ))

private theorem cubicPolyRat_monic : cubicPolyRat.Monic := by rw [cubicPolyRat]; monicity!

private theorem cubicPolyRat_natDegree : cubicPolyRat.natDegree = 3 := by
  rw [cubicPolyRat]; compute_degree!

/-- `X^3 + X^2 - 4X + 1` remains irreducible over `CyclotomicField 8 ℚ`. -/
theorem irreducible_cubicPolyF8 : Irreducible cubicPolyF8 := by
  have hmonF : cubicPolyF8.Monic := cubicPolyRat_monic.map _
  have hdegF : cubicPolyF8.natDegree = 3 := by
    rw [cubicPolyF8, cubicPolyRat_monic.natDegree_map, cubicPolyRat_natDegree]
  by_contra hnot
  rw [hmonF.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem] at hnot
  push Not at hnot; obtain ⟨r, hr⟩ := hnot
  rw [mem_roots hmonF.ne_zero, IsRoot, cubicPolyF8, eval_map_algebraMap] at hr
  have hmin := (minpoly.eq_of_irreducible_of_monic irreducible_cubicPolyRat hr
    cubicPolyRat_monic).symm
  have hfin_r : Module.finrank ℚ (IntermediateField.adjoin ℚ {r}) = 3 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral r), hmin,
      cubicPolyRat_natDegree]
  have hdvd : Module.finrank ℚ (IntermediateField.adjoin ℚ {r}) ∣
      Module.finrank ℚ (CyclotomicField 8 ℚ) :=
    ⟨Module.finrank (IntermediateField.adjoin ℚ {r}) (CyclotomicField 8 ℚ),
      (Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {r}) (CyclotomicField 8 ℚ)).symm⟩
  rw [hfin_r, finrank_cyclotomicEight] at hdvd; omega

local instance instFactIrreducibleCubicPolyF8 : Fact (Irreducible cubicPolyF8) :=
  ⟨irreducible_cubicPolyF8⟩

private noncomputable abbrev CubicAdjoin : Type := AdjoinRoot cubicPolyF8

private noncomputable def cubicGen0 : CubicAdjoin := AdjoinRoot.root cubicPolyF8

private theorem cubicGen0_poly : cubicGen0 ^ 3 + cubicGen0 ^ 2 - 4 * cubicGen0 + 1 = 0 := by
  have h : eval₂ (AdjoinRoot.of cubicPolyF8) cubicGen0
      (cubicPolyRat.map (algebraMap ℚ (CyclotomicField 8 ℚ))) = 0 :=
    AdjoinRoot.eval₂_root cubicPolyF8
  rw [eval₂_map, show (AdjoinRoot.of cubicPolyF8).comp (algebraMap ℚ (CyclotomicField 8 ℚ)) =
    algebraMap ℚ CubicAdjoin by ext q; simp [eq_ratCast]] at h
  simpa only [cubicPolyRat, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one,
    eval₂_ofNat] using h

private theorem cubicSigma0_eval₂ :
    eval₂ (Algebra.ofId (CyclotomicField 8 ℚ) CubicAdjoin).toRingHom
      (2 - 2 * cubicGen0 - cubicGen0 ^ 2) cubicPolyF8 = 0 := by
  change eval₂ (Algebra.ofId (CyclotomicField 8 ℚ) CubicAdjoin).toRingHom
    (2 - 2 * cubicGen0 - cubicGen0 ^ 2) (cubicPolyRat.map (algebraMap ℚ _)) = 0
  rw [eval₂_map, show (Algebra.ofId (CyclotomicField 8 ℚ) CubicAdjoin).toRingHom.comp
    (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ CubicAdjoin by ext q; simp [eq_ratCast]]
  have hsq : (2 - 2 * cubicGen0 - cubicGen0 ^ 2) ^ 2 = 1 + 3 * cubicGen0 + cubicGen0 ^ 2 := by
    linear_combination (cubicGen0 + 3) * cubicGen0_poly
  have hpoly : (2 - 2 * cubicGen0 - cubicGen0 ^ 2) ^ 3 + (2 - 2 * cubicGen0 - cubicGen0 ^ 2) ^ 2 -
      4 * (2 - 2 * cubicGen0 - cubicGen0 ^ 2) + 1 = 0 := by
    rw [pow_succ', hsq]; linear_combination -(cubicGen0 + 4) * cubicGen0_poly
  simpa only [cubicPolyRat, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one,
    eval₂_ofNat] using hpoly

private noncomputable def cubicSigmaHom0 : CubicAdjoin →ₐ[CyclotomicField 8 ℚ] CubicAdjoin :=
  AdjoinRoot.liftAlgHom cubicPolyF8 (Algebra.ofId _ CubicAdjoin) _ cubicSigma0_eval₂

private theorem cubicSigmaHom0_gen :
    cubicSigmaHom0 cubicGen0 = 2 - 2 * cubicGen0 - cubicGen0 ^ 2 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem cubicSigmaHom0_sq_gen :
    cubicSigmaHom0 (cubicSigmaHom0 cubicGen0) = -3 + cubicGen0 + cubicGen0 ^ 2 := by
  have hsq : (2 - 2 * cubicGen0 - cubicGen0 ^ 2) ^ 2 = 1 + 3 * cubicGen0 + cubicGen0 ^ 2 := by
    linear_combination (cubicGen0 + 3) * cubicGen0_poly
  rw [cubicSigmaHom0_gen, map_sub, map_sub, map_ofNat, map_mul, map_ofNat, map_pow,
    cubicSigmaHom0_gen, hsq]; ring

private theorem cubicSigmaHom0_cubed :
    cubicSigmaHom0.comp (cubicSigmaHom0.comp cubicSigmaHom0) =
      AlgHom.id (CyclotomicField 8 ℚ) CubicAdjoin := by
  refine AdjoinRoot.algHom_ext ?_
  have hsq : (2 - 2 * cubicGen0 - cubicGen0 ^ 2) ^ 2 = 1 + 3 * cubicGen0 + cubicGen0 ^ 2 := by
    linear_combination (cubicGen0 + 3) * cubicGen0_poly
  change cubicSigmaHom0 (cubicSigmaHom0 (cubicSigmaHom0 cubicGen0)) = cubicGen0
  rw [cubicSigmaHom0_sq_gen, map_add, map_add, map_neg, map_ofNat, map_pow,
    cubicSigmaHom0_gen, hsq]; ring

private noncomputable def cubicSigma0 : CubicAdjoin ≃ₐ[CyclotomicField 8 ℚ] CubicAdjoin :=
  AlgEquiv.ofAlgHom cubicSigmaHom0 (cubicSigmaHom0.comp cubicSigmaHom0)
    (by rw [← AlgHom.comp_assoc, AlgHom.comp_assoc cubicSigmaHom0, cubicSigmaHom0_cubed])
    cubicSigmaHom0_cubed

private theorem cubicPolyF8_ne_zero : cubicPolyF8 ≠ 0 := (cubicPolyRat_monic.map _).ne_zero

private noncomputable def cubicPowerBasis0 : PowerBasis (CyclotomicField 8 ℚ) CubicAdjoin :=
  AdjoinRoot.powerBasis cubicPolyF8_ne_zero

private theorem cubicPowerBasis0_dim : cubicPowerBasis0.dim = 3 := by
  rw [cubicPowerBasis0, AdjoinRoot.powerBasis_dim, cubicPolyF8,
    cubicPolyRat_monic.natDegree_map, cubicPolyRat_natDegree]

private theorem cubicPowerBasis0_gen : cubicPowerBasis0.gen = cubicGen0 :=
  AdjoinRoot.powerBasis_gen cubicPolyF8_ne_zero

/-- The cyclic cubic CM extension `L = ℚ(ζ₈)[X] / (X^3 + X^2 - 4X + 1)`. -/
@[ext] structure CyclotomicEightCubicExt where
  /-- Underlying element of `AdjoinRoot cubicPolyF8`. -/
  val : AdjoinRoot cubicPolyF8

/-- Underlying equivalence between `CyclotomicEightCubicExt` and `AdjoinRoot cubicPolyF8`. -/
@[expose] noncomputable def cubicExtValEquiv :
    CyclotomicEightCubicExt ≃ AdjoinRoot cubicPolyF8 where
  toFun := CyclotomicEightCubicExt.val; invFun := CyclotomicEightCubicExt.mk
  left_inv _ := rfl; right_inv _ := rfl

/-- Forward evaluation of `cubicExtValEquiv`. -/
@[simp] theorem cubicExtValEquiv_apply (x : CyclotomicEightCubicExt) :
    cubicExtValEquiv x = x.val := rfl

/-- Inverse evaluation of `cubicExtValEquiv`. -/
@[simp] theorem cubicExtValEquiv_symm_apply (y : AdjoinRoot cubicPolyF8) :
    cubicExtValEquiv.symm y = ⟨y⟩ := rfl

/-- Field instance on `CyclotomicEightCubicExt`. -/
noncomputable instance instFieldCyclotomicEightCubicExt : Field CyclotomicEightCubicExt :=
  Equiv.field cubicExtValEquiv

/-- `CyclotomicField 8 ℚ`-algebra instance on `CyclotomicEightCubicExt`. -/
noncomputable instance instAlgebraF8CyclotomicEightCubicExt : Algebra (CyclotomicField 8 ℚ)
    CyclotomicEightCubicExt := Equiv.algebra (CyclotomicField 8 ℚ) cubicExtValEquiv

/-- Rational algebra instance on `CyclotomicEightCubicExt`. -/
noncomputable instance instAlgebraRatCyclotomicEightCubicExt :
    Algebra ℚ CyclotomicEightCubicExt := Equiv.algebra ℚ cubicExtValEquiv

/-- Scalar tower `ℚ → CyclotomicField 8 ℚ → CyclotomicEightCubicExt`. -/
instance instIsScalarTowerRatF8CubicExt :
    IsScalarTower ℚ (CyclotomicField 8 ℚ) CyclotomicEightCubicExt :=
  IsScalarTower.of_algebraMap_eq fun q ↦ by
    ext; change algebraMap ℚ CubicAdjoin q = algebraMap _ CubicAdjoin (algebraMap ℚ _ q)
    rw [← IsScalarTower.algebraMap_apply ℚ (CyclotomicField 8 ℚ) CubicAdjoin q]

/-- Canonical `F`-algebra equivalence `CyclotomicEightCubicExt ≃ₐ[F] AdjoinRoot cubicPolyF8`. -/
@[expose] noncomputable def cubicExtValAlgEquiv :
    CyclotomicEightCubicExt ≃ₐ[CyclotomicField 8 ℚ] AdjoinRoot cubicPolyF8 :=
  Equiv.algEquiv (CyclotomicField 8 ℚ) cubicExtValEquiv

/-- Forward evaluation of `cubicExtValAlgEquiv`. -/
@[simp] theorem cubicExtValAlgEquiv_apply (x : CyclotomicEightCubicExt) :
    cubicExtValAlgEquiv x = x.val := rfl

/-- Inverse evaluation of `cubicExtValAlgEquiv`. -/
@[simp] theorem cubicExtValAlgEquiv_symm_apply (y : AdjoinRoot cubicPolyF8) :
    cubicExtValAlgEquiv.symm y = ⟨y⟩ := rfl

/-- Finite-dimensional `CyclotomicField 8 ℚ`-module instance on `CyclotomicEightCubicExt`. -/
instance instFiniteDimensionalF8CubicExt :
    FiniteDimensional (CyclotomicField 8 ℚ) CyclotomicEightCubicExt := by
  have _ : FiniteDimensional (CyclotomicField 8 ℚ) CubicAdjoin := PowerBasis.finite cubicPowerBasis0
  exact Module.Finite.equiv cubicExtValAlgEquiv.symm.toLinearEquiv

/-- Finite-dimensional `ℚ`-module instance on `CyclotomicEightCubicExt`. -/
instance instFiniteDimensionalRatCubicExt : FiniteDimensional ℚ CyclotomicEightCubicExt :=
  Module.Finite.trans (CyclotomicField 8 ℚ) CyclotomicEightCubicExt

/-- Degree `[CyclotomicEightCubicExt : CyclotomicField 8 ℚ] = 3`. -/
theorem finrank_cyclotomicEightCubicExt :
    Module.finrank (CyclotomicField 8 ℚ) CyclotomicEightCubicExt = 3 := by
  rw [cubicExtValAlgEquiv.toLinearEquiv.finrank_eq, cubicPowerBasis0.finrank, cubicPowerBasis0_dim]

/-- Canonical root `η` of `X^3 + X^2 - 4X + 1` in `CyclotomicEightCubicExt`. -/
noncomputable def cubicExtGen : CyclotomicEightCubicExt := ⟨cubicGen0⟩

/-- Definitional unfolding of `cubicExtGen`. -/
theorem cubicExtGen_def : cubicExtGen = ⟨AdjoinRoot.root cubicPolyF8⟩ := by
  rw [cubicExtGen]; rfl

private theorem cubicExtGen_val : cubicExtGen.val = cubicGen0 := rfl

/-- Defining cubic relation `η^3 + η^2 - 4η + 1 = 0` for `cubicExtGen`. -/
theorem cubicExtGen_poly : cubicExtGen ^ 3 + cubicExtGen ^ 2 - 4 * cubicExtGen + 1 = 0 :=
  cubicExtValAlgEquiv.injective <| by
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero,
      cubicExtValAlgEquiv_apply, cubicExtGen_val] using cubicGen0_poly

/-- Cube reduction `η^3 = -η^2 + 4η - 1` for `cubicExtGen`. -/
theorem cubicExtGen_pow_three : cubicExtGen ^ 3 = -cubicExtGen ^ 2 + 4 * cubicExtGen - 1 := by
  linear_combination cubicExtGen_poly

/-- Basis expansion in `{1, η, η^2}` over `CyclotomicField 8 ℚ`. -/
theorem cubicExt_basis_decomp (x : CyclotomicEightCubicExt) :
    ∃ c₀ c₁ c₂ : CyclotomicField 8 ℚ,
      x = algebraMap _ _ c₀ + algebraMap _ _ c₁ * cubicExtGen +
        algebraMap _ _ c₂ * cubicExtGen ^ 2 := by
  let b := cubicPowerBasis0.basis; have hd : cubicPowerBasis0.dim = 3 := cubicPowerBasis0_dim
  let c₀ := b.equivFun x.val (Fin.cast hd.symm 0)
  let c₁ := b.equivFun x.val (Fin.cast hd.symm 1)
  let c₂ := b.equivFun x.val (Fin.cast hd.symm 2)
  refine ⟨c₀, c₁, c₂, CyclotomicEightCubicExt.ext ?_⟩
  have hx : x.val = ∑ i, b.equivFun x.val i • b i := (b.sum_equivFun x.val).symm
  rw [← Equiv.sum_comp (finCongr hd).symm, Fin.sum_univ_three] at hx
  simp only [b, PowerBasis.basis_eq_pow, cubicPowerBasis0_gen, Algebra.smul_def,
    finCongr_symm_apply, Fin.val_cast, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
    Fin.val_two] at hx
  conv_lhs => rw [hx]
  have hmap (a : CyclotomicField 8 ℚ) : algebraMap (CyclotomicField 8 ℚ) CubicAdjoin a =
      cubicExtValAlgEquiv (algebraMap _ _ a) := (cubicExtValAlgEquiv.commutes a).symm
  rw [hmap c₀, hmap c₁, hmap c₂, show cubicGen0 = cubicExtValAlgEquiv cubicExtGen from rfl]
  simp only [← cubicExtValAlgEquiv_apply, ← map_pow, ← map_mul, ← map_add]

/-- `F`-linear independence of `{1, η, η^2}` in `CyclotomicEightCubicExt`. -/
theorem linear_indep_cubic {c₀ c₁ c₂ : CyclotomicField 8 ℚ}
    (h : algebraMap _ CyclotomicEightCubicExt c₀ +
        algebraMap _ CyclotomicEightCubicExt c₁ * cubicExtGen +
        algebraMap _ CyclotomicEightCubicExt c₂ * cubicExtGen ^ 2 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  let b := cubicPowerBasis0.basis; have hd : cubicPowerBasis0.dim = 3 := cubicPowerBasis0_dim
  let f : Fin cubicPowerBasis0.dim → CyclotomicField 8 ℚ := fun i ↦
    if i.1 = 0 then c₀ else if i.1 = 1 then c₁ else c₂
  have h' := congrArg cubicExtValAlgEquiv h
  simp only [map_add, map_mul, map_pow, map_zero, cubicExtValAlgEquiv.commutes,
    cubicExtValAlgEquiv_apply, cubicExtGen_val] at h'
  have hf := Fintype.linearIndependent_iff.mp b.linearIndependent f (by
    rw [← Equiv.sum_comp (finCongr hd).symm, Fin.sum_univ_three]
    simp only [f, b, PowerBasis.basis_eq_pow, cubicPowerBasis0_gen, Algebra.smul_def,
      finCongr_symm_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte, pow_zero, mul_one,
      Fin.val_one, one_ne_zero, pow_one, Fin.val_two, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    exact h')
  exact ⟨by simpa [f] using hf ⟨0, by rw [hd]; decide⟩,
    by simpa [f] using hf ⟨1, by rw [hd]; decide⟩,
    by simpa [f] using hf ⟨2, by rw [hd]; decide⟩⟩

/-- Uniqueness of coordinates in `{1, η, η^2}` over `CyclotomicField 8 ℚ`. -/
theorem cubicExt_coords_eq {a₀ a₁ a₂ b₀ b₁ b₂ : CyclotomicField 8 ℚ}
    (h : algebraMap _ CyclotomicEightCubicExt a₀ + algebraMap _ _ a₁ * cubicExtGen +
        algebraMap _ _ a₂ * cubicExtGen ^ 2 = algebraMap _ _ b₀ + algebraMap _ _ b₁ * cubicExtGen +
        algebraMap _ _ b₂ * cubicExtGen ^ 2) : a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have h0 : algebraMap _ CyclotomicEightCubicExt (a₀ - b₀) +
      algebraMap _ _ (a₁ - b₁) * cubicExtGen +
      algebraMap _ _ (a₂ - b₂) * cubicExtGen ^ 2 = 0 := by
    simp only [map_sub]; linear_combination h
  obtain ⟨h0', h1', h2'⟩ := linear_indep_cubic h0
  exact ⟨sub_eq_zero.mp h0', sub_eq_zero.mp h1', sub_eq_zero.mp h2'⟩

/-- Order-3 Galois generator `σ : CyclotomicEightCubicExt ≃ₐ[F] CyclotomicEightCubicExt`
sending `η ↦ 2 - 2η - η^2`. -/
noncomputable def cubicSigma :
    CyclotomicEightCubicExt ≃ₐ[CyclotomicField 8 ℚ] CyclotomicEightCubicExt :=
  cubicExtValAlgEquiv.trans (cubicSigma0.trans cubicExtValAlgEquiv.symm)

/-- Action of `cubicSigma` on `cubicExtGen`. -/
theorem cubicSigma_gen : cubicSigma cubicExtGen = 2 - 2 * cubicExtGen - cubicExtGen ^ 2 :=
  cubicExtValAlgEquiv.injective <| by
    change cubicSigma0 cubicGen0 = _
    rw [show (cubicSigma0 cubicGen0 : CubicAdjoin) = cubicSigmaHom0 cubicGen0 from rfl,
      cubicSigmaHom0_gen]
    simp only [map_sub, map_ofNat, map_mul, map_pow, cubicExtValAlgEquiv_apply, cubicExtGen_val]

/-- Action of `cubicSigma^2` on `cubicExtGen`. -/
theorem cubicSigma_sq_gen :
    cubicSigma (cubicSigma cubicExtGen) = -3 + cubicExtGen + cubicExtGen ^ 2 :=
  cubicExtValAlgEquiv.injective <| by
    change cubicSigma0 (cubicSigma0 cubicGen0) = _
    rw [show (cubicSigma0 (cubicSigma0 cubicGen0) : CubicAdjoin) =
        cubicSigmaHom0 (cubicSigmaHom0 cubicGen0) from rfl, cubicSigmaHom0_sq_gen]
    simp only [map_add, map_neg, map_ofNat, map_pow, cubicExtValAlgEquiv_apply, cubicExtGen_val]

/-- Order-3 relation `σ^3 = id` for `cubicSigma`. -/
theorem cubicSigma_cubed (x : CyclotomicEightCubicExt) :
    cubicSigma (cubicSigma (cubicSigma x)) = x :=
  CyclotomicEightCubicExt.ext <| AlgHom.congr_fun cubicSigmaHom0_cubed x.val

/-- Non-triviality `cubicSigma ≠ 1`. -/
theorem cubicSigma_ne_one : cubicSigma ≠ 1 := fun h ↦ by
  have hgen := congrArg (fun f : CyclotomicEightCubicExt ≃ₐ[_] _ ↦ f cubicExtGen) h
  rw [AlgEquiv.one_apply, cubicSigma_gen] at hgen
  have h0 : algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt 2 +
      algebraMap _ _ (-3 : CyclotomicField 8 ℚ) * cubicExtGen +
      algebraMap _ _ (-1 : CyclotomicField 8 ℚ) * cubicExtGen ^ 2 = 0 := by
    simp only [map_ofNat, map_neg, map_one, neg_mul, one_mul]; linear_combination hgen
  have h2 := (linear_indep_cubic h0).2.2; norm_num at h2

/-- Fixed-field characterization `σ(x) = x ↔ x ∈ range(F → L)`. -/
theorem cubicSigma_eq_self_iff (x : CyclotomicEightCubicExt) :
    cubicSigma x = x ↔
      x ∈ Set.range (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt) := by
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ cubicSigma.commutes a⟩
  obtain ⟨c₀, c₁, c₂, rfl⟩ := cubicExt_basis_decomp x
  have hsq : (2 - 2 * cubicExtGen - cubicExtGen ^ 2) ^ 2 =
      1 + 3 * cubicExtGen + cubicExtGen ^ 2 := by
    linear_combination (cubicExtGen + 3) * cubicExtGen_poly
  have hdiff : cubicSigma (algebraMap _ CyclotomicEightCubicExt c₀ +
        algebraMap _ _ c₁ * cubicExtGen + algebraMap _ _ c₂ * cubicExtGen ^ 2) -
      (algebraMap _ _ c₀ + algebraMap _ _ c₁ * cubicExtGen +
        algebraMap _ _ c₂ * cubicExtGen ^ 2) =
      algebraMap _ _ (2 * c₁ + c₂) + algebraMap _ _ (-3 * c₁ + 3 * c₂) * cubicExtGen +
        algebraMap _ _ (-c₁) * cubicExtGen ^ 2 := by
    simp only [map_add, map_mul, map_pow, AlgEquiv.commutes, cubicSigma_gen, hsq,
      map_neg, map_ofNat]; ring
  rw [hx, sub_self] at hdiff
  obtain ⟨_, hc₂, hc₁⟩ := linear_indep_cubic hdiff.symm
  have hc₁0 : c₁ = 0 := neg_eq_zero.mp hc₁
  have hc₂0 : c₂ = 0 := by
    rw [hc₁0, mul_zero, zero_add] at hc₂; exact (mul_eq_zero.mp hc₂).resolve_left (by norm_num)
  exact ⟨c₀, by rw [hc₁0, hc₂0, map_zero, zero_mul, zero_mul, add_zero, add_zero]⟩

private theorem cubicBaseLift_eval₂ (σF : CyclotomicField 8 ℚ →+* CyclotomicField 8 ℚ)
    (hQ : σF.comp (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ (CyclotomicField 8 ℚ)) :
    eval₂ ((algebraMap (CyclotomicField 8 ℚ) CubicAdjoin).comp σF) cubicGen0 cubicPolyF8 = 0 := by
  change eval₂ ((algebraMap (CyclotomicField 8 ℚ) CubicAdjoin).comp σF) cubicGen0
    (cubicPolyRat.map (algebraMap ℚ (CyclotomicField 8 ℚ))) = 0
  rw [eval₂_map, RingHom.comp_assoc, hQ, show (algebraMap (CyclotomicField 8 ℚ) CubicAdjoin).comp
    (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ CubicAdjoin by ext q; simp [eq_ratCast]]
  simpa only [cubicPolyRat, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one,
    eval₂_ofNat] using cubicGen0_poly

private noncomputable def cubicBaseLiftHom (σF : CyclotomicField 8 ℚ →+* CyclotomicField 8 ℚ)
    (hQ : σF.comp (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ (CyclotomicField 8 ℚ)) :
    CyclotomicEightCubicExt →+* CyclotomicEightCubicExt :=
  cubicExtValAlgEquiv.symm.toRingHom.comp
    ((AdjoinRoot.lift ((algebraMap (CyclotomicField 8 ℚ) CubicAdjoin).comp σF) cubicGen0
      (cubicBaseLift_eval₂ σF hQ)).comp cubicExtValAlgEquiv.toRingHom)

private theorem cubicBaseLiftHom_algebraMap (σF : CyclotomicField 8 ℚ →+* CyclotomicField 8 ℚ)
    (hQ : σF.comp (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ (CyclotomicField 8 ℚ))
    (a : CyclotomicField 8 ℚ) :
    cubicBaseLiftHom σF hQ (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt a) =
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt (σF a) :=
  CyclotomicEightCubicExt.ext <| by
    change AdjoinRoot.lift ((algebraMap (CyclotomicField 8 ℚ) CubicAdjoin).comp σF) cubicGen0
        (cubicBaseLift_eval₂ σF hQ) (cubicExtValAlgEquiv (algebraMap _ _ a)) =
      cubicExtValAlgEquiv (algebraMap _ _ (σF a))
    rw [cubicExtValAlgEquiv.commutes a, cubicExtValAlgEquiv.commutes (σF a)]
    conv_lhs => arg 2; rw [AdjoinRoot.algebraMap_eq]
    rw [AdjoinRoot.lift_of, RingHom.comp_apply, AdjoinRoot.algebraMap_eq]

private theorem cubicBaseLiftHom_gen (σF : CyclotomicField 8 ℚ →+* CyclotomicField 8 ℚ)
    (hQ : σF.comp (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ (CyclotomicField 8 ℚ)) :
    cubicBaseLiftHom σF hQ cubicExtGen = cubicExtGen :=
  CyclotomicEightCubicExt.ext <| AdjoinRoot.lift_root (cubicBaseLift_eval₂ σF hQ)

private noncomputable def cubicBaseLift (σF : CyclotomicField 8 ℚ →+* CyclotomicField 8 ℚ)
    (hQ : σF.comp (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ (CyclotomicField 8 ℚ))
    (hinv : ∀ a, σF (σF a) = a) : CyclotomicEightCubicExt ≃+* CyclotomicEightCubicExt :=
  let hcomp (x : CyclotomicEightCubicExt) :
      cubicBaseLiftHom σF hQ (cubicBaseLiftHom σF hQ x) = x := by
    obtain ⟨c₀, c₁, c₂, rfl⟩ := cubicExt_basis_decomp x
    simp only [map_add, map_mul, map_pow, cubicBaseLiftHom_algebraMap, cubicBaseLiftHom_gen, hinv]
  { toFun := cubicBaseLiftHom σF hQ, invFun := cubicBaseLiftHom σF hQ, left_inv := hcomp,
    right_inv := hcomp, map_mul' := (cubicBaseLiftHom σF hQ).map_mul',
    map_add' := (cubicBaseLiftHom σF hQ).map_add' }

private theorem cubicBaseLift_algebraMap (σF : CyclotomicField 8 ℚ →+* CyclotomicField 8 ℚ)
    (hQ : σF.comp (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ (CyclotomicField 8 ℚ))
    (hinv : ∀ a, σF (σF a) = a) (a : CyclotomicField 8 ℚ) :
    cubicBaseLift σF hQ hinv (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt a) =
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt (σF a) :=
  cubicBaseLiftHom_algebraMap σF hQ a

private theorem cubicBaseLift_gen (σF : CyclotomicField 8 ℚ →+* CyclotomicField 8 ℚ)
    (hQ : σF.comp (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ (CyclotomicField 8 ℚ))
    (hinv : ∀ a, σF (σF a) = a) : cubicBaseLift σF hQ hinv cubicExtGen = cubicExtGen :=
  cubicBaseLiftHom_gen σF hQ

private theorem cubicBaseLift_comm_cubicSigma (σF : CyclotomicField 8 ℚ →+* CyclotomicField 8 ℚ)
    (hQ : σF.comp (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ (CyclotomicField 8 ℚ))
    (hinv : ∀ a, σF (σF a) = a) (x : CyclotomicEightCubicExt) :
    cubicBaseLift σF hQ hinv (cubicSigma x) = cubicSigma (cubicBaseLift σF hQ hinv x) := by
  obtain ⟨c₀, c₁, c₂, rfl⟩ := cubicExt_basis_decomp x
  simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, AlgEquiv.commutes,
    cubicBaseLift_algebraMap, cubicBaseLift_gen, cubicSigma_gen]

/-- Complex conjugation ring involution `cubicConj : L ≃+* L`. -/
noncomputable def cubicConj : CyclotomicEightCubicExt ≃+* CyclotomicEightCubicExt :=
  cubicBaseLift (complexConj (CyclotomicField 8 ℚ)).toRingHom (by ext q; simp [eq_ratCast])
    (fun a ↦ by simp)

/-- Compatibility of `cubicConj` with `complexConj` on `CyclotomicField 8 ℚ`. -/
theorem cubicConj_algebraMap (a : CyclotomicField 8 ℚ) :
    cubicConj (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt a) =
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt
        (complexConj (CyclotomicField 8 ℚ) a) := cubicBaseLift_algebraMap _ _ _ a

/-- `cubicConj` fixes the cubic generator `cubicExtGen`. -/
theorem cubicConj_gen : cubicConj cubicExtGen = cubicExtGen := cubicBaseLift_gen _ _ _

/-- Involution property `cubicConj (cubicConj x) = x`. -/
theorem cubicConj_cubicConj (x : CyclotomicEightCubicExt) : cubicConj (cubicConj x) = x :=
  cubicConj.left_inv x

/-- Commutativity of `cubicConj` with `cubicSigma`. -/
theorem cubicConj_comm_cubicSigma (x : CyclotomicEightCubicExt) :
    cubicConj (cubicSigma x) = cubicSigma (cubicConj x) := cubicBaseLift_comm_cubicSigma _ _ _ x

private noncomputable def galSHom : CyclotomicField 8 ℚ →ₐ[ℚ] CyclotomicField 8 ℚ :=
  cyclotomicEightPowerBasis.lift (-cyclotomicEightZeta) (by
    rw [cyclotomicEightPowerBasis_gen, minpoly_cyclotomicEightZeta, map_add, map_one, map_pow,
      aeval_X, show (-cyclotomicEightZeta) ^ 4 = cyclotomicEightZeta ^ 4 by ring,
      cyclotomicEightZeta_pow_four]; ring)

private theorem galSHom_zeta : galSHom cyclotomicEightZeta = -cyclotomicEightZeta := by
  dsimp only [galSHom]; conv_lhs => arg 2; rw [← cyclotomicEightPowerBasis_gen]
  exact cyclotomicEightPowerBasis.lift_gen _ _

private theorem galSHom_comp_self : galSHom.comp galSHom = AlgHom.id ℚ (CyclotomicField 8 ℚ) :=
  cyclotomicEightPowerBasis.algHom_ext <| by
    rw [cyclotomicEightPowerBasis_gen, AlgHom.comp_apply, AlgHom.id_apply, galSHom_zeta,
      map_neg, galSHom_zeta, neg_neg]

private noncomputable def galS : CyclotomicField 8 ℚ ≃ₐ[ℚ] CyclotomicField 8 ℚ :=
  AlgEquiv.ofAlgHom galSHom galSHom galSHom_comp_self galSHom_comp_self

private theorem galS_i : galS cyclotomicEightI = cyclotomicEightI := by
  rw [cyclotomicEightI, map_pow, show galS cyclotomicEightZeta = -cyclotomicEightZeta from
    galSHom_zeta, neg_sq]

private theorem galS_fixed_rat_form {x : CyclotomicField 8 ℚ} (hx : galS x = x) :
    ∃ p q : ℚ, x = algebraMap ℚ _ p + algebraMap ℚ _ q * cyclotomicEightI := by
  let pb := cyclotomicEightPowerBasis; let b := pb.basis
  have hd : pb.dim = 4 := by rw [← pb.finrank, finrank_cyclotomicEight]
  let c : Fin 4 → ℚ := fun k ↦ b.equivFun x (Fin.cast hd.symm k)
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hx_eq : x = algebraMap ℚ _ (c 0) + algebraMap ℚ _ (c 1) * cyclotomicEightZeta +
      algebraMap ℚ _ (c 2) * cyclotomicEightI +
      algebraMap ℚ _ (c 3) * cyclotomicEightZeta ^ 3 := by
    conv_lhs => rw [← b.sum_equivFun x]
    rw [← Equiv.sum_comp (finCongr hd).symm, Fin.sum_univ_four]
    simp only [c, b, pb, PowerBasis.basis_eq_pow, cyclotomicEightPowerBasis_gen, Algebra.smul_def,
      finCongr_symm_apply, Fin.val_cast, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      pow_zero, mul_one, pow_one, cyclotomicEightI, add_assoc]
  let g : Fin pb.dim → ℚ := fun k ↦ if k.1 = 1 then -2 * c 1 else if k.1 = 3 then -2 * c 3 else 0
  have hg := Fintype.linearIndependent_iff.mp b.linearIndependent g (by
    rw [← Equiv.sum_comp (finCongr hd).symm, Fin.sum_univ_four]
    simp only [b, pb, PowerBasis.basis_eq_pow, cyclotomicEightPowerBasis_gen, Algebra.smul_def,
      finCongr_symm_apply, g, Fin.val_cast, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      OfNat.zero_ne_ofNat, ↓reduceIte, pow_zero, pow_one, Nat.reduceEqDiff,
      map_zero, zero_mul, zero_add, add_zero]
    rw [← sub_eq_zero.mpr hx]; conv_rhs => rw [hx_eq]
    simp only [map_add, map_mul, map_pow, galS.commutes,
      show galS cyclotomicEightZeta = -cyclotomicEightZeta from galSHom_zeta,
      galS_i, map_neg, map_ofNat]; ring)
  have hc1 : c 1 = 0 := by
    have h1 := hg ⟨1, by rw [hd]; decide⟩; simp only [g, ↓reduceIte] at h1; linarith
  have hc3 : c 3 = 0 := by
    have h3' := hg ⟨3, by rw [hd]; decide⟩; simp only [g, Nat.reduceEqDiff,
      ↓reduceIte] at h3'; linarith
  exact ⟨c 0, c 2, by rw [hx_eq, hc1, hc3, map_zero, zero_mul, zero_mul, add_zero, add_zero]⟩

private noncomputable def gaussianToF8 : GaussianInt →+* CyclotomicField 8 ℚ :=
  Zsqrtd.lift ⟨cyclotomicEightI, by rw [← sq, cyclotomicEightI_sq]; norm_num⟩

private theorem gaussianToF8_mk (a b : ℤ) : gaussianToF8 ⟨a, b⟩ =
    (a : CyclotomicField 8 ℚ) + (b : CyclotomicField 8 ℚ) * cyclotomicEightI := by
  simp only [gaussianToF8]; simp [mul_comm]

private theorem gaussianToF8_injective : Function.Injective gaussianToF8 :=
  Zsqrtd.lift_injective _ fun n h ↦ by nlinarith

private theorem rat_mul_gaussian (k : ℤ) (p q : ℚ) :
    ((k * ((p.den : ℤ) * q.den) : ℤ) : CyclotomicField 8 ℚ) *
        (algebraMap ℚ _ p + algebraMap ℚ _ q * cyclotomicEightI) =
      gaussianToF8 ⟨k * p.num * q.den, k * q.num * p.den⟩ := by
  have hp : (p.den : CyclotomicField 8 ℚ) * algebraMap ℚ _ p = (p.num : CyclotomicField 8 ℚ) := by
    simpa only [map_mul, map_natCast, map_intCast, eq_ratCast] using
      congrArg (algebraMap ℚ (CyclotomicField 8 ℚ)) (Rat.den_mul_eq_num p)
  have hq : (q.den : CyclotomicField 8 ℚ) * algebraMap ℚ _ q = (q.num : CyclotomicField 8 ℚ) := by
    simpa only [map_mul, map_natCast, map_intCast, eq_ratCast] using
      congrArg (algebraMap ℚ (CyclotomicField 8 ℚ)) (Rat.den_mul_eq_num q)
  rw [gaussianToF8_mk]; push_cast
  linear_combination (k : CyclotomicField 8 ℚ) * (q.den : CyclotomicField 8 ℚ) * hp +
    (k : CyclotomicField 8 ℚ) * (p.den : CyclotomicField 8 ℚ) * cyclotomicEightI * hq

private theorem galS_fixed_exists_gaussian {x₀ x₁ x₂ : CyclotomicField 8 ℚ}
    (h₀ : galS x₀ = x₀) (h₁ : galS x₁ = x₁) (h₂ : galS x₂ = x₂) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ u₀ u₁ u₂ : GaussianInt,
      (m : CyclotomicField 8 ℚ) * x₀ = gaussianToF8 u₀ ∧
      (m : CyclotomicField 8 ℚ) * x₁ = gaussianToF8 u₁ ∧
      (m : CyclotomicField 8 ℚ) * x₂ = gaussianToF8 u₂ := by
  obtain ⟨p₀, q₀, hp₀⟩ := galS_fixed_rat_form h₀
  obtain ⟨p₁, q₁, hp₁⟩ := galS_fixed_rat_form h₁
  obtain ⟨p₂, q₂, hp₂⟩ := galS_fixed_rat_form h₂
  let d₀ : ℤ := (p₀.den : ℤ) * q₀.den; let d₁ : ℤ := (p₁.den : ℤ) * q₁.den
  let d₂ : ℤ := (p₂.den : ℤ) * q₂.den
  have hdz (r : ℚ) : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr r.den_nz
  refine ⟨d₀ * d₁ * d₂, mul_ne_zero (mul_ne_zero (mul_ne_zero (hdz p₀) (hdz q₀))
      (mul_ne_zero (hdz p₁) (hdz q₁))) (mul_ne_zero (hdz p₂) (hdz q₂)),
    ⟨d₁ * d₂ * p₀.num * q₀.den, d₁ * d₂ * q₀.num * p₀.den⟩,
    ⟨d₀ * d₂ * p₁.num * q₁.den, d₀ * d₂ * q₁.num * p₁.den⟩,
    ⟨d₀ * d₁ * p₂.num * q₂.den, d₀ * d₁ * q₂.num * p₂.den⟩, ?_, ?_, ?_⟩
  · rw [hp₀, show d₀ * d₁ * d₂ = (d₁ * d₂) * ((p₀.den : ℤ) * q₀.den) by dsimp [d₀]; ring]
    exact rat_mul_gaussian _ p₀ q₀
  · rw [hp₁, show d₀ * d₁ * d₂ = (d₀ * d₂) * ((p₁.den : ℤ) * q₁.den) by dsimp [d₁]; ring]
    exact rat_mul_gaussian _ p₁ q₁
  · rw [hp₂, show d₀ * d₁ * d₂ = (d₀ * d₁) * ((p₂.den : ℤ) * q₂.den) by dsimp [d₂]]
    exact rat_mul_gaussian _ p₂ q₂

private noncomputable def thetaL : CyclotomicEightCubicExt ≃+* CyclotomicEightCubicExt :=
  cubicBaseLift galS.toRingHom (by ext q; simp [eq_ratCast])
    (fun a ↦ AlgHom.congr_fun galSHom_comp_self a)

private theorem thetaL_algebraMap (a : CyclotomicField 8 ℚ) :
    thetaL (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt a) =
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt (galS a) :=
  cubicBaseLift_algebraMap _ _ _ a

private theorem thetaL_gen : thetaL cubicExtGen = cubicExtGen := cubicBaseLift_gen _ _ _

private theorem thetaL_thetaL (x : CyclotomicEightCubicExt) : thetaL (thetaL x) = x :=
  thetaL.left_inv x

private theorem thetaL_comm_cubicSigma (x : CyclotomicEightCubicExt) :
    thetaL (cubicSigma x) = cubicSigma (thetaL x) := cubicBaseLift_comm_cubicSigma _ _ _ x

private def cubicNormForm {R : Type*} [CommRing R] (c₀ c₁ c₂ : R) : R :=
  c₀ ^ 3 - c₀ ^ 2 * c₁ + 9 * c₀ ^ 2 * c₂ - 4 * c₀ * c₁ ^ 2 + 7 * c₀ * c₁ * c₂ +
    14 * c₀ * c₂ ^ 2 - c₁ ^ 3 + c₁ ^ 2 * c₂ + 4 * c₁ * c₂ ^ 2 + c₂ ^ 3

private theorem cubicNormForm_smul {R : Type*} [CommRing R] (s c₀ c₁ c₂ : R) :
    cubicNormForm (s * c₀) (s * c₁) (s * c₂) = s ^ 3 * cubicNormForm c₀ c₁ c₂ := by
  simp only [cubicNormForm]; ring

private theorem cubicNormForm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c₀ c₁ c₂ : R) : φ (cubicNormForm c₀ c₁ c₂) = cubicNormForm (φ c₀) (φ c₁) (φ c₂) := by
  simp only [cubicNormForm, map_add, map_sub, map_mul, map_pow, map_ofNat]

private theorem cubicNormForm_prod_eq {A : Type*} [CommRing A] {t : A}
    (ht : t ^ 3 + t ^ 2 - 4 * t + 1 = 0) (c₀ c₁ c₂ : A) :
    (c₀ + c₁ * t + c₂ * t ^ 2) *
      (c₀ + c₁ * (2 - 2 * t - t ^ 2) + c₂ * (2 - 2 * t - t ^ 2) ^ 2) *
      (c₀ + c₁ * (-3 + t + t ^ 2) + c₂ * (-3 + t + t ^ 2) ^ 2) = cubicNormForm c₀ c₁ c₂ := by
  have h1 : (2 - 2 * t - t ^ 2) ^ 2 = 1 + 3 * t + t ^ 2 := by linear_combination (t + 3) * ht
  have h2 : (-3 + t + t ^ 2) ^ 2 = 8 - 3 * t - 2 * t ^ 2 := by linear_combination (t + 1) * ht
  have ht3 : t ^ 3 = -t ^ 2 + 4 * t - 1 := by linear_combination ht
  have ht4 : t ^ 4 = 5 * t ^ 2 - 5 * t + 1 := by linear_combination (t - 1) * ht
  have ht5 : t ^ 5 = -10 * t ^ 2 + 21 * t - 5 := by linear_combination (t ^ 2 - t + 5) * ht
  have ht6 : t ^ 6 = 31 * t ^ 2 - 45 * t + 10 := by
    linear_combination (t ^ 3 - t ^ 2 + 5 * t - 10) * ht
  rw [h1, h2]; simp only [cubicNormForm]; ring_nf; rw [ht3, ht4, ht5, ht6]; ring

private theorem cubicSigma_prod_eq_cubicNormForm (c₀ c₁ c₂ : CyclotomicField 8 ℚ) :
    let x := algebraMap _ CyclotomicEightCubicExt c₀ +
      algebraMap _ _ c₁ * cubicExtGen + algebraMap _ _ c₂ * cubicExtGen ^ 2
    x * cubicSigma x * cubicSigma (cubicSigma x) =
      algebraMap _ CyclotomicEightCubicExt (cubicNormForm c₀ c₁ c₂) := by
  intro x
  have hx1 : cubicSigma x = algebraMap _ _ c₀ +
      algebraMap _ _ c₁ * (2 - 2 * cubicExtGen - cubicExtGen ^ 2) +
      algebraMap _ _ c₂ * (2 - 2 * cubicExtGen - cubicExtGen ^ 2) ^ 2 := by
    simp only [x, map_add, map_mul, map_pow, AlgEquiv.commutes, cubicSigma_gen]
  have hx2 : cubicSigma (cubicSigma x) = algebraMap _ _ c₀ +
      algebraMap _ _ c₁ * (-3 + cubicExtGen + cubicExtGen ^ 2) +
      algebraMap _ _ c₂ * (-3 + cubicExtGen + cubicExtGen ^ 2) ^ 2 := by
    simp only [x, map_add, map_mul, map_pow, AlgEquiv.commutes, cubicSigma_sq_gen]
  rw [hx2, hx1, cubicNormForm_prod_eq cubicExtGen_poly, cubicNormForm_map]

local instance instFactPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

private noncomputable def cubicPolyZMod17 : (ZMod 17)[X] :=
  cubicPolyInt.map (Int.castRingHom (ZMod 17))

private theorem irreducible_cubicPolyZMod17 : Irreducible cubicPolyZMod17 := by
  have hmonZ : cubicPolyInt.Monic := by rw [cubicPolyInt]; monicity!
  have hdegZ : cubicPolyInt.natDegree = 3 := by rw [cubicPolyInt]; compute_degree!
  have hmon : cubicPolyZMod17.Monic := hmonZ.map _
  have hdeg : cubicPolyZMod17.natDegree = 3 := by rw [cubicPolyZMod17, hmonZ.natDegree_map, hdegZ]
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro x hx; rw [mem_roots hmon.ne_zero, IsRoot] at hx
  simp only [cubicPolyZMod17, cubicPolyInt, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_ofNat, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one,
    eval_ofNat] at hx
  fin_cases x <;> revert hx <;> decide

private theorem cubicNormForm_eq_zero_zmod17 {c₀ c₁ c₂ : ZMod 17}
    (h : cubicNormForm c₀ c₁ c₂ = 0) : c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have _ : Fact (Irreducible cubicPolyZMod17) := ⟨irreducible_cubicPolyZMod17⟩
  let K17 := AdjoinRoot cubicPolyZMod17; let t : K17 := AdjoinRoot.root cubicPolyZMod17
  have hpoly {a : K17} (ha : eval₂ (Int.castRingHom K17) a cubicPolyInt = 0) :
      a ^ 3 + a ^ 2 - 4 * a + 1 = 0 := by
    simpa only [cubicPolyInt, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one,
      eval₂_ofNat, eq_intCast] using ha
  have ht : t ^ 3 + t ^ 2 - 4 * t + 1 = 0 := by
    have h0 : eval₂ (AdjoinRoot.of cubicPolyZMod17) t
        (cubicPolyInt.map (Int.castRingHom (ZMod 17))) = 0 := AdjoinRoot.eval₂_root cubicPolyZMod17
    rw [eval₂_map, show (AdjoinRoot.of cubicPolyZMod17).comp (Int.castRingHom (ZMod 17)) =
      Int.castRingHom K17 by ext k; simp] at h0
    exact hpoly h0
  let s1 : K17 := 2 - 2 * t - t ^ 2
  have hs1_sq : s1 ^ 2 = 1 + 3 * t + t ^ 2 := by dsimp [s1]; linear_combination (t + 3) * ht
  have hs1 : s1 ^ 3 + s1 ^ 2 - 4 * s1 + 1 = 0 := by
    dsimp [s1]; rw [pow_succ', hs1_sq]; linear_combination -(t + 4) * ht
  let σ : K17 →ₐ[ZMod 17] K17 := AdjoinRoot.liftAlgHom cubicPolyZMod17 (Algebra.ofId _ K17) s1 (by
    change eval₂ (Algebra.ofId (ZMod 17) K17).toRingHom s1
      (cubicPolyInt.map (Int.castRingHom (ZMod 17))) = 0
    rw [eval₂_map, show (Algebra.ofId (ZMod 17) K17).toRingHom.comp (Int.castRingHom (ZMod 17)) =
      Int.castRingHom K17 by ext k; simp]
    simpa only [cubicPolyInt, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one,
      eval₂_ofNat, eq_intCast] using hs1)
  have hσt : σ t = 2 - 2 * t - t ^ 2 := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hσ2t : σ (σ t) = -3 + t + t ^ 2 := by
    simp only [hσt, map_sub, map_mul, map_pow, map_ofNat]
    rw [show (2 - 2 * t - t ^ 2) ^ 2 = 1 + 3 * t + t ^ 2 from hs1_sq]; ring
  let x : K17 := algebraMap (ZMod 17) K17 c₀ + algebraMap _ K17 c₁ * t +
    algebraMap _ K17 c₂ * t ^ 2
  have hprod : x * σ x * σ (σ x) = 0 := by
    have h1 : σ x = algebraMap _ K17 c₀ + algebraMap _ K17 c₁ * (2 - 2 * t - t ^ 2) +
        algebraMap _ K17 c₂ * (2 - 2 * t - t ^ 2) ^ 2 := by
      simp only [x, map_add, map_mul, map_pow, AlgHom.commutes, hσt]
    have h2 : σ (σ x) = algebraMap _ K17 c₀ + algebraMap _ K17 c₁ * (-3 + t + t ^ 2) +
        algebraMap _ K17 c₂ * (-3 + t + t ^ 2) ^ 2 := by
      simp only [x, map_add, map_mul, map_pow, AlgHom.commutes, hσ2t]
    rw [h2, h1, cubicNormForm_prod_eq ht, ← cubicNormForm_map (algebraMap (ZMod 17) K17), h,
      map_zero]
  have hx0 : x = 0 := by
    rcases mul_eq_zero.mp hprod with hxy | hzz
    · rcases mul_eq_zero.mp hxy with hx0 | hσx
      · exact hx0
      · exact σ.toRingHom.injective (by simpa using hσx)
    · exact σ.toRingHom.injective (σ.toRingHom.injective (by simpa using hzz))
  let pb := AdjoinRoot.powerBasis irreducible_cubicPolyZMod17.ne_zero
  have hd : pb.dim = 3 := by
    have hmonZ : cubicPolyInt.Monic := by rw [cubicPolyInt]; monicity!
    rw [AdjoinRoot.powerBasis_dim, cubicPolyZMod17, hmonZ.natDegree_map,
      show cubicPolyInt.natDegree = 3 by rw [cubicPolyInt]; compute_degree!]
  let coef : Fin pb.dim → ZMod 17 := fun i ↦ if i.1 = 0 then c₀ else if i.1 = 1 then c₁ else c₂
  have hli := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent coef (by
    rw [← Equiv.sum_comp (finCongr hd).symm, Fin.sum_univ_three]
    simp only [coef, PowerBasis.basis_eq_pow, Algebra.smul_def, finCongr_symm_apply,
      Fin.val_cast, Fin.val_zero, ↓reduceIte, pow_zero, mul_one, Fin.val_one, one_ne_zero,
      pow_one, Fin.val_two, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]; exact hx0)
  exact ⟨by simpa [coef] using hli ⟨0, by rw [hd]; decide⟩,
    by simpa [coef] using hli ⟨1, by rw [hd]; decide⟩,
    by simpa [coef] using hli ⟨2, by rw [hd]; decide⟩⟩

private def gaussianMod17 : GaussianInt →+* ZMod 17 where
  toFun z := (z.re - 4 * z.im : ZMod 17)
  map_one' := by simp
  map_mul' x y := by
    have h17 : (17 : ZMod 17) = 0 := by decide
    have hre : (x * y).re = x.re * y.re - x.im * y.im := by simp; ring
    have him : (x * y).im = x.re * y.im + x.im * y.re := by simp
    rw [hre, him]; push_cast; linear_combination -(x.im : ZMod 17) * (y.im : ZMod 17) * h17
  map_zero' := by simp
  map_add' x y := by simp; ring

private def gaussianPi : GaussianInt := ⟨4, 1⟩

private theorem gaussianPi_norm : gaussianPi.norm = 17 := by decide

private theorem gaussianPi_ne_zero : gaussianPi ≠ 0 := by decide

private theorem gaussianMod17_pi : gaussianMod17 gaussianPi = 0 := by decide

private theorem gaussianPi_dvd_of_mod17_eq_zero {z : GaussianInt} (hz : gaussianMod17 z = 0) :
    ∃ q : GaussianInt, z = gaussianPi * q := by
  have hz' : ((z.re - 4 * z.im : ℤ) : ZMod 17) = 0 := by simpa [gaussianMod17] using hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re - 4 * z.im) 17).mp hz'
  norm_num at hk
  refine ⟨⟨4 * k + z.im, -k⟩, Zsqrtd.ext ?_ ?_⟩
  · simp [gaussianPi]; linarith
  · simp [gaussianPi]

private theorem no_gaussian_norm_eq_cube_pi_sq :
    ∀ (n : ℕ) (u₀ u₁ u₂ w c : GaussianInt), w.norm.natAbs = n → w ≠ 0 → gaussianMod17 c ≠ 0 →
      cubicNormForm u₀ u₁ u₂ * c ≠ w ^ 3 * gaussianPi ^ 2 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u₀ u₁ u₂ w c hn hw0 hc heq
    have hm17 : cubicNormForm (gaussianMod17 u₀) (gaussianMod17 u₁) (gaussianMod17 u₂) *
        gaussianMod17 c = 0 := by
      simpa only [map_mul, map_pow, cubicNormForm_map, gaussianMod17_pi,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero] using congrArg gaussianMod17 heq
    obtain ⟨h0, h1, h2⟩ := cubicNormForm_eq_zero_zmod17 ((mul_eq_zero.mp hm17).resolve_right hc)
    obtain ⟨v₀, rfl⟩ := gaussianPi_dvd_of_mod17_eq_zero h0
    obtain ⟨v₁, rfl⟩ := gaussianPi_dvd_of_mod17_eq_zero h1
    obtain ⟨v₂, rfl⟩ := gaussianPi_dvd_of_mod17_eq_zero h2
    rw [cubicNormForm_smul] at heq
    have hstep1 : gaussianPi * cubicNormForm v₀ v₁ v₂ * c = w ^ 3 :=
      mul_right_cancel₀ (pow_ne_zero 2 gaussianPi_ne_zero) (by linear_combination heq)
    have hw17 : gaussianMod17 w = 0 := by
      have := congrArg gaussianMod17 hstep1
      rw [map_mul, map_mul, gaussianMod17_pi, zero_mul, zero_mul, map_pow] at this
      exact eq_zero_of_pow_eq_zero this.symm
    obtain ⟨w', rfl⟩ := gaussianPi_dvd_of_mod17_eq_zero hw17
    have hw'0 : w' ≠ 0 := fun h ↦ hw0 (by rw [h, mul_zero])
    have hw_lt : w'.norm.natAbs < n := by
      rw [← hn, Zsqrtd.norm_mul, gaussianPi_norm, Int.natAbs_mul,
        show (17 : ℤ).natAbs = 17 by decide]
      have hpos : 0 < w'.norm := lt_of_le_of_ne (Zsqrtd.norm_nonneg (by norm_num) w')
        (Ne.symm ((Zsqrtd.norm_eq_zero (fun k hk ↦ by nlinarith) w').not.mpr hw'0))
      have hna : 0 < w'.norm.natAbs := Int.natAbs_pos.mpr hpos.ne'; omega
    exact ih w'.norm.natAbs hw_lt v₀ v₁ v₂ w' c rfl hw'0 hc
      (mul_left_cancel₀ gaussianPi_ne_zero (by linear_combination hstep1))

private theorem thetaL_fixed_norm_eq_gaussian {y : CyclotomicEightCubicExt} (hθy : thetaL y = y)
    {a : CyclotomicField 8 ℚ}
    (hy_norm : y * cubicSigma y * cubicSigma (cubicSigma y) = algebraMap _ _ a) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ u₀ u₁ u₂ : GaussianInt,
      gaussianToF8 (cubicNormForm u₀ u₁ u₂) = (m : CyclotomicField 8 ℚ) ^ 3 * a := by
  obtain ⟨y₀, y₁, y₂, hy_eq⟩ := cubicExt_basis_decomp y
  have hy_eq' : thetaL y = algebraMap _ _ (galS y₀) + algebraMap _ _ (galS y₁) * cubicExtGen +
      algebraMap _ _ (galS y₂) * cubicExtGen ^ 2 := by
    conv_lhs => rw [hy_eq]; simp only [map_add, map_mul, map_pow, thetaL_algebraMap, thetaL_gen]
  obtain ⟨hy₀, hy₁, hy₂⟩ := cubicExt_coords_eq (hy_eq'.symm.trans (hθy.trans hy_eq))
  obtain ⟨m, hm0, u₀, u₁, u₂, hu₀, hu₁, hu₂⟩ := galS_fixed_exists_gaussian hy₀ hy₁ hy₂
  have hnf_y : cubicNormForm y₀ y₁ y₂ = a := (algebraMap _ CyclotomicEightCubicExt).injective <| by
    rw [← hy_norm, hy_eq, cubicSigma_prod_eq_cubicNormForm]
  exact ⟨m, hm0, u₀, u₁, u₂, by
    rw [cubicNormForm_map, ← hu₀, ← hu₁, ← hu₂, cubicNormForm_smul, hnf_y]⟩

private theorem no_four_add_i_gaussian_norm (m : ℤ) (hm0 : m ≠ 0) (u₀ u₁ u₂ : GaussianInt)
    (hnf : gaussianToF8 (cubicNormForm u₀ u₁ u₂) =
      (m : CyclotomicField 8 ℚ) ^ 3 * ((4 + cyclotomicEightI) / (4 - cyclotomicEightI)) ^ 2) :
    False := by
  have h4sub_ne : (4 - cyclotomicEightI : CyclotomicField 8 ℚ) ≠ 0 := fun h ↦ by
    have hre := congrArg (fun z : CyclotomicField 8 ℚ ↦ (cyclotomicEightEmb₁ z).re) h
    simp only [map_sub, map_ofNat, cyclotomicEightEmb₁_i, map_zero, Complex.sub_re,
      Complex.re_ofNat, Complex.I_re, sub_zero, Complex.zero_re] at hre; norm_num at hre
  have hnf_g : gaussianToF8 (cubicNormForm u₀ u₁ u₂ * ⟨4, -1⟩ ^ 2) =
      gaussianToF8 ((m : GaussianInt) ^ 3 * gaussianPi ^ 2) := by
    rw [map_mul, hnf, map_pow, gaussianToF8_mk, map_mul, map_pow, map_intCast, map_pow,
      gaussianPi, gaussianToF8_mk]; push_cast
    rw [show (4 : CyclotomicField 8 ℚ) + (-1 : CyclotomicField 8 ℚ) * cyclotomicEightI =
        4 - cyclotomicEightI by ring,
      show (4 : CyclotomicField 8 ℚ) + (1 : CyclotomicField 8 ℚ) * cyclotomicEightI =
        4 + cyclotomicEightI by ring, div_pow]
    field_simp [h4sub_ne]
  have h_eq : cubicNormForm u₀ u₁ u₂ * ⟨4, -1⟩ ^ 2 = (m : GaussianInt) ^ 3 * gaussianPi ^ 2 :=
    gaussianToF8_injective hnf_g
  have hmod : gaussianMod17 (⟨4, -1⟩ ^ 2) ≠ 0 := by
    rw [map_pow, show gaussianMod17 ⟨4, -1⟩ = 8 by decide]; decide
  exact no_gaussian_norm_eq_cube_pi_sq _ u₀ u₁ u₂ _ _ rfl (Int.cast_ne_zero.mpr hm0) hmod h_eq

/-- Norm non-representability: no `L/F`-relative norm equals `(4 + i) / (4 - i)`. -/
theorem norm_cubicSigma_ne_cyclicUnit_core (b : CyclotomicEightCubicExt) :
    b * cubicSigma b * cubicSigma (cubicSigma b) ≠
      algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt
        ((4 + cyclotomicEightI) / (4 - cyclotomicEightI)) := by
  intro hb; let y : CyclotomicEightCubicExt := b * thetaL b
  have hθy : thetaL y = y := by simp only [y, map_mul, thetaL_thetaL b, mul_comm]
  have hθa : thetaL (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt
      ((4 + cyclotomicEightI) / (4 - cyclotomicEightI))) =
      algebraMap _ _ ((4 + cyclotomicEightI) / (4 - cyclotomicEightI)) := by
    rw [thetaL_algebraMap, map_div₀, map_add, map_sub, map_ofNat, galS_i]
  have hprod : (b * thetaL b) * cubicSigma (b * thetaL b) * cubicSigma (cubicSigma (b * thetaL b)) =
      (b * cubicSigma b * cubicSigma (cubicSigma b)) *
        thetaL (b * cubicSigma b * cubicSigma (cubicSigma b)) := by
    simp only [map_mul, thetaL_comm_cubicSigma]; ac_rfl
  have hy_norm : y * cubicSigma y * cubicSigma (cubicSigma y) =
      algebraMap _ _ (((4 + cyclotomicEightI) / (4 - cyclotomicEightI)) ^ 2) := by
    dsimp [y]; rw [hprod, hb, hθa, ← map_mul, sq]
  obtain ⟨m, hm0, u₀, u₁, u₂, hnf⟩ := thetaL_fixed_norm_eq_gaussian hθy hy_norm
  exact no_four_add_i_gaussian_norm m hm0 u₀ u₁ u₂ hnf

end CubicExtension

/-! ### 4a. Real Roots, Embeddings, and Positivity of the Trace on `L` -/

section RealRootsAndTrace

local instance instIsCMFieldCyclotomicEight'' : IsCMField (CyclotomicField 8 ℚ) :=
  isCMField_cyclotomicEight

/-- Real polynomial `X^3 + X^2 - 4X + 1 ∈ ℝ[X]`. -/
@[expose] noncomputable def cubicPolyReal : ℝ[X] := X ^ 3 + X ^ 2 - 4 * X + 1

private theorem cubicPolyReal_eval (x : ℝ) :
    cubicPolyReal.eval x = x ^ 3 + x ^ 2 - 4 * x + 1 := by simp [cubicPolyReal]

/-- Intermediate value existence of a root of `cubicPolyReal` in `(a, b)` given sign change. -/
theorem exists_cubicPolyReal_root_in_Ioo {a b : ℝ} (hab : a ≤ b)
    (hsign : (cubicPolyReal.eval a < 0 ∧ 0 < cubicPolyReal.eval b) ∨
      (0 < cubicPolyReal.eval a ∧ cubicPolyReal.eval b < 0)) :
    ∃ r ∈ Set.Ioo a b, r ^ 3 + r ^ 2 - 4 * r + 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ ↦ cubicPolyReal.eval x) (Set.Icc a b) :=
    cubicPolyReal.continuous.continuousOn
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨r, hr, h0⟩ := intermediate_value_Icc hab hc ⟨ha.le, hb.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ ha.ne (h ▸ h0),
      lt_of_le_of_ne hr.2 fun h ↦ hb.ne' (h ▸ h0)⟩, by simpa [cubicPolyReal_eval] using h0⟩
  · obtain ⟨r, hr, h0⟩ := intermediate_value_Icc' hab hc ⟨hb.le, ha.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 fun h ↦ ha.ne' (h ▸ h0),
      lt_of_le_of_ne hr.2 fun h ↦ hb.ne (h ▸ h0)⟩, by simpa [cubicPolyReal_eval] using h0⟩

private theorem exists_root_Ioo_zero :
    ∃ r ∈ Set.Ioo (-3 : ℝ) (-5 / 2), r ^ 3 + r ^ 2 - 4 * r + 1 = 0 :=
  exists_cubicPolyReal_root_in_Ioo (by norm_num)
    (Or.inl ⟨by rw [cubicPolyReal_eval]; norm_num, by rw [cubicPolyReal_eval]; norm_num⟩)

private theorem exists_root_Ioo_one :
    ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 3), r ^ 3 + r ^ 2 - 4 * r + 1 = 0 :=
  exists_cubicPolyReal_root_in_Ioo (by norm_num)
    (Or.inr ⟨by rw [cubicPolyReal_eval]; norm_num, by rw [cubicPolyReal_eval]; norm_num⟩)

private theorem exists_root_Ioo_two :
    ∃ r ∈ Set.Ioo (1 : ℝ) 2, r ^ 3 + r ^ 2 - 4 * r + 1 = 0 :=
  exists_cubicPolyReal_root_in_Ioo (by norm_num)
    (Or.inl ⟨by rw [cubicPolyReal_eval]; norm_num, by rw [cubicPolyReal_eval]; norm_num⟩)

/-- The three ordered real roots `α₀ < α₁ < α₂` of `X^3 + X^2 - 4X + 1`. -/
noncomputable def cubicRoot (k : Fin 3) : ℝ :=
  if k = 0 then exists_root_Ioo_zero.choose
  else if k = 1 then exists_root_Ioo_one.choose else exists_root_Ioo_two.choose

/-- Isolating interval `(-3, -5/2)` for `cubicRoot 0`. -/
theorem cubicRoot_zero_mem : cubicRoot 0 ∈ Set.Ioo (-3 : ℝ) (-5 / 2) := by
  simpa [cubicRoot] using exists_root_Ioo_zero.choose_spec.1

/-- Isolating interval `(0, 1/3)` for `cubicRoot 1`. -/
theorem cubicRoot_one_mem : cubicRoot 1 ∈ Set.Ioo (0 : ℝ) (1 / 3) := by
  simpa [cubicRoot] using exists_root_Ioo_one.choose_spec.1

/-- Isolating interval `(1, 2)` for `cubicRoot 2`. -/
theorem cubicRoot_two_mem : cubicRoot 2 ∈ Set.Ioo (1 : ℝ) 2 := by
  simpa [cubicRoot] using exists_root_Ioo_two.choose_spec.1

/-- Root equation `α_k^3 + α_k^2 - 4 α_k + 1 = 0` for each `k : Fin 3`. -/
theorem cubicRoot_poly (k : Fin 3) :
    cubicRoot k ^ 3 + cubicRoot k ^ 2 - 4 * cubicRoot k + 1 = 0 := by
  fin_cases k
  · simpa [cubicRoot] using exists_root_Ioo_zero.choose_spec.2
  · simpa [cubicRoot] using exists_root_Ioo_one.choose_spec.2
  · simpa [cubicRoot] using exists_root_Ioo_two.choose_spec.2

/-- Strict monotonicity `cubicRoot 0 < cubicRoot 1 < cubicRoot 2`. -/
theorem cubicRoot_strictMono : StrictMono cubicRoot := by
  intro i j hij
  obtain ⟨h0a, h0b⟩ := cubicRoot_zero_mem; obtain ⟨h1a, h1b⟩ := cubicRoot_one_mem
  obtain ⟨h2a, h2b⟩ := cubicRoot_two_mem
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- Exhaustion of complex roots of `X^3 + X^2 - 4X + 1` by
`{cubicRoot 0, cubicRoot 1, cubicRoot 2}`. -/
theorem cubicPolyComplex_root_mem {r : ℂ} (hr : r ^ 3 + r ^ 2 - 4 * r + 1 = 0) :
    r = (cubicRoot 0 : ℂ) ∨ r = (cubicRoot 1 : ℂ) ∨ r = (cubicRoot 2 : ℂ) := by
  let P : ℂ[X] := X ^ 3 + X ^ 2 - 4 * X + 1
  have hP0 : P ≠ 0 := (by dsimp [P]; monicity! : P.Monic).ne_zero
  have hdeg : P.natDegree = 3 := by dsimp [P]; compute_degree!
  have hrt : ∀ {z : ℂ}, z ^ 3 + z ^ 2 - 4 * z + 1 = 0 → z ∈ P.roots.toFinset := fun hz ↦ by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot]
    simpa only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using hz
  have hc_root (k : Fin 3) : (cubicRoot k : ℂ) ∈ P.roots.toFinset :=
    hrt (by exact_mod_cast cubicRoot_poly k)
  by_contra hnot; push Not at hnot
  have h01 : (cubicRoot 0 : ℂ) ≠ cubicRoot 1 :=
    Complex.ofReal_injective.ne (cubicRoot_strictMono (by decide : (0 : Fin 3) < 1)).ne
  have h02 : (cubicRoot 0 : ℂ) ≠ cubicRoot 2 :=
    Complex.ofReal_injective.ne (cubicRoot_strictMono (by decide : (0 : Fin 3) < 2)).ne
  have h12 : (cubicRoot 1 : ℂ) ≠ cubicRoot 2 :=
    Complex.ofReal_injective.ne (cubicRoot_strictMono (by decide : (1 : Fin 3) < 2)).ne
  let S : Finset ℂ := {r, (cubicRoot 0 : ℂ), (cubicRoot 1 : ℂ), (cubicRoot 2 : ℂ)}
  have hSsub : S ⊆ P.roots.toFinset := fun z hz ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> [exact hrt hr; exact hc_root 0;
      exact hc_root 1; exact hc_root 2]
  have hScard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h01, h02, h12, hnot]
  have hle : S.card ≤ P.natDegree := (Finset.card_le_card hSsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  omega

private theorem cubicPolyReal_root_mem {r : ℝ} (hr : r ^ 3 + r ^ 2 - 4 * r + 1 = 0) :
    r = cubicRoot 0 ∨ r = cubicRoot 1 ∨ r = cubicRoot 2 := by
  simpa only [Complex.ofReal_inj] using
    cubicPolyComplex_root_mem (r := (r : ℂ)) (by exact_mod_cast hr)

private theorem cubicRoot_image_eq (k : Fin 3) :
    (2 - 2 * cubicRoot k - cubicRoot k ^ 2) ^ 3 + (2 - 2 * cubicRoot k - cubicRoot k ^ 2) ^ 2 -
      4 * (2 - 2 * cubicRoot k - cubicRoot k ^ 2) + 1 = 0 := by
  have hk := cubicRoot_poly k
  have hsq : (2 - 2 * cubicRoot k - cubicRoot k ^ 2) ^ 2 =
      1 + 3 * cubicRoot k + cubicRoot k ^ 2 := by linear_combination (cubicRoot k + 3) * hk
  rw [pow_succ', hsq]; linear_combination -(cubicRoot k + 4) * hk

/-- Galois root cycling `g(α₁) = α₂`. -/
theorem cubicRoot_cycle_one :
    2 - 2 * cubicRoot 1 - cubicRoot 1 ^ 2 = cubicRoot 2 := by
  obtain ⟨h0a, h0b⟩ := cubicRoot_zero_mem; obtain ⟨h1a, h1b⟩ := cubicRoot_one_mem
  rcases cubicPolyReal_root_mem (cubicRoot_image_eq 1) with h | h | h
  · nlinarith
  · nlinarith
  · exact h

/-- Galois root cycling `g(α₂) = α₀`. -/
theorem cubicRoot_cycle_two :
    2 - 2 * cubicRoot 2 - cubicRoot 2 ^ 2 = cubicRoot 0 := by
  obtain ⟨h1a, h1b⟩ := cubicRoot_one_mem; obtain ⟨h2a, h2b⟩ := cubicRoot_two_mem
  rcases cubicPolyReal_root_mem (cubicRoot_image_eq 2) with h | h | h
  · exact h
  · nlinarith
  · nlinarith

/-- Galois root cycling `g(α₀) = α₁`. -/
theorem cubicRoot_cycle_zero :
    2 - 2 * cubicRoot 0 - cubicRoot 0 ^ 2 = cubicRoot 1 := by
  let g : ℝ → ℝ := fun x ↦ 2 - 2 * x - x ^ 2
  have hcyc {x : ℝ} (hx : x ^ 3 + x ^ 2 - 4 * x + 1 = 0) : g (g (g x)) = x := by
    have h1 : g x ^ 2 = 1 + 3 * x + x ^ 2 := by dsimp [g]; linear_combination (x + 3) * hx
    have h2 : g (g x) = -3 + x + x ^ 2 := by dsimp [g]; rw [h1]; ring
    rw [h2]; dsimp [g]
    rw [show (-3 + x + x ^ 2) ^ 2 = 8 - 3 * x - 2 * x ^ 2 by linear_combination (x + 1) * hx]
    ring
  change g (cubicRoot 0) = cubicRoot 1
  rw [← cubicRoot_cycle_two]; change g (g (cubicRoot 2)) = cubicRoot 1
  rw [← cubicRoot_cycle_one]; exact hcyc (cubicRoot_poly 1)

/-- Elementary rational bounds `7/5 < √2 < 3/2`. -/
theorem sqrt2_bounds : (7 / 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Signature `(1, 2)` signs `α₀ + √2 - 2 < 0`, `α₁ + √2 - 2 < 0`, `α₂ + √2 - 2 > 0`. -/
theorem cubicRoot_plus_sqrt2_sub_two_signs :
    cubicRoot 0 + Real.sqrt 2 - 2 < 0 ∧ cubicRoot 1 + Real.sqrt 2 - 2 < 0 ∧
      0 < cubicRoot 2 + Real.sqrt 2 - 2 := by
  obtain ⟨_, h0b⟩ := cubicRoot_zero_mem; obtain ⟨_, h1b⟩ := cubicRoot_one_mem
  obtain ⟨h2a, _⟩ := cubicRoot_two_mem; obtain ⟨hs1, hs2⟩ := sqrt2_bounds
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Signature `(0, 3)` negativity `α_k - √2 - 2 < 0` for all `k : Fin 3`. -/
theorem cubicRoot_sub_sqrt2_sub_two_neg (k : Fin 3) :
    cubicRoot k - Real.sqrt 2 - 2 < 0 := by
  obtain ⟨_, h0b⟩ := cubicRoot_zero_mem; obtain ⟨_, h1b⟩ := cubicRoot_one_mem
  obtain ⟨_, h2b⟩ := cubicRoot_two_mem; obtain ⟨hs1, _⟩ := sqrt2_bounds
  fin_cases k <;> dsimp <;> linarith

private theorem cubicEmb_eval₂ (φ : CyclotomicField 8 ℚ →+* ℂ) (k : Fin 3) :
    eval₂ φ (cubicRoot k : ℂ) cubicPolyF8 = 0 := by
  change eval₂ φ (cubicRoot k : ℂ) (cubicPolyRat.map (algebraMap ℚ (CyclotomicField 8 ℚ))) = 0
  rw [eval₂_map, show φ.comp (algebraMap ℚ (CyclotomicField 8 ℚ)) = algebraMap ℚ ℂ by
    ext q; simp [eq_ratCast]]
  have hk : (cubicRoot k : ℂ) ^ 3 + (cubicRoot k : ℂ) ^ 2 - 4 * (cubicRoot k : ℂ) + 1 = 0 := by
    exact_mod_cast cubicRoot_poly k
  simpa only [cubicPolyRat, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one,
    eval₂_ofNat, eq_ratCast] using hk

/-- Complex embedding `CyclotomicEightCubicExt →+* ℂ` extending `φ : F →+* ℂ` via `η ↦ α_k`. -/
noncomputable def cubicEmb (φ : CyclotomicField 8 ℚ →+* ℂ) (k : Fin 3) :
    CyclotomicEightCubicExt →+* ℂ :=
  (AdjoinRoot.lift φ (cubicRoot k : ℂ) (cubicEmb_eval₂ φ k)).comp cubicExtValAlgEquiv.toRingHom

/-- Restriction of `cubicEmb φ k` to `F` equals `φ`. -/
theorem cubicEmb_algebraMap (φ : CyclotomicField 8 ℚ →+* ℂ) (k : Fin 3)
    (a : CyclotomicField 8 ℚ) :
    cubicEmb φ k (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt a) = φ a := by
  change AdjoinRoot.lift φ (cubicRoot k : ℂ) (cubicEmb_eval₂ φ k)
    (cubicExtValAlgEquiv (algebraMap _ _ a)) = φ a
  rw [cubicExtValAlgEquiv.commutes a, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

/-- Evaluation of `cubicEmb φ k` on `cubicExtGen` equals `(cubicRoot k : ℂ)`. -/
theorem cubicEmb_gen (φ : CyclotomicField 8 ℚ →+* ℂ) (k : Fin 3) :
    cubicEmb φ k cubicExtGen = (cubicRoot k : ℂ) := AdjoinRoot.lift_root (cubicEmb_eval₂ φ k)

/-- Galois cycling `cubicEmb φ k (cubicSigma x) = cubicEmb φ (k + 1) x`. -/
theorem cubicEmb_sigma (φ : CyclotomicField 8 ℚ →+* ℂ) (k : Fin 3)
    (x : CyclotomicEightCubicExt) : cubicEmb φ k (cubicSigma x) = cubicEmb φ (k + 1) x := by
  obtain ⟨c₀, c₁, c₂, rfl⟩ := cubicExt_basis_decomp x
  have hcyc : (2 : ℂ) - 2 * (cubicRoot k : ℂ) - (cubicRoot k : ℂ) ^ 2 =
      (cubicRoot (k + 1) : ℂ) := by
    fin_cases k <;> [exact_mod_cast cubicRoot_cycle_zero; exact_mod_cast cubicRoot_cycle_one;
      exact_mod_cast cubicRoot_cycle_two]
  simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, AlgEquiv.commutes, cubicSigma_gen,
    cubicEmb_algebraMap, cubicEmb_gen, hcyc]

/-- Any `ℚ`-algebra homomorphism `L →ₐ[ℚ] ℂ` intertwines `cubicConj` with `starRingEnd ℂ`. -/
theorem ratAlgHom_cubicConj (σ : CyclotomicEightCubicExt →ₐ[ℚ] ℂ)
    (x : CyclotomicEightCubicExt) : σ (cubicConj x) = starRingEnd ℂ (σ x) := by
  have hr : σ cubicExtGen ^ 3 + σ cubicExtGen ^ 2 - 4 * σ cubicExtGen + 1 = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] using
      congrArg σ cubicExtGen_poly
  have hr_conj : starRingEnd ℂ (σ cubicExtGen) = σ cubicExtGen := by
    rcases cubicPolyComplex_root_mem hr with h | h | h <;> rw [h, Complex.conj_ofReal]
  obtain ⟨c₀, c₁, c₂, rfl⟩ := cubicExt_basis_decomp x
  let φ : CyclotomicField 8 ℚ →+* ℂ := σ.toRingHom.comp (algebraMap _ CyclotomicEightCubicExt)
  have hφ (c : CyclotomicField 8 ℚ) :
      σ (algebraMap (CyclotomicField 8 ℚ) CyclotomicEightCubicExt
        (complexConj (CyclotomicField 8 ℚ) c)) = starRingEnd ℂ (σ (algebraMap _ _ c)) :=
    complexEmbedding_complexConj (CyclotomicField 8 ℚ) φ c
  simp only [map_add, map_mul, map_pow, cubicConj_algebraMap, cubicConj_gen, hφ, hr_conj]

/-- Embedding compatibility `cubicEmb φ k (cubicConj x) = starRingEnd ℂ (cubicEmb φ k x)`. -/
theorem cubicEmb_conj (φ : CyclotomicField 8 ℚ →+* ℂ) (k : Fin 3)
    (x : CyclotomicEightCubicExt) :
    cubicEmb φ k (cubicConj x) = starRingEnd ℂ (cubicEmb φ k x) := by
  let σ : CyclotomicEightCubicExt →ₐ[ℚ] ℂ :=
    { toRingHom := cubicEmb φ k
      commutes' := fun q ↦ by
        change cubicEmb φ k (algebraMap ℚ CyclotomicEightCubicExt q) = algebraMap ℚ ℂ q
        rw [IsScalarTower.algebraMap_apply ℚ (CyclotomicField 8 ℚ) CyclotomicEightCubicExt,
          cubicEmb_algebraMap]; simp [eq_ratCast] }
  exact ratAlgHom_cubicConj σ x

/-- Strict positivity of `Tr_{L/ℚ}(y * cubicConj y)` for nonzero `y`. -/
theorem algTrace_cubicExt_mul_cubicConj_pos {y : CyclotomicEightCubicExt} (hy : y ≠ 0) :
    0 < algTrace ℚ CyclotomicEightCubicExt (y * cubicConj y) := by
  let σ₀ : CyclotomicEightCubicExt →ₐ[ℚ] ℂ :=
    { toRingHom := cubicEmb cyclotomicEightEmb₁ 0
      commutes' := fun q ↦ by
        change cubicEmb cyclotomicEightEmb₁ 0 (algebraMap ℚ CyclotomicEightCubicExt q) =
          algebraMap ℚ ℂ q
        rw [IsScalarTower.algebraMap_apply ℚ (CyclotomicField 8 ℚ) CyclotomicEightCubicExt,
          cubicEmb_algebraMap]; simp [eq_ratCast] }
  have htr : algebraMap ℚ ℂ (algTrace ℚ CyclotomicEightCubicExt (y * cubicConj y)) =
      ∑ σ : CyclotomicEightCubicExt →ₐ[ℚ] ℂ, σ (y * cubicConj y) := by
    rw [algTrace_apply, ← Algebra.trace_apply]; exact trace_eq_sum_embeddings ℂ
  have hre := congrArg Complex.re htr
  have hlhs : (algebraMap ℚ ℂ (algTrace ℚ CyclotomicEightCubicExt (y * cubicConj y))).re =
      (algTrace ℚ CyclotomicEightCubicExt (y * cubicConj y) : ℝ) := by simp [eq_ratCast]
  have hrhs : (∑ σ : CyclotomicEightCubicExt →ₐ[ℚ] ℂ, σ (y * cubicConj y)).re =
      ∑ σ : CyclotomicEightCubicExt →ₐ[ℚ] ℂ, ‖σ y‖ ^ 2 := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, ratAlgHom_cubicConj, Complex.mul_conj']; norm_cast
  rw [hlhs, hrhs] at hre
  have hpos0 : 0 < ‖σ₀ y‖ ^ 2 :=
    sq_pos_iff.mpr (norm_ne_zero_iff.mpr ((_root_.map_ne_zero σ₀).mpr hy))
  have hsum_pos : 0 < ∑ σ : CyclotomicEightCubicExt →ₐ[ℚ] ℂ, ‖σ y‖ ^ 2 :=
    lt_of_lt_of_le hpos0 (Finset.single_le_sum (fun σ _ ↦ sq_nonneg ‖σ y‖) (Finset.mem_univ σ₀))
  exact Rat.cast_pos.mp (hre.symm ▸ hsum_pos)

end RealRootsAndTrace

end UnitaryPELShimura
