module

public import PaperLib.KnotTheory.TristramLevine.Basic
public import PaperLib.KnotTheory.TristramLevine.Nullity
public import PaperLib.KnotTheory.TristramLevine.PrimePower

import PaperLib.KnotTheory.Slice.FoxMilnor
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.Topology.Algebra.Matrix.Realify
import TauCeti.Topology.Algebra.Module.BilinearForm
/-!
# Semicontinuity, Tristram--Levine Signature Jumps, and the Trefoil Profile

Building on the core one-sided limits (`tristramLevineLeftLim`, `tristramLevineRightLim`),
jump function (`tristramLevineJump`), unconditional symmetries, `S`-equivalence invariance,
and nonsingular continuity defined in and re-exported from
`PaperLib.KnotTheory.TristramLevine.Basic`, this module develops lower semicontinuity of
Hermitian inertia indices over `RCLike` scalars, one-sided limits near `ω = 1`,
punctured-neighborhood parity, evenness and jump--nullity bounds, block additivity, metabolic
vanishing and algebraic concordance invariance, prime-power nullity and jump vanishing, and the
complete unit-circle profile of the trefoil knot.

## Main declarations

* `Matrix.IsHermitian.eventually_posInertia_le_of_continuousAt`,
  `Matrix.IsHermitian.eventually_negInertia_le_of_continuousAt`,
  `Matrix.IsHermitian.eventually_abs_signature_sub_le_nullity_sub_of_continuousAt`.
* `TauCeti.KnotTheory.even_tristramLevineJump`,
  `TauCeti.KnotTheory.abs_tristramLevineJump_le_two_mul_nullity`,
  `TauCeti.KnotTheory.abs_averagedTristramLevineSignature_sub_le_nullity`,
  `TauCeti.KnotTheory.tristramLevineJump_fromBlocks_zero`.
* `TauCeti.KnotTheory.IsMetabolicSeifertMatrix.tristramLevineJump_eq_zero`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.IsAlgebraicallySlice.tristramLevineJump_eq_zero`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant.tristramLevineJump_eq`,
  `TauCeti.KnotTheory.tristramLevineNullity_eq_zero_of_pow_prime_pow_eq_one`,
  `TauCeti.KnotTheory.tristramLevineJump_eq_zero_of_pow_prime_pow_eq_one`.
* `TauCeti.KnotTheory.tristramLevineSignature_trefoilSeifertMatrix`,
  `TauCeti.KnotTheory.tristramLevineNullity_trefoilSeifertMatrix`,
  `TauCeti.KnotTheory.tristramLevineJump_trefoilSeifertMatrix_exp_pi_div_three`,
  `TauCeti.KnotTheory.averagedTristramLevineSignature_trefoilSeifertMatrix`.
-/

@[expose] public section

open Filter Topology Function Matrix LaurentPolynomial
open scoped ComplexConjugate

/-! ### 1. Lower semicontinuity of Hermitian inertia indices -/
namespace Matrix.IsHermitian

section Semicontinuity
variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
  {B : X → Matrix ι ι 𝕜} {x₀ : X}
/-- **Lower semicontinuity of the negative Hermitian inertia index** at `x₀`. -/
theorem eventually_negInertia_le_of_continuousAt (hB : ∀ x, (B x).IsHermitian)
    (hc : ContinuousAt B x₀) : ∀ᶠ x in 𝓝 x₀, (hB x₀).negInertia ≤ (hB x).negInertia := by
  classical
  let V : X → (ι ⊕ ι → ℝ) →L[ℝ] (ι ⊕ ι → ℝ) →L[ℝ] ℝ :=
    fun x ↦ (Matrix.toLinearMap₂' ℝ (B x).realify).toContinuousBilinearMap
  have hV : ContinuousAt V x₀ := _root_.continuousAt_clm_apply.2 fun u ↦
    _root_.continuousAt_clm_apply (f := fun x ↦ V x u) |>.2 fun w ↦ by
      rw [show (fun x ↦ V x u w) = (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦
        ∑ p, u p * ∑ q, M p q * w q) ∘ fun x ↦ (B x).realify by
        ext x; simp [V, toLinearMap₂'_apply', dotProduct, mulVec]]
      exact (by fun_prop : Continuous fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦
        ∑ p, u p * ∑ q, M p q * w q).continuousAt.comp
        (Matrix.isClosedEmbedding_realify.continuous.continuousAt.comp hc)
  have hquad : ∀ x, (V x).toBilinForm.toQuadraticMap = (B x).realify.toQuadraticForm' :=
    fun x ↦ by rw [LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap]; rfl
  filter_upwards [ContinuousLinearMap.eventually_sigNeg_toBilinForm_le_of_continuousAt hV]
    with x hx
  rw [hquad, hquad, (hB x₀).sigNeg_toQuadraticForm'_realify,
    (hB x).sigNeg_toQuadraticForm'_realify] at hx; omega

/-- **Lower semicontinuity of the positive Hermitian inertia index** at `x₀`. -/
theorem eventually_posInertia_le_of_continuousAt (hB : ∀ x, (B x).IsHermitian)
    (hc : ContinuousAt B x₀) : ∀ᶠ x in 𝓝 x₀, (hB x₀).posInertia ≤ (hB x).posInertia := by
  filter_upwards [eventually_negInertia_le_of_continuousAt (fun x ↦ (hB x).neg) hc.neg] with x hx
  rwa [(hB x₀).negInertia_neg, (hB x).negInertia_neg] at hx

/-- **Local signature oscillation bound via nullity drop**:
`|(hB x).signature - (hB x₀).signature| ≤ (B x₀).nullity - (B x).nullity` near `x₀`. -/
theorem eventually_abs_signature_sub_le_nullity_sub_of_continuousAt (hB : ∀ x, (B x).IsHermitian)
    (hc : ContinuousAt B x₀) : ∀ᶠ x in 𝓝 x₀,
      |(hB x).signature - (hB x₀).signature| ≤ ((B x₀).nullity : ℤ) - ((B x).nullity : ℤ) := by
  filter_upwards [eventually_posInertia_le_of_continuousAt hB hc,
    eventually_negInertia_le_of_continuousAt hB hc] with x hpos hneg
  have hsx := (hB x).signature_eq_posInertia_sub_negInertia
  have hs0 := (hB x₀).signature_eq_posInertia_sub_negInertia
  have hsumx := (hB x).posInertia_add_negInertia_add_nullity
  have hsum0 := (hB x₀).posInertia_add_negInertia_add_nullity; rw [abs_le]; constructor <;> omega

/-- **Local signature oscillation bound via point nullity**:
`|(hB x).signature - (hB x₀).signature| ≤ (B x₀).nullity` near `x₀`. -/
theorem eventually_abs_signature_sub_le_nullity_of_continuousAt (hB : ∀ x, (B x).IsHermitian)
    (hc : ContinuousAt B x₀) :
    ∀ᶠ x in 𝓝 x₀, |(hB x).signature - (hB x₀).signature| ≤ ((B x₀).nullity : ℤ) :=
  (eventually_abs_signature_sub_le_nullity_sub_of_continuousAt hB hc).mono fun _ h ↦
    h.trans (by omega)
end Semicontinuity
end Matrix.IsHermitian

namespace TauCeti.KnotTheory

section LocalSignatureNullity
variable {ι : Type*} [Fintype ι]

/-- Along `ℂ`, `|σ_z(V) - σ_ω(V)| ≤ η_ω(V) - η_z(V)` for all `z` in a neighborhood of `ω`. -/
theorem eventually_abs_tristramLevineSignature_sub_le_nullity_sub (V : Matrix ι ι ℝ) (ω : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 ω, |tristramLevineSignature V z - tristramLevineSignature V ω| ≤
        (tristramLevineNullity V ω : ℤ) - (tristramLevineNullity V z : ℤ) := by
  filter_upwards [Matrix.IsHermitian.eventually_abs_signature_sub_le_nullity_sub_of_continuousAt
    (isHermitian_tristramLevineForm V) (continuous_tristramLevineForm V).continuousAt] with z hz
  simpa only [tristramLevineSignature_def, tristramLevineNullity_def] using hz

/-- Along `ℂ`, `|σ_z(V) - σ_ω(V)| ≤ η_ω(V)` for all `z` in a neighborhood of `ω`. -/
theorem eventually_abs_tristramLevineSignature_sub_le_nullity (V : Matrix ι ι ℝ) (ω : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 ω,
      |tristramLevineSignature V z - tristramLevineSignature V ω| ≤ tristramLevineNullity V ω :=
  (eventually_abs_tristramLevineSignature_sub_le_nullity_sub V ω).mono fun _ h ↦ h.trans (by omega)
end LocalSignatureNullity

/-! ### 2. One-sided limits near `ω = 1` -/
section NearOne
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ}

/-- When `(V - Vᵀ).det ≠ 0`, the clockwise limit `tristramLevineLeftLim V 1` vanishes. -/
theorem tristramLevineLeftLim_one_of_det_sub_transpose_ne_zero (hdet : (V - Vᵀ).det ≠ 0) :
    tristramLevineLeftLim V 1 = 0 :=
  leftLim_tristramLevineSignature_one_of_det_sub_transpose_ne_zero hdet

/-- When `(V - Vᵀ).det ≠ 0`, the counterclockwise limit `tristramLevineRightLim V 1` vanishes. -/
theorem tristramLevineRightLim_one_of_det_sub_transpose_ne_zero (hdet : (V - Vᵀ).det ≠ 0) :
    tristramLevineRightLim V 1 = 0 :=
  rightLim_tristramLevineSignature_one_of_det_sub_transpose_ne_zero hdet

/-- For `1 : Matrix ι ι ℝ`, `tristramLevineLeftLim 1 1 = Fintype.card ι`. -/
@[simp] theorem tristramLevineLeftLim_one_matrix :
    tristramLevineLeftLim (1 : Matrix ι ι ℝ) 1 = Fintype.card ι :=
  leftLim_tristramLevineSignature_one_matrix

/-- For `1 : Matrix ι ι ℝ`, `tristramLevineRightLim 1 1 = Fintype.card ι`. -/
@[simp] theorem tristramLevineRightLim_one_matrix :
    tristramLevineRightLim (1 : Matrix ι ι ℝ) 1 = Fintype.card ι :=
  rightLim_tristramLevineSignature_one_matrix
end NearOne

/-! ### 3. Punctured-neighborhood jump bounds, parity, and block additivity -/
section PuncturedBounds
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ} {ω : Circle}

/-- **Clockwise limit deviation bound**: `|σ_ω⁻(V) - σ_ω(V)| ≤ η_ω(V)` at isolated singularities. -/
theorem abs_tristramLevineLeftLim_sub_le_nullity
    (hdet : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0) :
    |tristramLevineLeftLim V ω - tristramLevineSignature V ω| ≤ tristramLevineNullity V ω := by
  have hcont : Continuous fun t : ℝ ↦ ((ω * Circle.exp t : Circle) : ℂ) := by fun_prop
  obtain ⟨t, ht_eq, ht_le⟩ := ((eventually_tristramLevineSignature_mul_exp_eq_leftLim hdet).and
    (((hcont.tendsto' 0 (ω : ℂ) (by simp)).eventually
      (eventually_abs_tristramLevineSignature_sub_le_nullity V (ω : ℂ))).filter_mono
      nhdsWithin_le_nhds)).exists
  rw [tristramLevineLeftLim_def, ← ht_eq]; exact ht_le

/-- **Counterclockwise limit deviation bound**: `|σ_ω⁺(V) - σ_ω(V)| ≤ η_ω(V)`. -/
theorem abs_tristramLevineRightLim_sub_le_nullity
    (hdet : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0) :
    |tristramLevineRightLim V ω - tristramLevineSignature V ω| ≤ tristramLevineNullity V ω := by
  have hcont : Continuous fun t : ℝ ↦ ((ω * Circle.exp t : Circle) : ℂ) := by fun_prop
  obtain ⟨t, ht_eq, ht_le⟩ :=
    ((eventually_tristramLevineSignature_mul_exp_eq_rightLim hdet).and
      (((hcont.tendsto' 0 (ω : ℂ) (by simp)).eventually
        (eventually_abs_tristramLevineSignature_sub_le_nullity V (ω : ℂ))).filter_mono
        nhdsWithin_le_nhds)).exists
  rw [tristramLevineRightLim_def, ← ht_eq]; exact ht_le

/-- Under punctured-neighborhood nonsingularity at `ω`, `σ_ω⁻(V) ≡ |ι| (mod 2)`. -/
theorem tristramLevineLeftLim_modEq_two
    (hdet : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0) :
    tristramLevineLeftLim V ω ≡ (Fintype.card ι : ℤ) [ZMOD 2] := by
  obtain ⟨t, ht_eq, ht_det⟩ :=
    ((eventually_tristramLevineSignature_mul_exp_eq_leftLim hdet).and
      (((Circle.tendsto_mul_exp_nhdsNE ω).eventually hdet).filter_mono (nhdsLT_le_nhdsNE 0))).exists
  have h0 : tristramLevineNullity V ↑(ω * Circle.exp t) = 0 :=
    (Matrix.nullity_eq_zero_iff_det_ne_zero _).mpr ht_det
  have hm := tristramLevineSignature_add_nullity_modEq_two V ↑(ω * Circle.exp t)
  rw [tristramLevineLeftLim_def, ← ht_eq]; rwa [h0, Nat.cast_zero, add_zero] at hm

/-- Under punctured-neighborhood nonsingularity at `ω`, `σ_ω⁺(V) ≡ |ι| (mod 2)`. -/
theorem tristramLevineRightLim_modEq_two
    (hdet : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0) :
    tristramLevineRightLim V ω ≡ (Fintype.card ι : ℤ) [ZMOD 2] := by
  obtain ⟨t, ht_eq, ht_det⟩ :=
    ((eventually_tristramLevineSignature_mul_exp_eq_rightLim hdet).and
      (((Circle.tendsto_mul_exp_nhdsNE ω).eventually hdet).filter_mono (nhdsGT_le_nhdsNE 0))).exists
  have h0 : tristramLevineNullity V ↑(ω * Circle.exp t) = 0 :=
    (Matrix.nullity_eq_zero_iff_det_ne_zero _).mpr ht_det
  have hm := tristramLevineSignature_add_nullity_modEq_two V ↑(ω * Circle.exp t)
  rw [tristramLevineRightLim_def, ← ht_eq]; rwa [h0, Nat.cast_zero, add_zero] at hm

/-- **Evenness of the Tristram--Levine signature jump** under punctured nonsingularity at `ω`. -/
theorem even_tristramLevineJump (hdet : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0) :
    Even (tristramLevineJump V ω) :=
  let ⟨k, hk⟩ := Int.modEq_iff_dvd.mp
    ((tristramLevineLeftLim_modEq_two hdet).trans (tristramLevineRightLim_modEq_two hdet).symm)
  ⟨k, by rw [tristramLevineJump_def, hk]; ring⟩

/-- **Jump--nullity bound**: under punctured nonsingularity at `ω`, `|j_ω(V)| ≤ 2 * η_ω(V)`. -/
theorem abs_tristramLevineJump_le_two_mul_nullity
    (hdet : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0) :
    |tristramLevineJump V ω| ≤ 2 * (tristramLevineNullity V ω : ℤ) := by
  have hL := abs_tristramLevineLeftLim_sub_le_nullity hdet
  have hR := abs_tristramLevineRightLim_sub_le_nullity hdet
  have heq : tristramLevineJump V ω = (tristramLevineRightLim V ω - tristramLevineSignature V ω) -
      (tristramLevineLeftLim V ω - tristramLevineSignature V ω) := by
    rw [tristramLevineJump_def]; ring
  rw [heq]
  linarith [abs_sub (tristramLevineRightLim V ω - tristramLevineSignature V ω)
    (tristramLevineLeftLim V ω - tristramLevineSignature V ω)]

/-- Half-jump bound in `ℕ`: `(tristramLevineJump V ω).natAbs / 2 ≤ tristramLevineNullity V ω`. -/
theorem natAbs_tristramLevineJump_div_two_le_nullity
    (hdet : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0) :
    (tristramLevineJump V ω).natAbs / 2 ≤ tristramLevineNullity V ω := by
  have := abs_tristramLevineJump_le_two_mul_nullity hdet
  have := Int.natCast_natAbs (tristramLevineJump V ω); omega

/-- **Averaged signature deviation bound**: `|σ_ω^avg(V) - σ_ω(V)| ≤ η_ω(V)` in `ℚ`. -/
theorem abs_averagedTristramLevineSignature_sub_le_nullity
    (hdet : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0) :
    |averagedTristramLevineSignature V ω - tristramLevineSignature V ω| ≤
      (tristramLevineNullity V ω : ℚ) := by
  have hL : |(tristramLevineLeftLim V ω : ℚ) - tristramLevineSignature V ω| ≤
      tristramLevineNullity V ω := by exact_mod_cast abs_tristramLevineLeftLim_sub_le_nullity hdet
  have hR : |(tristramLevineRightLim V ω : ℚ) - tristramLevineSignature V ω| ≤
      tristramLevineNullity V ω := by exact_mod_cast abs_tristramLevineRightLim_sub_le_nullity hdet
  rw [show averagedTristramLevineSignature V ω - tristramLevineSignature V ω =
      (((tristramLevineLeftLim V ω : ℚ) - tristramLevineSignature V ω) +
        ((tristramLevineRightLim V ω : ℚ) - tristramLevineSignature V ω)) / 2 by
      rw [averagedTristramLevineSignature_eq_half_add]; ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
  linarith [abs_add_le ((tristramLevineLeftLim V ω : ℚ) - tristramLevineSignature V ω)
    ((tristramLevineRightLim V ω : ℚ) - tristramLevineSignature V ω)]

/-- When `alexander V ≠ 0`, `|σ_ω⁻(V) - σ_ω(V)| ≤ η_ω(V)` everywhere on `Circle`. -/
theorem abs_tristramLevineLeftLim_sub_le_nullity_of_alexander_ne_zero
    (hΔ : alexander V ≠ 0) (ω : Circle) :
    |tristramLevineLeftLim V ω - tristramLevineSignature V ω| ≤ (tristramLevineNullity V ω : ℤ) :=
  abs_tristramLevineLeftLim_sub_le_nullity (eventually_det_tristramLevineForm_ne_zero hΔ ω)

/-- When `alexander V ≠ 0`, `|σ_ω⁺(V) - σ_ω(V)| ≤ η_ω(V)` everywhere on `Circle`. -/
theorem abs_tristramLevineRightLim_sub_le_nullity_of_alexander_ne_zero
    (hΔ : alexander V ≠ 0) (ω : Circle) :
    |tristramLevineRightLim V ω - tristramLevineSignature V ω| ≤ (tristramLevineNullity V ω : ℤ) :=
  abs_tristramLevineRightLim_sub_le_nullity (eventually_det_tristramLevineForm_ne_zero hΔ ω)

/-- When `alexander V ≠ 0`, `Even (tristramLevineJump V ω)` everywhere on `Circle`. -/
theorem even_tristramLevineJump_of_alexander_ne_zero (hΔ : alexander V ≠ 0) (ω : Circle) :
    Even (tristramLevineJump V ω) :=
  even_tristramLevineJump (eventually_det_tristramLevineForm_ne_zero hΔ ω)

/-- When `alexander V ≠ 0`, `|j_ω(V)| ≤ 2 * η_ω(V)` everywhere on `Circle`. -/
theorem abs_tristramLevineJump_le_two_mul_nullity_of_alexander_ne_zero
    (hΔ : alexander V ≠ 0) (ω : Circle) :
    |tristramLevineJump V ω| ≤ 2 * (tristramLevineNullity V ω : ℤ) :=
  abs_tristramLevineJump_le_two_mul_nullity (eventually_det_tristramLevineForm_ne_zero hΔ ω)

/-- When `alexander V ≠ 0`, `|σ_ω^avg(V) - σ_ω(V)| ≤ η_ω(V)` everywhere on `Circle`. -/
theorem abs_averagedTristramLevineSignature_sub_le_nullity_of_alexander_ne_zero
    (hΔ : alexander V ≠ 0) (ω : Circle) :
    |averagedTristramLevineSignature V ω - tristramLevineSignature V ω| ≤
      (tristramLevineNullity V ω : ℚ) :=
  abs_averagedTristramLevineSignature_sub_le_nullity
    (eventually_det_tristramLevineForm_ne_zero hΔ ω)

/-- **Block additivity of `tristramLevineLeftLim`** under isolated singularities at `ω`. -/
theorem tristramLevineLeftLim_fromBlocks_zero [Fintype κ] [DecidableEq κ] {W : Matrix κ κ ℝ}
    (hV : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0)
    (hW : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm W z).det ≠ 0) :
    tristramLevineLeftLim (fromBlocks V 0 0 W) ω =
      tristramLevineLeftLim V ω + tristramLevineLeftLim W ω :=
  tristramLevineLeftLim_eq_of_eventually <|
    ((eventually_tristramLevineSignature_mul_exp_eq_leftLim hV).and
      (eventually_tristramLevineSignature_mul_exp_eq_leftLim hW)).mono fun _ h ↦ by
      rw [tristramLevineSignature_fromBlocks_zero, h.1, h.2,
        ← tristramLevineLeftLim_def, ← tristramLevineLeftLim_def]

/-- **Block additivity of `tristramLevineRightLim`** under isolated singularities at `ω`. -/
theorem tristramLevineRightLim_fromBlocks_zero [Fintype κ] [DecidableEq κ] {W : Matrix κ κ ℝ}
    (hV : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0)
    (hW : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm W z).det ≠ 0) :
    tristramLevineRightLim (fromBlocks V 0 0 W) ω =
      tristramLevineRightLim V ω + tristramLevineRightLim W ω :=
  tristramLevineRightLim_eq_of_eventually <|
    ((eventually_tristramLevineSignature_mul_exp_eq_rightLim hV).and
      (eventually_tristramLevineSignature_mul_exp_eq_rightLim hW)).mono fun _ h ↦ by
      rw [tristramLevineSignature_fromBlocks_zero, h.1, h.2,
        ← tristramLevineRightLim_def, ← tristramLevineRightLim_def]

/-- **Block additivity of `tristramLevineJump`** under isolated singularities at `ω`. -/
theorem tristramLevineJump_fromBlocks_zero [Fintype κ] [DecidableEq κ] {W : Matrix κ κ ℝ}
    (hV : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm V z).det ≠ 0)
    (hW : ∀ᶠ z : Circle in 𝓝[≠] ω, (tristramLevineForm W z).det ≠ 0) :
    tristramLevineJump (fromBlocks V 0 0 W) ω =
      tristramLevineJump V ω + tristramLevineJump W ω := by
  simp only [tristramLevineJump_def, tristramLevineRightLim_fromBlocks_zero hV hW,
    tristramLevineLeftLim_fromBlocks_zero hV hW]; ring
end PuncturedBounds

/-! ### 4. Metabolic vanishing and algebraic concordance invariance -/
section MetabolicAndConcordance

private lemma eventually_tristramLevineSignature_eq_zero_of_metabolic {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : IsMetabolicSeifertMatrix V)
    (hΔ : alexander V ≠ 0) (ω : Circle) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, tristramLevineSignature V ↑(ω * Circle.exp t) = 0 := by
  obtain ⟨g, e, P, hP, hzero⟩ := (isMetabolicSeifertMatrix_iff V).mp hV
  have hdet := eventually_det_tristramLevineForm_ne_zero
    (V := V.submatrix e.symm e.symm) (by rwa [Matrix.alexander_submatrix_equiv_self]) ω
  filter_upwards [(Circle.tendsto_mul_exp_nhdsNE ω).eventually hdet] with t ht
  rw [← tristramLevineSignature_submatrix_equiv_self e V]
  exact tristramLevineSignature_eq_zero_of_congr_zero_block_of_det_ne_zero _ P hP hzero _ ht

/-- For a real metabolic `V` with `alexander V ≠ 0`, `tristramLevineLeftLim` vanishes. -/
theorem IsMetabolicSeifertMatrix.tristramLevineLeftLim_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : IsMetabolicSeifertMatrix V) (hΔ : alexander V ≠ 0)
    (ω : Circle) : tristramLevineLeftLim V ω = 0 :=
  tristramLevineLeftLim_eq_of_eventually <|
    (eventually_tristramLevineSignature_eq_zero_of_metabolic hV hΔ ω).filter_mono
      (nhdsLT_le_nhdsNE 0)

/-- For a real metabolic `V` with `alexander V ≠ 0`, `tristramLevineRightLim` vanishes. -/
theorem IsMetabolicSeifertMatrix.tristramLevineRightLim_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : IsMetabolicSeifertMatrix V) (hΔ : alexander V ≠ 0)
    (ω : Circle) : tristramLevineRightLim V ω = 0 := by
  simpa using hV.tristramLevineLeftLim_eq_zero hΔ ω⁻¹

/-- **Metabolic vanishing of signature jumps** when `alexander V ≠ 0`. -/
theorem IsMetabolicSeifertMatrix.tristramLevineJump_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : IsMetabolicSeifertMatrix V) (hΔ : alexander V ≠ 0)
    (ω : Circle) : tristramLevineJump V ω = 0 := by
  simp [tristramLevineJump_def, hV.tristramLevineRightLim_eq_zero hΔ,
    hV.tristramLevineLeftLim_eq_zero hΔ]

private lemma IsMetabolicSeifertMatrix.tristramLevineLeftLim_map_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V) (hΔ : alexander V ≠ 0)
    (ω : Circle) : tristramLevineLeftLim (V.map ((↑) : ℤ → ℝ)) ω = 0 :=
  (hV.map (Int.castRingHom ℝ)).tristramLevineLeftLim_eq_zero
    ((alexander_map_castRingHom_eq_zero_iff V).not.mpr hΔ) ω

namespace IntegralSquareMatrix
/-- For an algebraically slice `X` with `alexander X.2 ≠ 0`, `tristramLevineLeftLim` vanishes. -/
theorem IsAlgebraicallySlice.tristramLevineLeftLim_eq_zero {X : IntegralSquareMatrix}
    (hX : IsAlgebraicallySlice X) (hΔ : alexander X.2 ≠ 0) (ω : Circle) :
    tristramLevineLeftLim (X.2.map ((↑) : ℤ → ℝ)) ω = 0 := by
  obtain ⟨Y, hXY, hY⟩ := (isAlgebraicallySlice_iff X).mp hX
  rw [hXY.tristramLevineLeftLim_eq]
  exact hY.tristramLevineLeftLim_map_eq_zero (hXY.alexander_eq ▸ hΔ) ω

/-- For an algebraically slice `X` with `alexander X.2 ≠ 0`, `tristramLevineRightLim` vanishes. -/
theorem IsAlgebraicallySlice.tristramLevineRightLim_eq_zero {X : IntegralSquareMatrix}
    (hX : IsAlgebraicallySlice X) (hΔ : alexander X.2 ≠ 0) (ω : Circle) :
    tristramLevineRightLim (X.2.map ((↑) : ℤ → ℝ)) ω = 0 := by
  simpa using hX.tristramLevineLeftLim_eq_zero hΔ ω⁻¹

/-- **Slice vanishing of signature jumps** when `alexander X.2 ≠ 0`. -/
theorem IsAlgebraicallySlice.tristramLevineJump_eq_zero {X : IntegralSquareMatrix}
    (hX : IsAlgebraicallySlice X) (hΔ : alexander X.2 ≠ 0) (ω : Circle) :
    tristramLevineJump (X.2.map ((↑) : ℤ → ℝ)) ω = 0 := by
  simp [tristramLevineJump_def, hX.tristramLevineRightLim_eq_zero hΔ,
    hX.tristramLevineLeftLim_eq_zero hΔ]

/-- Unconditional slice vanishing of `tristramLevineJump` when `(X.2 - X.2ᵀ).det ≠ 0`. -/
theorem IsAlgebraicallySlice.tristramLevineJump_eq_zero_of_det_ne_zero {X : IntegralSquareMatrix}
    (hX : IsAlgebraicallySlice X) (hdet : (X.2 - X.2ᵀ).det ≠ 0) (ω : Circle) :
    tristramLevineJump (X.2.map ((↑) : ℤ → ℝ)) ω = 0 :=
  hX.tristramLevineJump_eq_zero
    (fun h0 ↦ hdet (by rw [← eval₂_one_alexander X.2, h0, map_zero])) ω

/-- **Algebraic concordance invariance of `tristramLevineLeftLim`** when `Δ ≠ 0`. -/
theorem AlgebraicallyConcordant.tristramLevineLeftLim_eq {X Y : IntegralSquareMatrix}
    (hXY : AlgebraicallyConcordant X Y) (hΔX : alexander X.2 ≠ 0) (hΔY : alexander Y.2 ≠ 0)
    (ω : Circle) : tristramLevineLeftLim (X.2.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineLeftLim (Y.2.map ((↑) : ℤ → ℝ)) ω := by
  have hΔsum : alexander (X.orthogonalSum Y.neg).2 ≠ 0 :=
    alexander_orthogonalSum_ne_zero hΔX (mt (alexander_neg_eq_zero_iff Y).mp hΔY)
  have hzero := ((algebraicallyConcordant_iff X Y).mp hXY).tristramLevineLeftLim_eq_zero hΔsum ω
  rw [map_orthogonalSum_intCast, map_neg_intCast] at hzero
  have hzero' : tristramLevineLeftLim
      ((fromBlocks (X.2.map ((↑) : ℤ → ℝ)) 0 0 (-(Y.2.map ((↑) : ℤ → ℝ)))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) ω = 0 := hzero
  rw [tristramLevineLeftLim_submatrix_equiv_self,
    tristramLevineLeftLim_fromBlocks_zero
      (eventually_det_tristramLevineForm_ne_zero
        (mt (alexander_map_intCast_eq_zero_iff X.2).mp hΔX) ω)
      ((eventually_det_tristramLevineForm_ne_zero
        (mt (alexander_map_intCast_eq_zero_iff Y.2).mp hΔY) ω).mono fun _ ↦
        (det_tristramLevineForm_neg_ne_zero_iff _ _).mpr),
    tristramLevineLeftLim_neg] at hzero'
  omega

/-- **Algebraic concordance invariance of `tristramLevineRightLim`** when `Δ ≠ 0`. -/
theorem AlgebraicallyConcordant.tristramLevineRightLim_eq {X Y : IntegralSquareMatrix}
    (hXY : AlgebraicallyConcordant X Y) (hΔX : alexander X.2 ≠ 0) (hΔY : alexander Y.2 ≠ 0)
    (ω : Circle) : tristramLevineRightLim (X.2.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineRightLim (Y.2.map ((↑) : ℤ → ℝ)) ω := by
  simpa using hXY.tristramLevineLeftLim_eq hΔX hΔY ω⁻¹

/-- **Algebraic concordance invariance of `tristramLevineJump`** when `Δ ≠ 0`. -/
theorem AlgebraicallyConcordant.tristramLevineJump_eq {X Y : IntegralSquareMatrix}
    (hXY : AlgebraicallyConcordant X Y) (hΔX : alexander X.2 ≠ 0) (hΔY : alexander Y.2 ≠ 0)
    (ω : Circle) : tristramLevineJump (X.2.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineJump (Y.2.map ((↑) : ℤ → ℝ)) ω := by
  rw [tristramLevineJump_def, hXY.tristramLevineRightLim_eq hΔX hΔY,
    hXY.tristramLevineLeftLim_eq hΔX hΔY, tristramLevineJump_def]
end IntegralSquareMatrix
end MetabolicAndConcordance

/-! ### 5. Prime-power nullity and jump bridges -/
section PrimePowerBridges
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Tristram's prime-power nullity vanishing**: if `p` is prime and `¬ ((p : ℤ) ∣ (V - Vᵀ).det)`,
then `tristramLevineNullity (V.map (↑)) ω = 0` at every `p ^ m`-th root of unity `ω ≠ 1`. -/
theorem tristramLevineNullity_eq_zero_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ} {p : ℕ}
    (hp : p.Prime) (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det)) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) (hne : ω ≠ 1) :
    tristramLevineNullity (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) = 0 := by
  rw [tristramLevineNullity_def, Matrix.nullity_eq_zero_iff_det_ne_zero]
  exact det_tristramLevineForm_ne_zero_of_pow_prime_pow_eq_one hp hdet hω hne

/-- Under `IsUnit (V - Vᵀ).det`, `tristramLevineNullity` vanishes at prime-power roots `ω ≠ 1`. -/
theorem tristramLevineNullity_eq_zero_of_isUnit_det_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ}
    (hdet : IsUnit (V - Vᵀ).det) {p : ℕ} (hp : p.Prime) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) (hne : ω ≠ 1) :
    tristramLevineNullity (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) = 0 :=
  tristramLevineNullity_eq_zero_of_pow_prime_pow_eq_one hp
    (mt (isUnit_of_dvd_unit · hdet) (Nat.prime_iff_prime_int.mp hp).not_isUnit) hω hne

/-- **Tristram's prime-power jump vanishing**: if `p` is prime and `¬ ((p : ℤ) ∣ (V - Vᵀ).det)`,
then `tristramLevineJump (V.map (↑)) ω = 0` at every `p ^ m`-th root of unity (including `1`). -/
theorem tristramLevineJump_eq_zero_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ} {p : ℕ}
    (hp : p.Prime) (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det)) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) : tristramLevineJump (V.map ((↑) : ℤ → ℝ)) ω = 0 := by
  rw [tristramLevineJump_def, tristramLevineRightLim_def, tristramLevineLeftLim_def,
    rightLim_tristramLevineSignature_eq_of_pow_prime_pow_eq_one hp hdet hω,
    leftLim_tristramLevineSignature_eq_of_pow_prime_pow_eq_one hp hdet hω, sub_self]

/-- Under `IsUnit (V - Vᵀ).det`, `tristramLevineJump` vanishes at all prime-power roots. -/
theorem tristramLevineJump_eq_zero_of_isUnit_det_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ}
    (hdet : IsUnit (V - Vᵀ).det) {p : ℕ} (hp : p.Prime) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) : tristramLevineJump (V.map ((↑) : ℤ → ℝ)) ω = 0 :=
  tristramLevineJump_eq_zero_of_pow_prime_pow_eq_one hp
    (mt (isUnit_of_dvd_unit · hdet) (Nat.prime_iff_prime_int.mp hp).not_isUnit) hω

/-- **`p`-divisible determinant nullity witness**: at `ζ₃ = Circle.exp (2 * Real.pi / 3)`,
`threeDivisibleSeifertMatrix` (`det(V - Vᵀ) = 9`) has `tristramLevineNullity = 1`. -/
theorem tristramLevineNullity_threeDivisibleSeifertMatrix_exp_two_pi_div_three :
    tristramLevineNullity (threeDivisibleSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (2 * Real.pi / 3)) = 1 := by
  let A := tristramLevineForm (threeDivisibleSeifertMatrix.map ((↑) : ℤ → ℝ))
    (Circle.exp (2 * Real.pi / 3) : ℂ)
  have hpos : 0 < A.nullity := (A.nullity_pos_iff_det_eq_zero).mpr
    det_tristramLevineForm_threeDivisibleSeifertMatrix_exp_two_pi_div_three
  have hne0 : A ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    simp only [A, tristramLevineForm_apply, map_threeDivisibleSeifertMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Complex.ofReal_one, mul_one, Matrix.zero_apply] at h00
    exact (by norm_num : (3 : ℂ) ≠ 0)
      (by linear_combination h00 + Circle.exp_two_pi_div_three_add_conj)
  have hlt : A.nullity < 2 := by
    by_contra hge; have hsum := A.rank_add_nullity; rw [Fintype.card_fin] at hsum
    have hker : LinearMap.ker A.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [← Matrix.nullity_def]; simp; omega)
    exact hne0 (Matrix.ext fun i j ↦ by
      simpa using congrFun (DFunLike.congr_fun (LinearMap.ker_eq_top.mp hker) (Pi.single j 1)) i)
  change A.nullity = 1; omega
end PrimePowerBridges

/-! ### 6. Complete unit-circle profile of the trefoil Seifert matrix -/
section TrefoilProfile
/-- **Exact Tristram--Levine signature formula for `trefoilSeifertMatrix` on `Circle`**. -/
theorem tristramLevineSignature_trefoilSeifertMatrix (ω : Circle) :
    tristramLevineSignature (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) ω =
      if 1 / 2 < (ω : ℂ).re then 0 else if (ω : ℂ).re = 1 / 2 then -1 else -2 := by
  set V := trefoilSeifertMatrix.map ((↑) : ℤ → ℝ); set z : ℂ := (ω : ℂ)
  by_cases hω1 : ω = 1
  · subst hω1; simp [z, tristramLevineSignature_one]; norm_num
  · have hz1 : z ≠ 1 := fun h ↦ hω1 (Circle.ext h)
    have hlt1 : z.re < 1 := by
      linarith [Complex.norm_sub_one_sq_eq_of_norm_eq_one ω.norm_coe,
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))]
    have ha_neg : -2 * (1 - z.re) < 0 := by linarith
    have ha_ne : 1 - (z.re : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt1.ne')
    let c : ℂ := (1 - conj z) / (2 * (1 - (z.re : ℂ)))
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![c, 1]]
    have hP : IsUnit P.det := by simp [P, Matrix.det_fin_two]
    let d : Fin 2 → ℝ := ![-2 * (1 - z.re), 2 * z.re - 1]
    have hadd : z + conj z = 2 * (z.re : ℂ) := by simpa using Complex.add_conj z
    have hmul : conj z * z = 1 := by simpa [z] using RCLike.conj_mul (ω : ℂ)
    have hcong : P * tristramLevineForm V z * Pᴴ = (Matrix.diagonal d).map ((↑) : ℝ → ℂ) := by
      have hV : V = Matrix.of ![![-1, 1], ![0, -1]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [V]
      have hH : tristramLevineForm V z = Matrix.of ![![-(2 * (1 - (z.re : ℂ))), 1 - z],
          ![1 - conj z, -(2 * (1 - (z.re : ℂ)))]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [hV, tristramLevineForm_apply] <;> linear_combination hadd
      rw [hH]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, d, c, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          RCLike.star_def, map_ofNat] <;> field_simp [ha_ne] <;>
        first | linear_combination -hadd + hmul | ring
    rw [tristramLevineSignature_def,
      (isHermitian_tristramLevineForm V z).signature_eq_of_congr_diagonal hP hcong,
      Fin.sum_univ_two]
    change (if 0 < -2 * (1 - z.re) then (1 : ℤ) else if -2 * (1 - z.re) < 0 then -1 else 0) +
      (if 0 < 2 * z.re - 1 then 1 else if 2 * z.re - 1 < 0 then -1 else 0) = _
    rcases lt_trichotomy (1 / 2 : ℝ) z.re with hgt | heq | hlt
    · split_ifs <;> linarith
    · rw [show 2 * z.re - 1 = 0 by linarith, ← heq]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le),
        ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)]; split_ifs <;> linarith

/-- **Exact Tristram--Levine nullity formula for `trefoilSeifertMatrix` on `Circle`**. -/
theorem tristramLevineNullity_trefoilSeifertMatrix (ω : Circle) :
    tristramLevineNullity (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) ω =
      if (ω : ℂ) = 1 then 2 else if (ω : ℂ).re = 1 / 2 then 1 else 0 := by
  by_cases hω1 : ω = 1
  · subst hω1; simp only [Circle.coe_one, ↓reduceIte, tristramLevineNullity_one, Fintype.card_fin]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Circle.coe_eq_one.mp h) hω1]
    by_cases hre : (ω : ℂ).re = 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hre h]
      have hpos : 0 < tristramLevineNullity (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) ω :=
        (Matrix.nullity_pos_iff_det_eq_zero _).mpr <| by_contra fun hne ↦
          (det_tristramLevineForm_trefoilSeifertMatrix_ne_zero_iff ω hω1).mp hne hre
      have hbnd := abs_tristramLevineSignature_add_nullity_le_card
        (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) (ω : ℂ)
      have hsig : tristramLevineSignature (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) ω = -1 := by
        rw [tristramLevineSignature_trefoilSeifertMatrix, hre]; norm_num
      rw [hsig, Fintype.card_fin] at hbnd
      have hbnd' : (tristramLevineNullity (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) ω : ℤ) ≤ 1 := by
        linarith [show |(-1 : ℤ)| = 1 by norm_num, show ((2 : ℕ) : ℤ) = 2 by norm_num]
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hre, tristramLevineNullity_def,
        Matrix.nullity_eq_zero_iff_det_ne_zero]
      exact (det_tristramLevineForm_trefoilSeifertMatrix_ne_zero_iff ω hω1).mpr hre

/-- On `Circle`, `(ω : ℂ).re = 1 / 2` iff `ω = Circle.exp (±(Real.pi / 3))`. -/
private theorem circle_re_eq_half_iff (ω : Circle) :
    (ω : ℂ).re = 1 / 2 ↔ ω = Circle.exp (Real.pi / 3) ∨ ω = Circle.exp (-(Real.pi / 3)) := by
  rw [← Real.cos_pi_div_three, Circle.exp_neg]
  exact Circle.re_eq_cos_iff (by positivity) (by linarith [Real.pi_pos]) ω

/-- At `ω₊ = Circle.exp (Real.pi / 3)`, `trefoilSeifertMatrix` has `tristramLevineNullity = 1`. -/
theorem tristramLevineNullity_trefoilSeifertMatrix_exp_pi_div_three :
    tristramLevineNullity (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (Real.pi / 3)) = 1 := by
  rw [tristramLevineNullity_trefoilSeifertMatrix,
    ite_eq_right_iff.mpr fun h ↦ absurd (Circle.coe_eq_one.mp h) exp_pi_div_three_ne_one,
    Circle.re_exp_pi_div_three]; norm_num

/-- Clockwise limit at `ω₊ = Circle.exp (Real.pi / 3)` for the trefoil is `0`. -/
theorem tristramLevineLeftLim_trefoilSeifertMatrix_exp_pi_div_three :
    tristramLevineLeftLim (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (Real.pi / 3)) = 0 := by
  refine tristramLevineLeftLim_eq_of_eventually ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -(Real.pi / 3) < 0)] with t ht
  rw [← Circle.exp_add, tristramLevineSignature_trefoilSeifertMatrix]
  have hcos : 1 / 2 < (Circle.exp (Real.pi / 3 + t) : ℂ).re := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [ht.1])
      (by linarith [Real.pi_pos]) (by linarith [ht.2])
  exact ite_eq_left_iff.mpr fun h ↦ absurd hcos h

/-- Counterclockwise limit at `ω₊ = Circle.exp (Real.pi / 3)` for the trefoil is `-2`. -/
theorem tristramLevineRightLim_trefoilSeifertMatrix_exp_pi_div_three :
    tristramLevineRightLim (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (Real.pi / 3)) = -2 := by
  refine tristramLevineRightLim_eq_of_eventually ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 3)] with t ht
  rw [← Circle.exp_add, tristramLevineSignature_trefoilSeifertMatrix]
  have hcos : (Circle.exp (Real.pi / 3 + t) : ℂ).re < 1 / 2 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [ht.2, Real.pi_pos]) (by linarith [ht.1])
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hcos.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hcos)]

/-- **Jump at `ω₊ = Circle.exp (Real.pi / 3)` for the trefoil**: `j_{ω₊}(V_{3₁}) = -2`. -/
theorem tristramLevineJump_trefoilSeifertMatrix_exp_pi_div_three :
    tristramLevineJump (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (Real.pi / 3)) = -2 := by
  rw [tristramLevineJump_def, tristramLevineRightLim_trefoilSeifertMatrix_exp_pi_div_three,
    tristramLevineLeftLim_trefoilSeifertMatrix_exp_pi_div_three]; norm_num

/-- Averaged signature at `ω₊ = Circle.exp (Real.pi / 3)` for the trefoil is `-1`. -/
theorem averagedTristramLevineSignature_trefoilSeifertMatrix_exp_pi_div_three :
    averagedTristramLevineSignature (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (Real.pi / 3)) = -1 := by
  rw [averagedTristramLevineSignature_eq_half_add,
    tristramLevineLeftLim_trefoilSeifertMatrix_exp_pi_div_three,
    tristramLevineRightLim_trefoilSeifertMatrix_exp_pi_div_three]; norm_num

/-- At `ω₋ = Circle.exp (-(Real.pi / 3))`, `tristramLevineNullity = 1`. -/
theorem tristramLevineNullity_trefoilSeifertMatrix_exp_neg_pi_div_three :
    tristramLevineNullity (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (-(Real.pi / 3))) = 1 := by
  rw [Circle.exp_neg, Circle.coe_inv_eq_conj, tristramLevineNullity_conj,
    tristramLevineNullity_trefoilSeifertMatrix_exp_pi_div_three]

/-- Clockwise limit at `ω₋ = Circle.exp (-(Real.pi / 3))` for the trefoil is `-2`. -/
theorem tristramLevineLeftLim_trefoilSeifertMatrix_exp_neg_pi_div_three :
    tristramLevineLeftLim (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (-(Real.pi / 3))) = -2 := by
  rw [Circle.exp_neg, tristramLevineLeftLim_inv,
    tristramLevineRightLim_trefoilSeifertMatrix_exp_pi_div_three]

/-- Counterclockwise limit at `ω₋ = Circle.exp (-(Real.pi / 3))` for the trefoil is `0`. -/
theorem tristramLevineRightLim_trefoilSeifertMatrix_exp_neg_pi_div_three :
    tristramLevineRightLim (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (-(Real.pi / 3))) = 0 := by
  rw [Circle.exp_neg, tristramLevineRightLim_inv,
    tristramLevineLeftLim_trefoilSeifertMatrix_exp_pi_div_three]

/-- **Jump at `ω₋ = Circle.exp (-(Real.pi / 3))` for the trefoil**: `j_{ω₋}(V_{3₁}) = 2`. -/
theorem tristramLevineJump_trefoilSeifertMatrix_exp_neg_pi_div_three :
    tristramLevineJump (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (-(Real.pi / 3))) = 2 := by
  rw [Circle.exp_neg, tristramLevineJump_inv,
    tristramLevineJump_trefoilSeifertMatrix_exp_pi_div_three]; norm_num

/-- Averaged signature at `ω₋ = Circle.exp (-(Real.pi / 3))` for the trefoil is `-1`. -/
theorem averagedTristramLevineSignature_trefoilSeifertMatrix_exp_neg_pi_div_three :
    averagedTristramLevineSignature (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (-(Real.pi / 3))) = -1 := by
  rw [Circle.exp_neg, averagedTristramLevineSignature_inv,
    averagedTristramLevineSignature_trefoilSeifertMatrix_exp_pi_div_three]

/-- Away from `Circle.exp (±(Real.pi / 3))`, the trefoil signature jump vanishes on `Circle`. -/
theorem tristramLevineJump_trefoilSeifertMatrix_eq_zero_of_ne {ω : Circle}
    (hpos : ω ≠ Circle.exp (Real.pi / 3)) (hneg : ω ≠ Circle.exp (-(Real.pi / 3))) :
    tristramLevineJump (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) ω = 0 := by
  rcases eq_or_ne ω 1 with rfl | hω1
  · exact tristramLevineJump_one _
  · exact tristramLevineJump_eq_zero_of_det_ne_zero
      ((det_tristramLevineForm_trefoilSeifertMatrix_ne_zero_iff ω hω1).mpr
        fun h ↦ ((circle_re_eq_half_iff ω).mp h).elim hpos hneg)

/-- **Global agreement of averaged and unaveraged signatures for the trefoil** on `Circle`. -/
theorem averagedTristramLevineSignature_trefoilSeifertMatrix (ω : Circle) :
    averagedTristramLevineSignature (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineSignature (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) ω := by
  rcases eq_or_ne ω 1 with rfl | hω1
  · exact averagedTristramLevineSignature_eq_of_isUnit_det_of_pow_prime_pow_eq_one
      (by rw [det_sub_transpose_trefoilSeifertMatrix]; exact isUnit_one) Nat.prime_two
      (m := 0) (by simp)
  · by_cases hre : (ω : ℂ).re = 1 / 2
    · rw [tristramLevineSignature_trefoilSeifertMatrix, hre]
      rcases (circle_re_eq_half_iff ω).mp hre with rfl | rfl
      · rw [averagedTristramLevineSignature_trefoilSeifertMatrix_exp_pi_div_three]; norm_num
      · rw [averagedTristramLevineSignature_trefoilSeifertMatrix_exp_neg_pi_div_three]; norm_num
    · exact averagedTristramLevineSignature_eq_of_det_ne_zero
        ((det_tristramLevineForm_trefoilSeifertMatrix_ne_zero_iff ω hω1).mpr hre)
end TrefoilProfile
end TauCeti.KnotTheory
