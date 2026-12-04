/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mirabolic Eisenstein Residue Pairing, Cuspidal Projection Vanishing, and Schur Orthogonality

Analytic and Hilbert-space foundations for the residue criterion at `s = 1` of global
Rankin–Selberg convolutions `L(s, π₁ × π₂ contragredient)` following H. Jacquet and J. A. Shalika
(1981), *On Euler products and the classification of automorphic representations I & II*, §4, and
H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika (1983), *Rankin-Selberg convolutions*,
§1–§5:

1. **Equal-rank (`m = n`) Rankin–Selberg residue pairing**: Over an arbitrary measure space
   `(X, μ)`, we define `rankinSelbergEqualIntegral` and the Petersson `L²`-pairing
   `peterssonPairing`, prove Cauchy–Schwarz `L²` integrability (`integrable_mul_star_of_memLp`),
   establish the Lebesgue dominated residue limit `(s - 1) I(s) → κ * ⟨φ₁, φ₂⟩_μ` at `s = 1`
   (`tendsto_sub_one_mul_rankinSelbergEqualIntegral`), and deduce the exact simple-pole criterion
   `meromorphicOrderAt ... 1 = -1` when `κ ≠ 0` and `⟨φ₁, φ₂⟩_μ ≠ 0` (in particular on the
   diagonal for every `L²`-nonvanishing cusp form) as well as non-negativity of meromorphic order
   when `⟨φ₁, φ₂⟩_μ = 0`.
2. **Strict-rank (`m < n`) cuspidal unipotent-projection vanishing**: Over a product measure space
   `(Y × U, ν.prod μU)` with `[SFinite ν] [SFinite μU]`, we define `IsCuspidalAlong` and
   `rankinSelbergStrictIntegral`, proving via Fubini's theorem (`MeasureTheory.integral_prod`) that
   every cuspidal constant-term fiber pairing against a `U`-invariant form and kernel vanishes
   identically in `s` (`rankinSelbergStrictIntegral_eq_zero`), extending to an entire zero function
   with zero residue at `s = 1`.
3. **Hilbert-space unitary Schur orthogonality**: For any unitary group action
   `U : G →* (H ≃ₗᵢ[ℂ] H)` on a complex inner-product space `H`, we prove that orthogonal
   projection onto a `G`-invariant subspace `W₂` (`[W₂.HasOrthogonalProjection]`) intertwines `U`
   (`orthogonalProjectionOnto_unitary_apply`), and deduce via Schur's lemma over `MonoidAlgebra ℂ G`
   that a nonzero inner product between irreducible `G`-invariant subspaces forces a
   `G`-equivariant linear isomorphism (`exists_equiv_of_inner_ne_zero`).
4. **Classical Fourier-mode witnesses and sharpness counterexample**: Explicit unit-interval
   Fourier modes `fourierMode k x = exp(2π i k x)` paired with `modelEisensteinKernel` inhabit all
   hypotheses in both the diagonal simple-pole (`k₁ = k₂ = 1`) and orthogonal analytic
   (`k₁ = 1, k₂ = 2`) equal-rank regimes as well as strict-rank cuspidal vanishing, while the
   non-cuspidal constant function `φ = 1` produces `(s - 1)⁻¹` with a simple pole at `s = 1`,
   demonstrating strict necessity of `IsCuspidalAlong`. Finally, `signUnitaryAction` on
   `WithLp 2 (ℂ × ℂ)` inhabits unitary Schur orthogonality on distinct characters.

## Main declarations

In `namespace RankinSelbergConvolution.MirabolicEisenstein`:
- `rankinSelbergEqualIntegral`, `peterssonPairing`,
  `tendsto_sub_one_mul_rankinSelbergEqualIntegral`,
  `meromorphicOrderAt_rankinSelbergEqualIntegral_eq_neg_one`,
  `diagonal_rankinSelbergEqualIntegral_simple_pole`
- `IsCuspidalAlong`, `rankinSelbergStrictIntegral`, `rankinSelbergStrictIntegral_eq_zero`,
  `rankinSelbergStrictIntegral_entire_and_zero_residue`
- `orthogonalProjectionOnto_unitary_apply`, `exists_equiv_of_inner_ne_zero`,
  `inner_eq_zero_of_isEmpty_equiv`, `exists_inner_self_ne_zero_of_ne_bot`
- `fourierMode`, `fourierMode_diagonal_simple_pole`, `noncuspidal_strictIntegral_simple_pole`,
  `schur_orthogonality_witness`
-/

public section

open Filter MeasureTheory
open scoped Topology MonoidAlgebra

namespace PaperLib.RankinSelbergConvolution.MirabolicEisenstein

/-! ### 1. Equal-Rank (`m = n`) Global Rankin–Selberg Integral and Petersson Residue Pairing -/

/-- Global equal-rank (`m = n`) Rankin–Selberg integral pairing `φ₁ * conj(φ₂)` against a
meromorphic mirabolic Eisenstein kernel `E s` on `(X, μ)`. -/
@[expose]
noncomputable def rankinSelbergEqualIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ₁ φ₂ : X → ℂ) (E : ℂ → X → ℂ) (s : ℂ) : ℂ :=
  ∫ x, (φ₁ x * star (φ₂ x)) * E s x ∂μ

/-- Definitional unfolding of `rankinSelbergEqualIntegral`. -/
theorem rankinSelbergEqualIntegral_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ₁ φ₂ : X → ℂ) (E : ℂ → X → ℂ) (s : ℂ) :
    rankinSelbergEqualIntegral μ φ₁ φ₂ E s = ∫ x, (φ₁ x * star (φ₂ x)) * E s x ∂μ :=
  rfl

/-- Petersson `L²`-inner-product pairing `∫ x, φ₁(x) * conj(φ₂(x)) ∂μ` on `(X, μ)`. -/
@[expose]
noncomputable def peterssonPairing {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ₁ φ₂ : X → ℂ) : ℂ :=
  ∫ x, φ₁ x * star (φ₂ x) ∂μ

/-- Definitional unfolding of `peterssonPairing`. -/
theorem peterssonPairing_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ₁ φ₂ : X → ℂ) :
    peterssonPairing μ φ₁ φ₂ = ∫ x, φ₁ x * star (φ₂ x) ∂μ :=
  rfl

/-- Cauchy–Schwarz / `(2, 2)`-Hölder integrability: if `φ₁, φ₂ ∈ L²(μ)`, then
`x ↦ φ₁ x * star (φ₂ x)` is `μ`-integrable. -/
theorem integrable_mul_star_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ₁ φ₂ : X → ℂ} (h₁ : MemLp φ₁ 2 μ) (h₂ : MemLp φ₂ 2 μ) :
    Integrable (fun x ↦ φ₁ x * star (φ₂ x)) μ :=
  h₁.integrable_mul h₂.star

/-- Conjugate symmetry of `peterssonPairing`. -/
theorem peterssonPairing_conj_symm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ₁ φ₂ : X → ℂ) :
    star (peterssonPairing μ φ₁ φ₂) = peterssonPairing μ φ₂ φ₁ := by
  rw [peterssonPairing_def, peterssonPairing_def, Complex.star_def, ← integral_conj]
  congr 1
  ext x
  rw [map_mul, starRingEnd_self_apply, mul_comm]

/-- On the diagonal, `peterssonPairing μ φ φ` equals the real `L²`-norm-squared integral cast to
`ℂ`. -/
theorem peterssonPairing_self_eq_integral_norm_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : X → ℂ) :
    peterssonPairing μ φ φ = ((∫ x, ‖φ x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [peterssonPairing_def]
  have hpt : ∀ x, φ x * star (φ x) = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  simp_rw [hpt]
  exact integral_ofReal

/-- Any function with strictly positive `L²` norm-squared integral has nonzero diagonal Petersson
pairing. -/
theorem peterssonPairing_self_ne_zero_of_integral_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ : X → ℂ} (hpos : 0 < ∫ x, ‖φ x‖ ^ 2 ∂μ) :
    peterssonPairing μ φ φ ≠ 0 := by
  rw [peterssonPairing_self_eq_integral_norm_sq]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)

/-- Every `φ ∈ L²(μ)` that is not `μ`-almost everywhere zero satisfies `∫ x, ‖φ x‖ ^ 2 ∂μ > 0`. -/
theorem integral_norm_sq_pos_of_memLp_of_not_ae_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ : X → ℂ} (hφ : MemLp φ 2 μ) (hne : ¬ (φ =ᵐ[μ] 0)) :
    0 < ∫ x, ‖φ x‖ ^ 2 ∂μ := by
  have hint : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ := hφ.integrable_norm_pow (by norm_num)
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ ‖φ x‖ ^ 2 := by
    refine Eventually.of_forall ?_
    intro x
    exact sq_nonneg ‖φ x‖
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
  by_contra hnotpos
  have hzero_meas : μ (Function.support fun x ↦ ‖φ x‖ ^ 2) = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt hnotpos)
  apply hne
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ hzero_meas
  intro x hx
  rw [Function.mem_support]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)

/-- Every `φ ∈ L²(μ)` that is not `μ`-almost everywhere zero has nonzero diagonal Petersson
pairing `peterssonPairing μ φ φ ≠ 0`. -/
theorem peterssonPairing_self_ne_zero_of_memLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ : X → ℂ} (hφ : MemLp φ 2 μ) (hne : ¬ (φ =ᵐ[μ] 0)) :
    peterssonPairing μ φ φ ≠ 0 :=
  peterssonPairing_self_ne_zero_of_integral_pos
    (integral_norm_sq_pos_of_memLp_of_not_ae_zero hφ hne)

/-- Dominated residue limit at `s = 1`: if `φ₁ * conj(φ₂)` is `μ`-integrable and `(s - 1) * E s x`
is measurable, uniformly bounded by `B`, and converges `μ`-almost everywhere to `κ` on a punctured
neighborhood of `1`, then `(s - 1) * rankinSelbergEqualIntegral μ φ₁ φ₂ E s` converges to
`κ * peterssonPairing μ φ₁ φ₂` as `s → 1` (`s ≠ 1`). -/
theorem tendsto_sub_one_mul_rankinSelbergEqualIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ₁ φ₂ : X → ℂ} {E : ℂ → X → ℂ} {U : Set ℂ} {B : ℝ} {κ : ℂ}
    (hint : Integrable (fun x ↦ φ₁ x * star (φ₂ x)) μ)
    (hU : U ∈ nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ)
    (hmeas : ∀ s ∈ U, AEStronglyMeasurable (fun x ↦ (s - 1) * E s x) μ)
    (hbdd : ∀ s ∈ U, ∀ᵐ x ∂μ, ‖(s - 1) * E s x‖ ≤ B)
    (hlim : ∀ᵐ x ∂μ,
      Tendsto (fun s ↦ (s - 1) * E s x) (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds κ)) :
    Tendsto (fun s ↦ (s - 1) * rankinSelbergEqualIntegral μ φ₁ φ₂ E s)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (κ * peterssonPairing μ φ₁ φ₂)) := by
  have hrew : ∀ s : ℂ,
      (s - 1) * rankinSelbergEqualIntegral μ φ₁ φ₂ E s =
        ∫ x, (φ₁ x * star (φ₂ x)) * ((s - 1) * E s x) ∂μ := by
    intro s
    rw [rankinSelbergEqualIntegral_def, ← integral_const_mul]
    congr 1
    ext x
    ring
  simp_rw [hrew]
  have hgoal : κ * peterssonPairing μ φ₁ φ₂ = ∫ x, (φ₁ x * star (φ₂ x)) * κ ∂μ := by
    rw [peterssonPairing_def, integral_mul_const, mul_comm]
  rw [hgoal]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖φ₁ x * star (φ₂ x)‖ * B) ?_ ?_ ?_ ?_
  · filter_upwards [hU] with s hs
    exact hint.aestronglyMeasurable.mul (hmeas s hs)
  · filter_upwards [hU] with s hs
    filter_upwards [hbdd s hs] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  · exact hint.norm.mul_const B
  · filter_upwards [hlim] with x hx
    exact tendsto_const_nhds.mul hx

/-- `L²` specialization of `tendsto_sub_one_mul_rankinSelbergEqualIntegral` using Cauchy–Schwarz
integrability for `φ₁, φ₂ ∈ L²(μ)`. -/
theorem tendsto_sub_one_mul_rankinSelbergEqualIntegral_of_memLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ₁ φ₂ : X → ℂ} {E : ℂ → X → ℂ} {U : Set ℂ} {B : ℝ} {κ : ℂ}
    (h₁ : MemLp φ₁ 2 μ) (h₂ : MemLp φ₂ 2 μ)
    (hU : U ∈ nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ)
    (hmeas : ∀ s ∈ U, AEStronglyMeasurable (fun x ↦ (s - 1) * E s x) μ)
    (hbdd : ∀ s ∈ U, ∀ᵐ x ∂μ, ‖(s - 1) * E s x‖ ≤ B)
    (hlim : ∀ᵐ x ∂μ,
      Tendsto (fun s ↦ (s - 1) * E s x) (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds κ)) :
    Tendsto (fun s ↦ (s - 1) * rankinSelbergEqualIntegral μ φ₁ φ₂ E s)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (κ * peterssonPairing μ φ₁ φ₂)) :=
  tendsto_sub_one_mul_rankinSelbergEqualIntegral
    (integrable_mul_star_of_memLp h₁ h₂) hU hmeas hbdd hlim

/-- Any function `f : ℂ → ℂ` meromorphic at `1` for which `(s - 1) * f s` tends to a nonzero
residue `c ≠ 0` on `𝓝[≠] 1` has exact meromorphic order `-1` (a simple pole) at `1`. -/
theorem meromorphicOrderAt_eq_neg_one_of_tendsto_sub_one_mul {f : ℂ → ℂ} {c : ℂ}
    (hf : MeromorphicAt f 1) (hc : c ≠ 0)
    (htend : Tendsto (fun s ↦ (s - 1) * f s) (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds c)) :
    meromorphicOrderAt f 1 = (-1 : ℤ) := by
  have hsub : MeromorphicAt (fun s : ℂ ↦ s - 1) 1 := by fun_prop
  have hmul : MeromorphicAt ((fun s : ℂ ↦ s - 1) * f) 1 := hsub.mul hf
  have hord0 : meromorphicOrderAt ((fun s : ℂ ↦ s - 1) * f) 1 = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hmul).mp ⟨c, hc, htend⟩
  rw [meromorphicOrderAt_mul hsub hf, meromorphicOrderAt_id_sub_const] at hord0
  cases ho : meromorphicOrderAt f 1 with
  | top =>
    rw [ho] at hord0
    simp at hord0
  | coe n =>
    rw [ho] at hord0
    have hn : (1 : WithTop ℤ) + (n : WithTop ℤ) = (0 : WithTop ℤ) := hord0
    norm_cast at hn
    have hn' : n = -1 := by omega
    rw [hn']

/-- Simple-pole criterion for the equal-rank Rankin–Selberg integral: if `I(s)` is meromorphic at
`s = 1` with residue limit `κ * ⟨φ₁, φ₂⟩_μ` where `κ ≠ 0` and `⟨φ₁, φ₂⟩_μ ≠ 0`, then `I` has
meromorphic order `-1` at `s = 1`. -/
theorem meromorphicOrderAt_rankinSelbergEqualIntegral_eq_neg_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ₁ φ₂ : X → ℂ} {E : ℂ → X → ℂ} {κ : ℂ}
    (hmero : MeromorphicAt (rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1)
    (htend : Tendsto (fun s ↦ (s - 1) * rankinSelbergEqualIntegral μ φ₁ φ₂ E s)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (κ * peterssonPairing μ φ₁ φ₂)))
    (hκ : κ ≠ 0) (hp : peterssonPairing μ φ₁ φ₂ ≠ 0) :
    meromorphicOrderAt (rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1 = (-1 : ℤ) :=
  meromorphicOrderAt_eq_neg_one_of_tendsto_sub_one_mul hmero (mul_ne_zero hκ hp) htend

/-- Under the hypotheses of `meromorphicOrderAt_rankinSelbergEqualIntegral_eq_neg_one`, the
equal-rank Rankin–Selberg integral is not analytic at `s = 1`. -/
theorem not_analyticAt_rankinSelbergEqualIntegral_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ₁ φ₂ : X → ℂ} {E : ℂ → X → ℂ} {κ : ℂ}
    (hmero : MeromorphicAt (rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1)
    (htend : Tendsto (fun s ↦ (s - 1) * rankinSelbergEqualIntegral μ φ₁ φ₂ E s)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (κ * peterssonPairing μ φ₁ φ₂)))
    (hκ : κ ≠ 0) (hp : peterssonPairing μ φ₁ φ₂ ≠ 0) :
    ¬ AnalyticAt ℂ (rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1 := by
  intro han
  have hnonneg : (0 : WithTop ℤ) ≤ meromorphicOrderAt (rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1 :=
    han.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_rankinSelbergEqualIntegral_eq_neg_one hmero htend hκ hp] at hnonneg
  norm_cast at hnonneg

/-- Removable-singularity criterion in the orthogonal case: when `peterssonPairing μ φ₁ φ₂ = 0`,
`meromorphicOrderAt (rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1 ≥ 0` (no pole at `s = 1`). -/
theorem meromorphicOrderAt_rankinSelbergEqualIntegral_nonneg_of_peterssonPairing_eq_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ₁ φ₂ : X → ℂ} {E : ℂ → X → ℂ} {κ : ℂ}
    (hmero : MeromorphicAt (rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1)
    (htend : Tendsto (fun s ↦ (s - 1) * rankinSelbergEqualIntegral μ φ₁ φ₂ E s)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (κ * peterssonPairing μ φ₁ φ₂)))
    (hp : peterssonPairing μ φ₁ φ₂ = 0) :
    (0 : WithTop ℤ) ≤ meromorphicOrderAt (rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1 := by
  rw [hp, mul_zero] at htend
  have hsub : MeromorphicAt (fun s : ℂ ↦ s - 1) 1 := by fun_prop
  have hmul : MeromorphicAt
      ((fun s : ℂ ↦ s - 1) * rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1 := hsub.mul hmero
  have hpos : 0 < meromorphicOrderAt
      ((fun s : ℂ ↦ s - 1) * rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1 :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hmul).mp htend
  rw [meromorphicOrderAt_mul hsub hmero, meromorphicOrderAt_id_sub_const] at hpos
  cases ho : meromorphicOrderAt (rankinSelbergEqualIntegral μ φ₁ φ₂ E) 1 with
  | top =>
    exact le_top
  | coe n =>
    rw [ho] at hpos
    have hn : (0 : WithTop ℤ) < (1 : WithTop ℤ) + (n : WithTop ℤ) := hpos
    norm_cast at hn ⊢
    omega

/-- Diagonal simple-pole theorem: for any `φ ∈ L²(μ)` not `μ`-almost everywhere zero, if `κ ≠ 0`
and the dominated residue hypotheses hold on `U ∈ 𝓝[≠] 1`, then `rankinSelbergEqualIntegral μ φ φ E`
has nonzero residue `κ * ∫ ‖φ‖² ∂μ` and a simple pole (`meromorphicOrderAt = -1`, not analytic) at
`s = 1`. -/
theorem diagonal_rankinSelbergEqualIntegral_simple_pole {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {φ : X → ℂ} {E : ℂ → X → ℂ} {U : Set ℂ} {B : ℝ} {κ : ℂ}
    (hφ : MemLp φ 2 μ) (hne : ¬ (φ =ᵐ[μ] 0))
    (hmero : MeromorphicAt (rankinSelbergEqualIntegral μ φ φ E) 1)
    (hU : U ∈ nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ)
    (hmeas : ∀ s ∈ U, AEStronglyMeasurable (fun x ↦ (s - 1) * E s x) μ)
    (hbdd : ∀ s ∈ U, ∀ᵐ x ∂μ, ‖(s - 1) * E s x‖ ≤ B)
    (hlim : ∀ᵐ x ∂μ,
      Tendsto (fun s ↦ (s - 1) * E s x) (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds κ))
    (hκ : κ ≠ 0) :
    Tendsto (fun s ↦ (s - 1) * rankinSelbergEqualIntegral μ φ φ E s)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (κ * ((∫ x, ‖φ x‖ ^ 2 ∂μ : ℝ) : ℂ))) ∧
      κ * ((∫ x, ‖φ x‖ ^ 2 ∂μ : ℝ) : ℂ) ≠ 0 ∧
      meromorphicOrderAt (rankinSelbergEqualIntegral μ φ φ E) 1 = (-1 : ℤ) ∧
      ¬ AnalyticAt ℂ (rankinSelbergEqualIntegral μ φ φ E) 1 := by
  have htend := tendsto_sub_one_mul_rankinSelbergEqualIntegral_of_memLp hφ hφ hU hmeas hbdd hlim
  have hp_ne : peterssonPairing μ φ φ ≠ 0 := peterssonPairing_self_ne_zero_of_memLp hφ hne
  have hp_eq := peterssonPairing_self_eq_integral_norm_sq μ φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [hp_eq] at htend
  · rw [← hp_eq]
    exact mul_ne_zero hκ hp_ne
  · exact meromorphicOrderAt_rankinSelbergEqualIntegral_eq_neg_one hmero htend hκ hp_ne
  · exact not_analyticAt_rankinSelbergEqualIntegral_one hmero htend hκ hp_ne

/-! ### 2. Strict-Rank (`m < n`) Unipotent Projection and Cuspidal Constant-Term Vanishing -/

/-- Cuspidality of `φ : Y × U → ℂ` along the unipotent radical fiber `(U, μU)` relative to `ν`:
for `ν`-almost every `y : Y`, the constant-term fiber integral `∫ u, φ (y, u) ∂μU` vanishes. -/
@[expose]
def IsCuspidalAlong {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (ν : Measure Y) (μU : Measure U) (φ : Y × U → ℂ) : Prop :=
  ∀ᵐ y ∂ν, ∫ u, φ (y, u) ∂μU = 0

/-- Characterization of `IsCuspidalAlong`. -/
theorem isCuspidalAlong_iff {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (ν : Measure Y) (μU : Measure U) (φ : Y × U → ℂ) :
    IsCuspidalAlong ν μU φ ↔ ∀ᵐ y ∂ν, ∫ u, φ (y, u) ∂μU = 0 :=
  Iff.rfl

/-- Strict-rank (`m < n`) global Rankin–Selberg unipotent-projection integral pairing a function
`φ : Y × U → ℂ` against a `U`-invariant form `ψ : Y → ℂ` and `U`-invariant kernel `K s : Y → ℂ`
over `(Y × U, ν.prod μU)`. -/
@[expose]
noncomputable def rankinSelbergStrictIntegral {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (ν : Measure Y) (μU : Measure U) (φ : Y × U → ℂ) (ψ : Y → ℂ) (K : ℂ → Y → ℂ) (s : ℂ) : ℂ :=
  ∫ p, φ p * star (ψ p.1) * K s p.1 ∂(ν.prod μU)

/-- Definitional unfolding of `rankinSelbergStrictIntegral`. -/
theorem rankinSelbergStrictIntegral_def {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (ν : Measure Y) (μU : Measure U) (φ : Y × U → ℂ) (ψ : Y → ℂ) (K : ℂ → Y → ℂ) (s : ℂ) :
    rankinSelbergStrictIntegral ν μU φ ψ K s =
      ∫ p, φ p * star (ψ p.1) * K s p.1 ∂(ν.prod μU) :=
  rfl

/-- Fubini vanishing theorem for strict-rank (`m < n`) unipotent projections: whenever `φ` is
cuspidal along `μU` and `p ↦ φ p * star (ψ p.1) * K s p.1` is integrable on `ν.prod μU`, the
pairing integral `rankinSelbergStrictIntegral ν μU φ ψ K s` vanishes. -/
theorem rankinSelbergStrictIntegral_eq_zero {Y U : Type*}
    [MeasurableSpace Y] [MeasurableSpace U]
    (ν : Measure Y) (μU : Measure U) [SFinite ν] [SFinite μU]
    {φ : Y × U → ℂ} {ψ : Y → ℂ} {K : ℂ → Y → ℂ} (s : ℂ)
    (hcusp : IsCuspidalAlong ν μU φ)
    (hint : Integrable (fun p : Y × U ↦ φ p * star (ψ p.1) * K s p.1) (ν.prod μU)) :
    rankinSelbergStrictIntegral ν μU φ ψ K s = 0 := by
  rw [rankinSelbergStrictIntegral_def, integral_prod _ hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hcusp] with y hy
  simp only [Pi.zero_apply]
  have hrew : (fun u ↦ φ (y, u) * star (ψ y) * K s y) =
      (fun u ↦ φ (y, u) * (star (ψ y) * K s y)) := by
    ext u
    ring
  rw [hrew, integral_mul_const, hy, zero_mul]

/-- Entire zero extension and zero residue at `s = 1` for strict-rank (`m < n`) cuspidal
unipotent-projection integrals. -/
theorem rankinSelbergStrictIntegral_entire_and_zero_residue {Y U : Type*}
    [MeasurableSpace Y] [MeasurableSpace U]
    (ν : Measure Y) (μU : Measure U) [SFinite ν] [SFinite μU]
    {φ : Y × U → ℂ} {ψ : Y → ℂ} {K : ℂ → Y → ℂ}
    (hcusp : IsCuspidalAlong ν μU φ)
    (hint : ∀ s : ℂ, Integrable (fun p : Y × U ↦ φ p * star (ψ p.1) * K s p.1) (ν.prod μU)) :
    (∀ s : ℂ, rankinSelbergStrictIntegral ν μU φ ψ K s = 0) ∧
      Differentiable ℂ (rankinSelbergStrictIntegral ν μU φ ψ K) ∧
      AnalyticAt ℂ (rankinSelbergStrictIntegral ν μU φ ψ K) 1 ∧
      Tendsto (fun s ↦ (s - 1) * rankinSelbergStrictIntegral ν μU φ ψ K s)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 0) := by
  have hzero : ∀ s : ℂ, rankinSelbergStrictIntegral ν μU φ ψ K s = 0 := fun s ↦
    rankinSelbergStrictIntegral_eq_zero ν μU s hcusp (hint s)
  have hfun : rankinSelbergStrictIntegral ν μU φ ψ K = fun _ ↦ (0 : ℂ) := by
    ext s
    exact hzero s
  refine ⟨hzero, ?_, ?_, ?_⟩
  · rw [hfun]
    exact differentiable_const 0
  · rw [hfun]
    exact analyticAt_const
  · simp_rw [hzero, mul_zero]
    exact tendsto_const_nhds

/-! ### 3. Hilbert-Space Unitary Schur Orthogonality -/

/-- Underlying `ℂ`-linear group representation `Representation ℂ G H` attached to a unitary group
action `U : G →* (H ≃ₗᵢ[ℂ] H)`. -/
@[expose]
def unitaryRepresentation {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) : Representation ℂ G H where
  toFun g := (U g).toLinearIsometry.toLinearMap
  map_one' := by
    ext x
    simp
  map_mul' g₁ g₂ := by
    ext x
    simp

/-- Pointwise evaluation of `unitaryRepresentation`. -/
@[simp]
theorem unitaryRepresentation_apply {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (g : G) (x : H) :
    unitaryRepresentation U g x = U g x :=
  rfl

/-- Restricted `G`-representation on a `G`-invariant subspace `W : Submodule ℂ H`, equipping
`(subspaceRepresentation U W hW).asModule` with its canonical `MonoidAlgebra ℂ G`-module
structure. -/
@[expose]
def subspaceRepresentation {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (W : Submodule ℂ H)
    (hW : ∀ (g : G) ⦃w : H⦄, w ∈ W → U g w ∈ W) : Representation ℂ G W :=
  (unitaryRepresentation U).subrepresentation W (fun g _ hw ↦ hW g hw)

/-- Coerced evaluation of `subspaceRepresentation` in the ambient space `H`. -/
@[simp]
theorem subspaceRepresentation_coe_apply {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (W : Submodule ℂ H)
    (hW : ∀ (g : G) ⦃w : H⦄, w ∈ W → U g w ∈ W) (g : G) (w : W) :
    ((subspaceRepresentation U W hW g w : W) : H) = U g w :=
  rfl

/-- In a complete complex Hilbert space `H`, every closed subspace `W : Submodule ℂ H` admits an
orthogonal projection (`W.HasOrthogonalProjection`). -/
theorem hasOrthogonalProjection_of_isClosed {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : Submodule ℂ H) (hW : IsClosed (W : Set H)) :
    W.HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℂ H _ _ _ W hW.completeSpace_coe

/-- The self-adjoint orthogonal projection `W₂.starProjection : H →L[ℂ] H` onto a `G`-invariant
subspace `W₂` intertwines the unitary group action `U`. -/
theorem starProjection_unitary_apply {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (W₂ : Submodule ℂ H) [W₂.HasOrthogonalProjection]
    (hW₂ : ∀ (g : G) ⦃w : H⦄, w ∈ W₂ → U g w ∈ W₂) (g : G) (x : H) :
    W₂.starProjection (U g x) = U g (W₂.starProjection x) := by
  refine W₂.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact hW₂ g (W₂.starProjection_apply_mem x)
  · intro w hw
    have hsub : U g x - U g (W₂.starProjection x) = U g (x - W₂.starProjection x) := by
      rw [map_sub]
    have hw' : w = U g (U g⁻¹ w) := by
      have h1 : (U (g * g⁻¹)) w = w := by
        rw [mul_inv_cancel, map_one]
        rfl
      rw [map_mul] at h1
      exact h1.symm
    rw [hsub, hw', (U g).inner_map_map]
    exact W₂.starProjection_inner_eq_zero x (U g⁻¹ w) (hW₂ g⁻¹ hw)

/-- Orthogonal projection `W₂.orthogonalProjectionOnto : H →L[ℂ] W₂` onto a `G`-invariant subspace
`W₂` intertwines the unitary group action `U`. -/
theorem orthogonalProjectionOnto_unitary_apply {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (W₂ : Submodule ℂ H) [W₂.HasOrthogonalProjection]
    (hW₂ : ∀ (g : G) ⦃w : H⦄, w ∈ W₂ → U g w ∈ W₂) (g : G) (x : H) :
    (W₂.orthogonalProjectionOnto (U g x) : H) = U g (W₂.orthogonalProjectionOnto x) := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  exact starProjection_unitary_apply U W₂ hW₂ g x

/-- Restriction of `W₂.orthogonalProjectionOnto` to a `G`-invariant subspace `W₁` bundled as a
`G`-intertwining linear map between `subspaceRepresentation U W₁ hW₁` and
`subspaceRepresentation U W₂ hW₂`. -/
@[expose]
noncomputable def orthogonalIntertwiningMap {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (W₁ W₂ : Submodule ℂ H) [W₂.HasOrthogonalProjection]
    (hW₁ : ∀ (g : G) ⦃w : H⦄, w ∈ W₁ → U g w ∈ W₁)
    (hW₂ : ∀ (g : G) ⦃w : H⦄, w ∈ W₂ → U g w ∈ W₂) :
    Representation.IntertwiningMap (subspaceRepresentation U W₁ hW₁)
      (subspaceRepresentation U W₂ hW₂) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap
    (subspaceRepresentation U W₁ hW₁) (subspaceRepresentation U W₂ hW₂)
    (W₂.orthogonalProjectionOnto.toLinearMap.comp W₁.subtype)
    (by
      intro g v
      ext
      exact orthogonalProjectionOnto_unitary_apply U W₂ hW₂ g v.1)

/-- Pointwise evaluation of `orthogonalIntertwiningMap`. -/
@[simp]
theorem orthogonalIntertwiningMap_apply {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (W₁ W₂ : Submodule ℂ H) [W₂.HasOrthogonalProjection]
    (hW₁ : ∀ (g : G) ⦃w : H⦄, w ∈ W₁ → U g w ∈ W₁)
    (hW₂ : ∀ (g : G) ⦃w : H⦄, w ∈ W₂ → U g w ∈ W₂) (v : W₁) :
    orthogonalIntertwiningMap U W₁ W₂ hW₁ hW₂ v = W₂.orthogonalProjectionOnto (v : H) :=
  rfl

/-- Hilbert-space unitary Schur orthogonality (`MonoidAlgebra ℂ G`-module form): if `W₁` and `W₂`
are `G`-invariant subspaces that are simple as `MonoidAlgebra ℂ G`-modules (with
`[W₂.HasOrthogonalProjection]`), then `∃ v₁ ∈ W₁, ∃ v₂ ∈ W₂, inner ℂ v₁ v₂ ≠ 0` implies a
`MonoidAlgebra ℂ G`-linear isomorphism between `W₁` and `W₂`. -/
theorem exists_equiv_of_inner_ne_zero {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (W₁ W₂ : Submodule ℂ H) [W₂.HasOrthogonalProjection]
    (hW₁ : ∀ (g : G) ⦃w : H⦄, w ∈ W₁ → U g w ∈ W₁)
    (hW₂ : ∀ (g : G) ⦃w : H⦄, w ∈ W₂ → U g w ∈ W₂)
    [IsSimpleModule (MonoidAlgebra ℂ G) (subspaceRepresentation U W₁ hW₁).asModule]
    [IsSimpleModule (MonoidAlgebra ℂ G) (subspaceRepresentation U W₂ hW₂).asModule]
    (hinner : ∃ v₁ ∈ W₁, ∃ v₂ ∈ W₂, inner ℂ v₁ v₂ ≠ 0) :
    Nonempty ((subspaceRepresentation U W₁ hW₁).asModule ≃ₗ[MonoidAlgebra ℂ G]
      (subspaceRepresentation U W₂ hW₂).asModule) := by
  rcases hinner with ⟨v₁, hv₁, v₂, hv₂, hne⟩
  let f := Representation.IntertwiningMap.equivLinearMapAsModule
    (subspaceRepresentation U W₁ hW₁) (subspaceRepresentation U W₂ hW₂)
    (orthogonalIntertwiningMap U W₁ W₂ hW₁ hW₂)
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hproj0 : W₂.orthogonalProjectionOnto v₁ = 0 := by
      have h1 : f ((subspaceRepresentation U W₁ hW₁).asModuleEquiv.symm ⟨v₁, hv₁⟩) = 0 := by
        rw [hf0]
        rfl
      exact h1
    have hin : inner ℂ (W₂.orthogonalProjectionOnto v₁) (⟨v₂, hv₂⟩ : W₂) = inner ℂ v₁ v₂ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨v₂, hv₂⟩ v₁
    rw [hproj0, inner_zero_left] at hin
    exact hne hin.symm
  exact ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf_ne)⟩

/-- Representation-equivalence form of unitary Schur orthogonality for
`Representation.IsIrreducible` unitary subrepresentations. -/
theorem exists_representationEquiv_of_inner_ne_zero {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (W₁ W₂ : Submodule ℂ H) [W₂.HasOrthogonalProjection]
    (hW₁ : ∀ (g : G) ⦃w : H⦄, w ∈ W₁ → U g w ∈ W₁)
    (hW₂ : ∀ (g : G) ⦃w : H⦄, w ∈ W₂ → U g w ∈ W₂)
    [Representation.IsIrreducible (subspaceRepresentation U W₁ hW₁)]
    [Representation.IsIrreducible (subspaceRepresentation U W₂ hW₂)]
    (hinner : ∃ v₁ ∈ W₁, ∃ v₂ ∈ W₂, inner ℂ v₁ v₂ ≠ 0) :
    Nonempty ((subspaceRepresentation U W₁ hW₁).Equiv (subspaceRepresentation U W₂ hW₂)) := by
  rcases hinner with ⟨v₁, hv₁, v₂, hv₂, hne⟩
  let T := orthogonalIntertwiningMap U W₁ W₂ hW₁ hW₂
  have hT_ne : T ≠ 0 := by
    intro hT0
    have hproj0 : W₂.orthogonalProjectionOnto v₁ = 0 := by
      have h1 : T ⟨v₁, hv₁⟩ = 0 := by
        rw [hT0]
        rfl
      exact h1
    have hin : inner ℂ (W₂.orthogonalProjectionOnto v₁) (⟨v₂, hv₂⟩ : W₂) = inner ℂ v₁ v₂ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨v₂, hv₂⟩ v₁
    rw [hproj0, inner_zero_left] at hin
    exact hne hin.symm
  have hbij : Function.Bijective T :=
    (Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hT_ne
  exact ⟨T.ofBijective hbij⟩

/-- Contrapositive Schur orthogonality: non-isomorphic simple `MonoidAlgebra ℂ G` unitary
subrepresentations `W₁` and `W₂` are pairwise orthogonal in `H`. -/
theorem inner_eq_zero_of_isEmpty_equiv {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (W₁ W₂ : Submodule ℂ H) [W₂.HasOrthogonalProjection]
    (hW₁ : ∀ (g : G) ⦃w : H⦄, w ∈ W₁ → U g w ∈ W₁)
    (hW₂ : ∀ (g : G) ⦃w : H⦄, w ∈ W₂ → U g w ∈ W₂)
    [IsSimpleModule (MonoidAlgebra ℂ G) (subspaceRepresentation U W₁ hW₁).asModule]
    [IsSimpleModule (MonoidAlgebra ℂ G) (subspaceRepresentation U W₂ hW₂).asModule]
    (hno : IsEmpty ((subspaceRepresentation U W₁ hW₁).asModule ≃ₗ[MonoidAlgebra ℂ G]
      (subspaceRepresentation U W₂ hW₂).asModule)) :
    ∀ v₁ ∈ W₁, ∀ v₂ ∈ W₂, inner ℂ v₁ v₂ = 0 := by
  intro v₁ hv₁ v₂ hv₂
  by_contra hne
  obtain ⟨e⟩ := exists_equiv_of_inner_ne_zero U W₁ W₂ hW₁ hW₂ ⟨v₁, hv₁, v₂, hv₂, hne⟩
  exact hno.false e

/-- Converse diagonal nondegeneracy: if `W₁ = W₂` and `W₁ ≠ ⊥`, there exists `v ∈ W₁` (hence also
`v ∈ W₂`) with `inner ℂ v v ≠ 0`. -/
theorem exists_inner_self_ne_zero_of_ne_bot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {W₁ W₂ : Submodule ℂ H} (heq : W₁ = W₂) (hne : W₁ ≠ ⊥) :
    ∃ v ∈ W₁, v ∈ W₂ ∧ inner ℂ v v ≠ 0 := by
  obtain ⟨v, hvW₁, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨v, hvW₁, heq ▸ hvW₁, ?_⟩
  exact inner_self_ne_zero.mpr hv0

/-! ### 4. Classical Fourier-Mode Cusp-Form Witnesses and Non-Cuspidal Sharpness -/

/-- Lebesgue measure restricted to the compact fundamental domain `[0, 1] ⊂ ℝ`. -/
@[expose]
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

private lemma unitIntervalMeasure_univ : unitIntervalMeasure Set.univ = 1 := by
  rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- `unitIntervalMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitInterval : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := unitIntervalMeasure_univ

/-- Classical `1`-periodic Fourier mode `x ↦ exp(2π i k x)` on `ℝ`. -/
@[expose]
noncomputable def fourierMode (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k * x)

/-- Definitional unfolding of `fourierMode`. -/
theorem fourierMode_def (k : ℤ) (x : ℝ) :
    fourierMode k x = Complex.exp (2 * Real.pi * Complex.I * k * x) :=
  rfl

/-- Model mirabolic Eisenstein kernel `E_g(s, x) = (s - 1)⁻¹ + g(x)` with constant residue
`κ = 1` at `s = 1`. -/
@[expose]
noncomputable def modelEisensteinKernel (g : ℝ → ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  (s - 1)⁻¹ + g x

/-- Definitional unfolding of `modelEisensteinKernel`. -/
theorem modelEisensteinKernel_def (g : ℝ → ℂ) (s : ℂ) (x : ℝ) :
    modelEisensteinKernel g s x = (s - 1)⁻¹ + g x :=
  rfl

/-- Product Fourier mode `(y, u) ↦ e_{k₁}(y) * e_{k₂}(u)` on `[0, 1] × [0, 1]`. -/
@[expose]
noncomputable def fourierProductMode (k₁ k₂ : ℤ) (p : ℝ × ℝ) : ℂ :=
  fourierMode k₁ p.1 * fourierMode k₂ p.2

/-- Definitional unfolding of `fourierProductMode`. -/
theorem fourierProductMode_def (k₁ k₂ : ℤ) (p : ℝ × ℝ) :
    fourierProductMode k₁ k₂ p = fourierMode k₁ p.1 * fourierMode k₂ p.2 :=
  rfl

/-- Every Fourier mode `fourierMode k` has pointwise unit norm `‖fourierMode k x‖ = 1`. -/
@[simp]
theorem norm_fourierMode (k : ℤ) (x : ℝ) : ‖fourierMode k x‖ = 1 := by
  rw [fourierMode_def]
  have hrew : (2 : ℂ) * Real.pi * Complex.I * k * x =
      ((2 * Real.pi * k * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrew]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * k * x)

/-- Multiplication of `fourierMode k₁` by the conjugate of `fourierMode k₂` shifts frequencies to
`fourierMode (k₁ - k₂)`. -/
theorem fourierMode_mul_star (k₁ k₂ : ℤ) (x : ℝ) :
    fourierMode k₁ x * star (fourierMode k₂ x) = fourierMode (k₁ - k₂) x := by
  rw [fourierMode_def, fourierMode_def, fourierMode_def, Complex.star_def, ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) ((2 : ℂ) * Real.pi * Complex.I * k₂ * x) =
      -(2 * Real.pi * Complex.I * k₂ * x) := by
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  rw [hconj, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma continuous_fourierMode (k : ℤ) : Continuous (fourierMode k) := by
  unfold fourierMode
  fun_prop

/-- Every Fourier mode belongs to `L²(unitIntervalMeasure)`. -/
theorem memLp_fourierMode (k : ℤ) : MemLp (fourierMode k) 2 unitIntervalMeasure := by
  refine MemLp.of_bound (continuous_fourierMode k).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall ?_
  intro x
  rw [norm_fourierMode]

/-- Cuspidal constant-term vanishing for nonzero Fourier modes: if `k ≠ 0`, then
`∫ x, fourierMode k x ∂unitIntervalMeasure = 0`. -/
theorem integral_fourierMode_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ x, fourierMode k x ∂unitIntervalMeasure = 0 := by
  rw [unitIntervalMeasure_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  let c : ℂ := 2 * Real.pi * Complex.I * k
  have hc : c ≠ 0 := by
    dsimp [c]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    exact mul_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) hk'
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c) (fourierMode k x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t)) (Complex.exp (c * x) * c) x :=
      h1.cexp
    have h3 : HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c)
        ((Complex.exp (c * x) * c) / c) x := h2.div_const c
    rw [mul_div_cancel_right₀ _ hc] at h3
    simpa [fourierMode_def, c, mul_assoc] using h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_fourierMode k).intervalIntegrable 0 1)]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  have hexp : Complex.exp c = 1 := by
    have hrew : c = (k : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]
      ring
    rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, sub_self]

/-- Petersson orthonormality of unit-interval Fourier modes:
`⟨e_{k₁}, e_{k₂}⟩ = 1` if `k₁ = k₂` and `0` otherwise. -/
theorem peterssonPairing_fourierMode (k₁ k₂ : ℤ) :
    peterssonPairing unitIntervalMeasure (fourierMode k₁) (fourierMode k₂) =
      if k₁ = k₂ then 1 else 0 := by
  rw [peterssonPairing_def]
  simp_rw [fourierMode_mul_star]
  split_ifs with h
  · subst h
    simp only [sub_self, fourierMode_def, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
    rw [integral_const, probReal_univ, one_smul]
  · exact integral_fourierMode_eq_zero (sub_ne_zero.mpr h)

/-- Closed-form evaluation of the equal-rank Rankin–Selberg integral of Fourier modes against
`modelEisensteinKernel g`. -/
theorem rankinSelbergEqualIntegral_fourierMode_model {g : ℝ → ℂ}
    (hg : Integrable g unitIntervalMeasure) (k₁ k₂ : ℤ) (s : ℂ) :
    rankinSelbergEqualIntegral unitIntervalMeasure (fourierMode k₁) (fourierMode k₂)
        (modelEisensteinKernel g) s =
      peterssonPairing unitIntervalMeasure (fourierMode k₁) (fourierMode k₂) * (s - 1)⁻¹ +
        ∫ x, fourierMode (k₁ - k₂) x * g x ∂unitIntervalMeasure := by
  rw [rankinSelbergEqualIntegral_def]
  have hrew : (fun x ↦ (fourierMode k₁ x * star (fourierMode k₂ x)) *
      modelEisensteinKernel g s x) =
      (fun x ↦ (fourierMode k₁ x * star (fourierMode k₂ x)) * (s - 1)⁻¹ +
        fourierMode (k₁ - k₂) x * g x) := by
    ext x
    rw [modelEisensteinKernel_def, mul_add, fourierMode_mul_star]
  rw [hrew, integral_add]
  · rw [integral_mul_const, ← peterssonPairing_def]
  · exact (integrable_mul_star_of_memLp (memLp_fourierMode k₁) (memLp_fourierMode k₂)).mul_const
      (s - 1)⁻¹
  · refine hg.bdd_mul (c := 1) (continuous_fourierMode (k₁ - k₂)).aestronglyMeasurable ?_
    refine Eventually.of_forall ?_
    intro x
    rw [norm_fourierMode]

/-- Concrete equal-rank diagonal witness (`k₁ = k₂ = 1`): for any bounded measurable `g` on
`[0, 1]`, `fourierMode 1` has zero constant term yet its diagonal Rankin–Selberg integral against
`modelEisensteinKernel g` has a simple pole (`meromorphicOrderAt = -1`, not analytic) at `s = 1`
with residue `1`. -/
theorem fourierMode_diagonal_simple_pole {g : ℝ → ℂ} {M : ℝ}
    (hg_meas : AEStronglyMeasurable g unitIntervalMeasure)
    (hg_bdd : ∀ x, ‖g x‖ ≤ M) :
    ∫ x, fourierMode 1 x ∂unitIntervalMeasure = 0 ∧
      MeromorphicAt (rankinSelbergEqualIntegral unitIntervalMeasure
        (fourierMode 1) (fourierMode 1) (modelEisensteinKernel g)) 1 ∧
      Tendsto (fun s ↦ (s - 1) * rankinSelbergEqualIntegral unitIntervalMeasure
        (fourierMode 1) (fourierMode 1) (modelEisensteinKernel g) s)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 1) ∧
      meromorphicOrderAt (rankinSelbergEqualIntegral unitIntervalMeasure
        (fourierMode 1) (fourierMode 1) (modelEisensteinKernel g)) 1 = (-1 : ℤ) ∧
      ¬ AnalyticAt ℂ (rankinSelbergEqualIntegral unitIntervalMeasure
        (fourierMode 1) (fourierMode 1) (modelEisensteinKernel g)) 1 := by
  have hg_int : Integrable g unitIntervalMeasure :=
    Integrable.of_bound hg_meas M (Eventually.of_forall hg_bdd)
  let C : ℂ := ∫ x, fourierMode (1 - 1) x * g x ∂unitIntervalMeasure
  have hp1 : peterssonPairing unitIntervalMeasure (fourierMode 1) (fourierMode 1) = 1 := by
    rw [peterssonPairing_fourierMode]
    simp
  have hp1_ne : peterssonPairing unitIntervalMeasure (fourierMode 1) (fourierMode 1) ≠ 0 := by
    rw [hp1]
    exact one_ne_zero
  have hfun : rankinSelbergEqualIntegral unitIntervalMeasure (fourierMode 1) (fourierMode 1)
      (modelEisensteinKernel g) = fun s ↦ (s - 1)⁻¹ + C := by
    ext s
    rw [rankinSelbergEqualIntegral_fourierMode_model hg_int 1 1 s, hp1, one_mul]
  have hmero : MeromorphicAt (rankinSelbergEqualIntegral unitIntervalMeasure
      (fourierMode 1) (fourierMode 1) (modelEisensteinKernel g)) 1 := by
    rw [hfun]
    have hsub : MeromorphicAt (fun s : ℂ ↦ s - 1) 1 := by fun_prop
    exact hsub.inv.add (MeromorphicAt.const C 1)
  let U : Set ℂ := Metric.ball (1 : ℂ) 1 \ {(1 : ℂ)}
  have hU : U ∈ nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds (1 : ℂ) zero_lt_one) {(1 : ℂ)}
  have hmeas : ∀ s ∈ U, AEStronglyMeasurable
      (fun x ↦ (s - 1) * modelEisensteinKernel g s x) unitIntervalMeasure := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
    have hpt : (fun x ↦ (s - 1) * modelEisensteinKernel g s x) =
        fun x ↦ 1 + (s - 1) * g x := by
      ext x
      rw [modelEisensteinKernel_def, mul_add, mul_inv_cancel₀ hs1]
    rw [hpt]
    exact aestronglyMeasurable_const.add (hg_meas.const_mul (s - 1))
  have hbdd : ∀ s ∈ U, ∀ᵐ x ∂unitIntervalMeasure,
      ‖(s - 1) * modelEisensteinKernel g s x‖ ≤ 1 + M := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs.2
    have hs_lt : ‖s - 1‖ ≤ 1 := by
      have hdist : dist s 1 < 1 := hs.1
      rw [Complex.dist_eq] at hdist
      exact le_of_lt hdist
    refine Eventually.of_forall ?_
    intro x
    rw [modelEisensteinKernel_def, mul_add, mul_inv_cancel₀ hs1]
    calc
      ‖(1 : ℂ) + (s - 1) * g x‖ ≤ ‖(1 : ℂ)‖ + ‖(s - 1) * g x‖ := norm_add_le _ _
      _ = 1 + ‖s - 1‖ * ‖g x‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + 1 * M := by
        gcongr
        exact hg_bdd x
      _ = 1 + M := by ring
  have hlim : ∀ᵐ x ∂unitIntervalMeasure,
      Tendsto (fun s ↦ (s - 1) * modelEisensteinKernel g s x)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 1) := by
    refine Eventually.of_forall ?_
    intro x
    have hcont : ContinuousAt (fun s : ℂ ↦ 1 + (s - 1) * g x) 1 := by fun_prop
    have ht1 : Tendsto (fun s : ℂ ↦ 1 + (s - 1) * g x)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 1) := by
      simpa using hcont.continuousWithinAt.tendsto
    refine ht1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [modelEisensteinKernel_def, mul_add, mul_inv_cancel₀ hs1]
  have htend := tendsto_sub_one_mul_rankinSelbergEqualIntegral_of_memLp
    (memLp_fourierMode 1) (memLp_fourierMode 1) hU hmeas hbdd hlim
  have htend1 : Tendsto (fun s ↦ (s - 1) * rankinSelbergEqualIntegral unitIntervalMeasure
      (fourierMode 1) (fourierMode 1) (modelEisensteinKernel g) s)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 1) := by
    simpa [hp1] using htend
  refine ⟨integral_fourierMode_eq_zero one_ne_zero, hmero, htend1, ?_, ?_⟩
  · exact meromorphicOrderAt_rankinSelbergEqualIntegral_eq_neg_one hmero htend one_ne_zero hp1_ne
  · exact not_analyticAt_rankinSelbergEqualIntegral_one hmero htend one_ne_zero hp1_ne

/-- Concrete equal-rank orthogonal witness (`k₁ = 1 ≠ 2 = k₂`): the Petersson pairing vanishes, so
the Rankin–Selberg integral against `modelEisensteinKernel g` is analytic at `s = 1` with zero
residue. -/
theorem fourierMode_offDiagonal_analytic {g : ℝ → ℂ}
    (hg_int : Integrable g unitIntervalMeasure) :
    peterssonPairing unitIntervalMeasure (fourierMode 1) (fourierMode 2) = 0 ∧
      AnalyticAt ℂ (rankinSelbergEqualIntegral unitIntervalMeasure
        (fourierMode 1) (fourierMode 2) (modelEisensteinKernel g)) 1 ∧
      Tendsto (fun s ↦ (s - 1) * rankinSelbergEqualIntegral unitIntervalMeasure
        (fourierMode 1) (fourierMode 2) (modelEisensteinKernel g) s)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 0) := by
  have hp0 : peterssonPairing unitIntervalMeasure (fourierMode 1) (fourierMode 2) = 0 := by
    rw [peterssonPairing_fourierMode]
    simp
  let C : ℂ := ∫ x, fourierMode (1 - 2) x * g x ∂unitIntervalMeasure
  have hfun : rankinSelbergEqualIntegral unitIntervalMeasure
      (fourierMode 1) (fourierMode 2) (modelEisensteinKernel g) = fun _ ↦ C := by
    ext s
    rw [rankinSelbergEqualIntegral_fourierMode_model hg_int 1 2 s, hp0, zero_mul, zero_add]
  refine ⟨hp0, ?_, ?_⟩
  · rw [hfun]
    exact analyticAt_const
  · rw [hfun]
    have hcont : ContinuousAt (fun s : ℂ ↦ (s - 1) * C) 1 := by fun_prop
    simpa using hcont.continuousWithinAt.tendsto

/-- For `k₂ ≠ 0`, `fourierProductMode k₁ k₂` is cuspidal along `(ℝ, unitIntervalMeasure)`. -/
theorem isCuspidalAlong_fourierProductMode (k₁ : ℤ) {k₂ : ℤ} (hk₂ : k₂ ≠ 0) :
    IsCuspidalAlong unitIntervalMeasure unitIntervalMeasure (fourierProductMode k₁ k₂) := by
  rw [isCuspidalAlong_iff]
  refine Eventually.of_forall ?_
  intro y
  simp_rw [fourierProductMode_def]
  rw [integral_const_mul, integral_fourierMode_eq_zero hk₂, mul_zero]

/-- Concrete strict-rank (`m < n`) witness: pairing `fourierProductMode k₁ k₂` (`k₂ ≠ 0`) against
`fourierMode 1` and the singular kernel `(s - 1)⁻¹` vanishes identically for every `s ∈ ℂ`. -/
theorem fourierProductMode_strict_vanishing (k₁ : ℤ) {k₂ : ℤ} (hk₂ : k₂ ≠ 0) :
    (∀ s : ℂ, rankinSelbergStrictIntegral unitIntervalMeasure unitIntervalMeasure
      (fourierProductMode k₁ k₂) (fourierMode 1) (fun s _ ↦ (s - 1)⁻¹) s = 0) ∧
      AnalyticAt ℂ (rankinSelbergStrictIntegral unitIntervalMeasure unitIntervalMeasure
        (fourierProductMode k₁ k₂) (fourierMode 1) (fun s _ ↦ (s - 1)⁻¹)) 1 := by
  have hint : ∀ s : ℂ, Integrable
      (fun p : ℝ × ℝ ↦ fourierProductMode k₁ k₂ p * star (fourierMode 1 p.1) * (s - 1)⁻¹)
      (unitIntervalMeasure.prod unitIntervalMeasure) := by
    intro s
    have hcont : Continuous
        (fun p : ℝ × ℝ ↦ fourierProductMode k₁ k₂ p * star (fourierMode 1 p.1) * (s - 1)⁻¹) := by
      unfold fourierProductMode fourierMode
      fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable ‖(s - 1)⁻¹‖ ?_
    refine Eventually.of_forall ?_
    intro p
    rw [fourierProductMode_def, norm_mul, norm_mul, norm_mul, norm_star,
      norm_fourierMode, norm_fourierMode, norm_fourierMode, one_mul, one_mul, one_mul]
  have hent := rankinSelbergStrictIntegral_entire_and_zero_residue
    (ψ := fourierMode 1) (K := fun s _ ↦ (s - 1)⁻¹)
    unitIntervalMeasure unitIntervalMeasure (isCuspidalAlong_fourierProductMode k₁ hk₂) hint
  exact ⟨hent.1, hent.2.2.1⟩

/-- Sharpness Part 1: the constant function `1 : ℝ × ℝ → ℂ` fails `IsCuspidalAlong` on
`unitIntervalMeasure`. -/
theorem not_isCuspidalAlong_const_one :
    ¬ IsCuspidalAlong unitIntervalMeasure unitIntervalMeasure (fun _ : ℝ × ℝ ↦ (1 : ℂ)) := by
  rw [isCuspidalAlong_iff]
  intro hae
  have h0 : ∫ _ : ℝ, (∫ _ : ℝ, (1 : ℂ) ∂unitIntervalMeasure) ∂unitIntervalMeasure = 0 :=
    integral_eq_zero_of_ae hae
  rw [integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul] at h0
  exact one_ne_zero h0

/-- Sharpness Part 2: without cuspidality, the strict-rank unipotent fiber integral of `φ = 1`
against `ψ = 1` and `K(s, y) = (s - 1)⁻¹` equals `(s - 1)⁻¹` for every `s ∈ ℂ`. -/
theorem noncuspidal_strictIntegral_eq_inv_sub_one (s : ℂ) :
    rankinSelbergStrictIntegral unitIntervalMeasure unitIntervalMeasure
      (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) (fun s _ ↦ (s - 1)⁻¹) s = (s - 1)⁻¹ := by
  rw [rankinSelbergStrictIntegral_def]
  simp only [star_one, mul_one, one_mul]
  rw [integral_const, probReal_univ, one_smul]

/-- Sharpness Part 3: the non-cuspidal strict-rank integral of `φ = 1` against `K(s, y) = (s - 1)⁻¹`
has a simple pole of meromorphic order `-1` at `s = 1` and is not analytic at `s = 1`, proving that
`IsCuspidalAlong` is strictly necessary for strict-rank holomorphy. -/
theorem noncuspidal_strictIntegral_simple_pole :
    ¬ IsCuspidalAlong unitIntervalMeasure unitIntervalMeasure (fun _ : ℝ × ℝ ↦ (1 : ℂ)) ∧
      meromorphicOrderAt (rankinSelbergStrictIntegral unitIntervalMeasure unitIntervalMeasure
        (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) (fun s _ ↦ (s - 1)⁻¹)) 1 = (-1 : ℤ) ∧
      ¬ AnalyticAt ℂ (rankinSelbergStrictIntegral unitIntervalMeasure unitIntervalMeasure
        (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) (fun s _ ↦ (s - 1)⁻¹)) 1 := by
  have hfun : rankinSelbergStrictIntegral unitIntervalMeasure unitIntervalMeasure
      (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) (fun s _ ↦ (s - 1)⁻¹) = fun s : ℂ ↦ (s - 1)⁻¹ := by
    ext s
    exact noncuspidal_strictIntegral_eq_inv_sub_one s
  have hsub : MeromorphicAt (fun s : ℂ ↦ s - 1) 1 := by fun_prop
  have hmero : MeromorphicAt (fun s : ℂ ↦ (s - 1)⁻¹) 1 := hsub.inv
  have htend : Tendsto (fun s : ℂ ↦ (s - 1) * (s - 1)⁻¹)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (1 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (mul_inv_cancel₀ (sub_ne_zero.mpr hs)).symm
  have hord : meromorphicOrderAt (fun s : ℂ ↦ (s - 1)⁻¹) 1 = (-1 : ℤ) :=
    meromorphicOrderAt_eq_neg_one_of_tendsto_sub_one_mul hmero one_ne_zero htend
  refine ⟨not_isCuspidalAlong_const_one, ?_, ?_⟩
  · rwa [hfun]
  · rw [hfun]
    intro han
    have hnonneg : (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun s : ℂ ↦ (s - 1)⁻¹) 1 :=
      han.meromorphicOrderAt_nonneg
    rw [hord] at hnonneg
    norm_cast at hnonneg

/-! #### Unitary Schur Orthogonality Witness on `WithLp 2 (ℂ × ℂ)` -/

/-- Unitary action of `Multiplicative ℤ` on the two-dimensional complex Hilbert space
`WithLp 2 (ℂ × ℂ)` acting trivially on the first coordinate and by the sign character `(-1)^n` on
the second coordinate. -/
@[expose]
noncomputable def signUnitaryAction :
    Multiplicative ℤ →* (WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ)) where
  toFun g :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.ofLp.1, ((-1 : ℂ) ^ Multiplicative.toAdd g) * p.ofLp.2)
      invFun := fun p ↦
        WithLp.toLp 2 (p.ofLp.1, ((-1 : ℂ) ^ (-Multiplicative.toAdd g)) * p.ofLp.2)
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        ext
        · rfl
        · dsimp
          have hne : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
          rw [← mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, one_mul]
      right_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        ext
        · rfl
        · dsimp
          have hne : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
          rw [← mul_assoc, ← zpow_add₀ hne, add_neg_cancel, zpow_zero, one_mul]
      map_add' := fun p q ↦ by
        apply WithLp.ofLp_injective 2
        ext
        · rfl
        · dsimp
          ring
      map_smul' := fun c p ↦ by
        apply WithLp.ofLp_injective 2
        ext
        · rfl
        · dsimp
          ring
      norm_map' := fun p ↦ by
        simp [WithLp.prod_norm_eq_add] }
  map_one' := by
    ext p : 1
    apply WithLp.ofLp_injective 2
    ext
    · rfl
    · change (1 : ℂ) * p.ofLp.2 = p.ofLp.2
      exact one_mul _
  map_mul' g₁ g₂ := by
    ext p : 1
    apply WithLp.ofLp_injective 2
    ext
    · rfl
    · change ((-1 : ℂ) ^ Multiplicative.toAdd (g₁ * g₂)) * p.ofLp.2 =
        ((-1 : ℂ) ^ Multiplicative.toAdd g₁) *
          (((-1 : ℂ) ^ Multiplicative.toAdd g₂) * p.ofLp.2)
      have hne : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      rw [toAdd_mul, zpow_add₀ hne, mul_assoc]

/-- First coordinate axis `ℂ ∙ (1, 0)` in `WithLp 2 (ℂ × ℂ)`. -/
@[expose]
noncomputable def firstCoordSubspace : Submodule ℂ (WithLp 2 (ℂ × ℂ)) :=
  ℂ ∙ WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))

/-- Second coordinate axis `ℂ ∙ (0, 1)` in `WithLp 2 (ℂ × ℂ)`. -/
@[expose]
noncomputable def secondCoordSubspace : Submodule ℂ (WithLp 2 (ℂ × ℂ)) :=
  ℂ ∙ WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))

/-- `firstCoordSubspace` is invariant under `signUnitaryAction`. -/
theorem firstCoordSubspace_invariant (g : Multiplicative ℤ) ⦃w : WithLp 2 (ℂ × ℂ)⦄
    (hw : w ∈ firstCoordSubspace) : signUnitaryAction g w ∈ firstCoordSubspace := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  have hfixed : signUnitaryAction g (WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))) =
      WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)) := by
    apply WithLp.ofLp_injective 2
    ext
    · rfl
    · simp [signUnitaryAction]
  rw [map_smul, hfixed]

/-- `secondCoordSubspace` is invariant under `signUnitaryAction`. -/
theorem secondCoordSubspace_invariant (g : Multiplicative ℤ) ⦃w : WithLp 2 (ℂ × ℂ)⦄
    (hw : w ∈ secondCoordSubspace) : signUnitaryAction g w ∈ secondCoordSubspace := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  refine Submodule.mem_span_singleton.mpr ⟨((-1 : ℂ) ^ Multiplicative.toAdd g) * c, ?_⟩
  have hact : signUnitaryAction g (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))) =
      ((-1 : ℂ) ^ Multiplicative.toAdd g) • WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)) := by
    apply WithLp.ofLp_injective 2
    ext
    · simp [signUnitaryAction]
    · simp [signUnitaryAction]
  rw [map_smul, hact, smul_smul, mul_comm]

private lemma isSimpleModule_span_singleton {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) {v : H} (hv : v ≠ 0)
    (hinv : ∀ (g : G) ⦃w : H⦄, w ∈ (ℂ ∙ v) → U g w ∈ (ℂ ∙ v)) :
    IsSimpleModule (MonoidAlgebra ℂ G) (subspaceRepresentation U (ℂ ∙ v) hinv).asModule := by
  rw [← Representation.irreducible_iff_isSimpleModule_asModule]
  have h1 : IsSimpleOrder (Submodule ℂ (ℂ ∙ v)) := by
    have _ : Nontrivial (ℂ ∙ v) := Submodule.nontrivial_span_singleton hv
    refine ⟨fun N ↦ ?_⟩
    by_cases hN : N = ⊥
    · left
      exact hN
    · right
      obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.2
      have hc0 : c ≠ 0 := by
        intro hcz
        apply hx0
        ext
        simp [← hc, hcz]
      rw [eq_top_iff]
      intro y _
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp y.2
      have hyx : y = (d * c⁻¹) • x := by
        ext
        simp [← hd, ← hc, smul_smul, inv_mul_cancel_right₀ hc0]
      rw [hyx]
      exact N.smul_mem (d * c⁻¹) hxN
  have hbot_ne_top : (⊥ : Subrepresentation (subspaceRepresentation U (ℂ ∙ v) hinv)) ≠ ⊤ := by
    intro hbt
    have hbt' : (⊥ : Submodule ℂ (ℂ ∙ v)) = ⊤ := congrArg Subrepresentation.toSubmodule hbt
    exact bot_ne_top hbt'
  have _ : Nontrivial (Subrepresentation (subspaceRepresentation U (ℂ ∙ v) hinv)) :=
    ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine ⟨fun S ↦ ?_⟩
  rcases h1.eq_bot_or_eq_top S.toSubmodule with hbot | htop
  · left
    exact Subrepresentation.toSubmodule_injective hbot
  · right
    exact Subrepresentation.toSubmodule_injective htop

/-- Concrete Hilbert-space witness for unitary Schur orthogonality: `firstCoordSubspace` and
`secondCoordSubspace` are simple `MonoidAlgebra ℂ (Multiplicative ℤ)`-modules with orthogonal
projections, `firstCoordSubspace` has nonzero self-pairing and self-equivalence, while
`firstCoordSubspace` and `secondCoordSubspace` are non-isomorphic over
`MonoidAlgebra ℂ (Multiplicative ℤ)` and pairwise orthogonal. -/
private theorem schur_orthogonality_witness :
    IsSimpleModule (MonoidAlgebra ℂ (Multiplicative ℤ))
        (subspaceRepresentation signUnitaryAction firstCoordSubspace
          firstCoordSubspace_invariant).asModule ∧
      IsSimpleModule (MonoidAlgebra ℂ (Multiplicative ℤ))
        (subspaceRepresentation signUnitaryAction secondCoordSubspace
          secondCoordSubspace_invariant).asModule ∧
      IsEmpty ((subspaceRepresentation signUnitaryAction firstCoordSubspace
          firstCoordSubspace_invariant).asModule ≃ₗ[MonoidAlgebra ℂ (Multiplicative ℤ)]
        (subspaceRepresentation signUnitaryAction secondCoordSubspace
          secondCoordSubspace_invariant).asModule) ∧
      (∀ v₁ ∈ firstCoordSubspace, ∀ v₂ ∈ secondCoordSubspace, inner ℂ v₁ v₂ = 0) ∧
      (∃ v ∈ firstCoordSubspace, inner ℂ v v ≠ 0) := by
  have he0_ne : WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)) ≠ 0 := by
    intro h0
    have h1 : (WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))).ofLp.1 = 0 := by
      rw [h0]
      rfl
    exact one_ne_zero h1
  have he1_ne : WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)) ≠ 0 := by
    intro h0
    have h1 : (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))).ofLp.2 = 0 := by
      rw [h0]
      rfl
    exact one_ne_zero h1
  have hS1 : IsSimpleModule (MonoidAlgebra ℂ (Multiplicative ℤ))
      (subspaceRepresentation signUnitaryAction firstCoordSubspace
        firstCoordSubspace_invariant).asModule :=
    isSimpleModule_span_singleton signUnitaryAction he0_ne firstCoordSubspace_invariant
  have hS2 : IsSimpleModule (MonoidAlgebra ℂ (Multiplicative ℤ))
      (subspaceRepresentation signUnitaryAction secondCoordSubspace
        secondCoordSubspace_invariant).asModule :=
    isSimpleModule_span_singleton signUnitaryAction he1_ne secondCoordSubspace_invariant
  have hEmpty : IsEmpty ((subspaceRepresentation signUnitaryAction firstCoordSubspace
        firstCoordSubspace_invariant).asModule ≃ₗ[MonoidAlgebra ℂ (Multiplicative ℤ)]
      (subspaceRepresentation signUnitaryAction secondCoordSubspace
        secondCoordSubspace_invariant).asModule) := by
    refine ⟨fun e ↦ ?_⟩
    let ρ₁ :=
      subspaceRepresentation signUnitaryAction firstCoordSubspace firstCoordSubspace_invariant
    let ρ₂ :=
      subspaceRepresentation signUnitaryAction secondCoordSubspace secondCoordSubspace_invariant
    let f : Representation.IntertwiningMap ρ₁ ρ₂ :=
      (Representation.IntertwiningMap.equivLinearMapAsModule ρ₁ ρ₂).symm e.toLinearMap
    let u₀ : firstCoordSubspace :=
      ⟨WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)), Submodule.mem_span_singleton_self _⟩
    have hu₀_ne : u₀ ≠ 0 := by
      intro hz
      exact he0_ne (congrArg Subtype.val hz)
    have hfu₀_ne : f u₀ ≠ 0 := by
      intro hfz
      have hez : e (ρ₁.asModuleEquiv.symm u₀) = 0 := hfz
      have hu₀_z : ρ₁.asModuleEquiv.symm u₀ = 0 := e.map_eq_zero_iff.mp hez
      exact hu₀_ne (ρ₁.asModuleEquiv.symm.map_eq_zero_iff.mp hu₀_z)
    let g₁ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
    have hρ₁ : ρ₁ g₁ u₀ = u₀ := by
      ext : 1
      apply WithLp.ofLp_injective 2
      ext
      · rfl
      · change ((-1 : ℂ) ^ (1 : ℤ)) * (0 : ℂ) = 0
        simp
    have hρ₂ : ρ₂ g₁ (f u₀) = -(f u₀) := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (f u₀).2
      ext : 1
      apply WithLp.ofLp_injective 2
      ext
      · have h0 : (f u₀).1.ofLp.1 = 0 := by
          rw [← hc]
          simp
        change (f u₀).1.ofLp.1 = -(f u₀).1.ofLp.1
        rw [h0, neg_zero]
      · change ((-1 : ℂ) ^ (1 : ℤ)) * (f u₀).1.ofLp.2 = -(f u₀).1.ofLp.2
        simp
    have hint := Representation.IntertwiningMap.isIntertwining ρ₁ ρ₂ f g₁ u₀
    rw [hρ₁, hρ₂] at hint
    have h2z : (2 : ℂ) • (f u₀) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hint
    have hf0 : f u₀ = 0 := (smul_eq_zero.mp h2z).resolve_left two_ne_zero
    exact hfu₀_ne hf0
  have hOrtho : ∀ v₁ ∈ firstCoordSubspace, ∀ v₂ ∈ secondCoordSubspace, inner ℂ v₁ v₂ = 0 := by
    let _ := hS1
    let _ := hS2
    have _ : secondCoordSubspace.HasOrthogonalProjection :=
      hasOrthogonalProjection_of_isClosed secondCoordSubspace
        (Submodule.isClosed_of_finiteDimensional secondCoordSubspace)
    exact inner_eq_zero_of_isEmpty_equiv signUnitaryAction firstCoordSubspace secondCoordSubspace
      firstCoordSubspace_invariant secondCoordSubspace_invariant hEmpty
  have hSelf : ∃ v ∈ firstCoordSubspace, inner ℂ v v ≠ 0 := by
    refine ⟨WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)), Submodule.mem_span_singleton_self _, ?_⟩
    exact inner_self_ne_zero.mpr he0_ne
  exact ⟨hS1, hS2, hEmpty, hOrtho, hSelf⟩

end PaperLib.RankinSelbergConvolution.MirabolicEisenstein
