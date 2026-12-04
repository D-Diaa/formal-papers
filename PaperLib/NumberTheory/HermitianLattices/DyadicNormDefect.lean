module

public import PaperLib.NumberTheory.HermitianLattices.EichlerTransvections
public import PaperLib.NumberTheory.HermitianLattices.HyperbolicPlanes
public import PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
public import PaperLib.NumberTheory.HermitianLattices.ScaleNormIdeals
public import PaperLib.NumberTheory.HermitianLattices.UnimodularGram

/-!
# Dyadic Norm–Scale Defects, Binary Planes, and Integral Hyperbolic Cancellation

This module develops the ideal-theoretic theory of dyadic norm--scale defects, binary Hermitian
planes realizing strict intermediate norm ideals, and integral hyperbolic plane cancellation over
local star rings and involutive discrete valuation rings, following R. Jacobowitz (*Hermitian
forms over local fields*, Amer. J. Math. **84** (1962), 441--465, §§2, 9--11) and G. Shimura
(*Arithmetic of Quadratic Forms*, Springer Monographs in Mathematics, 2010, §14):

1. **Dyadic norm--scale sandwich and valuation window (Jacobowitz §§2, 9--10)**:
   we bridge `ScaleNormIdeals.{scaleIdeal, normIdeal}` with `InvolutiveDvr.scaledTraceIdeal`,
   introduce `IsAdmissibleNormScalePair`, establish the dyadic wild valuation window
   `𝔪 ^ (2 * k + e) ≤ normIdeal B L ≤ 𝔪 ^ (2 * k)` when `scaleIdeal B L = 𝔪 ^ (2 * k)`, realize
   every self-adjoint intermediate norm ideal via `dyadicBinaryPlane a c`, and separate the
   `𝔪`-modular planes `dyadicBinaryPlane 0 ϖ₂` (`normIdeal = 𝔪 ^ 4`) and `dyadicBinaryPlane 2 ϖ₂`
   (`normIdeal = 𝔪 ^ 2`) over `ℤ[√-2]_{(√-2)}`.
2. **Dyadic hyperbolic plane cancellation and rank-one sharpness (Jacobowitz Theorem 9.3, §11)**:
   we bridge `HyperbolicPlanes` and `EichlerTransvections`, prove principal single-trace generation
   of `scaledTraceIdeal R (Ideal.span {c})` over involutive discrete valuation rings, deduce
   Jacobowitz's Theorem 9.3 in pure ideal form together with `k`-fold iterated cancellation for
   `iteratedHyperbolicSum`, and establish rank-one cancellation failure and norm-ideal sharpness
   over `ℤ[i]_{(1+i)}`.

## Main declarations

* `IsAdmissibleNormScalePair`, `scaledTraceIdeal_scaleIdeal_le_normIdeal`,
  `dyadic_normIdeal_window_of_scaleIdeal_even_pow`, `exists_unique_dyadic_trace_window`.
* `dyadicBinaryPlane`, `scaleIdeal_dyadicBinaryPlane_top`, `normIdeal_dyadicBinaryPlane_top`,
  `zsqrtdNegTwoUniformizer`, `zsqrtdNegTwo_strict_intermediate_planes`.
* `hermitianHyperbolicForm_eq_scaledHyperbolicForm`, `areIsometric_iff_hermitianIsometric`,
  `exists_generator_scaledTraceIdeal_span_singleton`,
  `dyadic_hyperbolic_cancellation_of_normIdeal_le`, `multiHyperbolicForm`, `iteratedHyperbolicSum`,
  `iterated_dyadic_hyperbolic_cancellation`, `gaussianDyadic_rankOne_cancellation_failure`,
  `gaussianDyadic_normIdeal_bound_sharpness`.
-/

@[expose] public section

open scoped Matrix HermitianLattices.EichlerTransvections HermitianLattices.HyperbolicPlanes
open scoped PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
open scoped HermitianLattices.ScaleNormIdeals HermitianLattices.UnimodularGram
open PaperLib.NumberTheory.HermitianLattices

namespace HermitianLattices.DyadicNormDefect

/-! ### 1. Dyadic Norm–Scale Sandwich and Strict Intermediate Norm Ideals -/

section NormScaleSandwich

/-- Admissible norm--scale ideal pair `scaledTraceIdeal R S ≤ N ∧ N ≤ S`
(`\label{def:dyadic-admissible-pair}`). -/
def IsAdmissibleNormScalePair (R : Type*) [CommRing R] [StarRing R] (N S : Ideal R) : Prop :=
  InvolutiveDvr.scaledTraceIdeal R S ≤ N ∧ N ≤ S

/-- Definitional formula for `IsAdmissibleNormScalePair` (`\label{def:dyadic-admissible-pair}`). -/
theorem isAdmissibleNormScalePair_def (R : Type*) [CommRing R] [StarRing R] (N S : Ideal R) :
    IsAdmissibleNormScalePair R N S = (InvolutiveDvr.scaledTraceIdeal R S ≤ N ∧ N ≤ S) := rfl

/-- Characterization of `IsAdmissibleNormScalePair` (`\label{def:dyadic-admissible-pair}`). -/
@[simp]
theorem isAdmissibleNormScalePair_iff {R : Type*} [CommRing R] [StarRing R] {N S : Ideal R} :
    IsAdmissibleNormScalePair R N S ↔ InvolutiveDvr.scaledTraceIdeal R S ≤ N ∧ N ≤ S := Iff.rfl

/-- `scaledTraceIdeal R I` equals the span of `{starTrace (a * s) | a : R, s ∈ I}`
(`\label{thm:dyadic-norm-scale-window}`). -/
theorem scaledTraceIdeal_eq_span_mul_starTrace (R : Type*) [CommRing R] [StarRing R]
    (I : Ideal R) :
    InvolutiveDvr.scaledTraceIdeal R I =
      Ideal.span {r : R | ∃ a : R, ∃ s ∈ I, StarAlgebra.starTrace (a * s) = r} := by
  refine le_antisymm ?_ ?_
  · rw [InvolutiveDvr.scaledTraceIdeal_def, Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact Ideal.subset_span ⟨1, s, hs, by rw [one_mul]⟩
  · rw [Ideal.span_le]
    rintro _ ⟨a, s, hs, rfl⟩
    exact InvolutiveDvr.starTrace_mem_scaledTraceIdeal (I.mul_mem_left a hs)

section SandwichLemmas

variable {R M M₁ M₂ : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- Lower polarization trace bound `scaledTraceIdeal R (scaleIdeal B L) ≤ normIdeal B L`
(`\label{thm:dyadic-norm-scale-window}`). -/
theorem scaledTraceIdeal_scaleIdeal_le {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm)
    (L : Submodule R M) :
    InvolutiveDvr.scaledTraceIdeal R (ScaleNormIdeals.scaleIdeal B L) ≤
      ScaleNormIdeals.normIdeal B L := by
  rw [scaledTraceIdeal_eq_span_mul_starTrace]
  exact ScaleNormIdeals.trace_mul_scaleIdeal_le_normIdeal hB L

/-- **Norm--Scale Polarization Sandwich** (Jacobowitz 1962, §2,
`\label{thm:dyadic-norm-scale-window}`). -/
theorem scaledTraceIdeal_scaleIdeal_le_normIdeal {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm)
    (L : Submodule R M) :
    InvolutiveDvr.scaledTraceIdeal R (ScaleNormIdeals.scaleIdeal B L) ≤
        ScaleNormIdeals.normIdeal B L ∧
      ScaleNormIdeals.normIdeal B L ≤ ScaleNormIdeals.scaleIdeal B L :=
  ⟨scaledTraceIdeal_scaleIdeal_le hB L, ScaleNormIdeals.normIdeal_le_scaleIdeal B L⟩

/-- Every Hermitian lattice `(B, L)` yields an admissible norm--scale pair
(`\label{thm:dyadic-norm-scale-window}`). -/
theorem isAdmissibleNormScalePair_normIdeal_scaleIdeal {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm)
    (L : Submodule R M) :
    IsAdmissibleNormScalePair R (ScaleNormIdeals.normIdeal B L) (ScaleNormIdeals.scaleIdeal B L) :=
  scaledTraceIdeal_scaleIdeal_le_normIdeal hB L

/-- `(⊥, ⊥)` is an admissible norm--scale pair (`\label{thm:dyadic-norm-scale-window}`). -/
theorem isAdmissibleNormScalePair_bot : IsAdmissibleNormScalePair R ⊥ ⊥ := by
  rw [isAdmissibleNormScalePair_iff, InvolutiveDvr.scaledTraceIdeal_bot]
  exact ⟨le_rfl, le_rfl⟩

/-- `(scaledTraceIdeal R I, I)` is admissible over any involutive DVR
(`\label{thm:dyadic-norm-scale-window}`). -/
theorem isAdmissibleNormScalePair_scaledTraceIdeal_self [IsDomain R] [IsDiscreteValuationRing R]
    (I : Ideal R) : IsAdmissibleNormScalePair R (InvolutiveDvr.scaledTraceIdeal R I) I :=
  ⟨le_rfl, InvolutiveDvr.scaledTraceIdeal_le_self I⟩

/-- `(I, I)` is admissible over any involutive DVR (`\label{thm:dyadic-norm-scale-window}`). -/
theorem isAdmissibleNormScalePair_self [IsDomain R] [IsDiscreteValuationRing R] (I : Ideal R) :
    IsAdmissibleNormScalePair R I I :=
  ⟨InvolutiveDvr.scaledTraceIdeal_le_self I, le_rfl⟩

/-- Binary suprema preserve `IsAdmissibleNormScalePair` (`\label{thm:dyadic-norm-scale-window}`). -/
theorem IsAdmissibleNormScalePair.sup {N₁ S₁ N₂ S₂ : Ideal R}
    (h₁ : IsAdmissibleNormScalePair R N₁ S₁) (h₂ : IsAdmissibleNormScalePair R N₂ S₂) :
    IsAdmissibleNormScalePair R (N₁ ⊔ N₂) (S₁ ⊔ S₂) := by
  rw [isAdmissibleNormScalePair_iff, InvolutiveDvr.scaledTraceIdeal_sup]
  exact ⟨sup_le_sup h₁.1 h₂.1, sup_le_sup h₁.2 h₂.2⟩

/-- `HermitianIsometric` preserves `scaleIdeal · ⊤` (`\label{thm:dyadic-norm-scale-window}`). -/
theorem hermitianIsometric_scaleIdeal_top_eq
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (hiso : UnimodularGram.HermitianIsometric B₁ B₂) :
    ScaleNormIdeals.scaleIdeal B₁ ⊤ = ScaleNormIdeals.scaleIdeal B₂ ⊤ := by
  rw [UnimodularGram.hermitianIsometric_def] at hiso
  obtain ⟨e, he⟩ := hiso
  have htop : (⊤ : Submodule R M₁).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  rw [← ScaleNormIdeals.scaleIdeal_map_linearEquiv e he ⊤, htop]

/-- `HermitianIsometric` preserves `normIdeal · ⊤` (`\label{thm:dyadic-norm-scale-window}`). -/
theorem hermitianIsometric_normIdeal_top_eq
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (hiso : UnimodularGram.HermitianIsometric B₁ B₂) :
    ScaleNormIdeals.normIdeal B₁ ⊤ = ScaleNormIdeals.normIdeal B₂ ⊤ := by
  rw [UnimodularGram.hermitianIsometric_def] at hiso
  obtain ⟨e, he⟩ := hiso
  have htop : (⊤ : Submodule R M₁).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearEquiv.range]
  rw [← ScaleNormIdeals.normIdeal_map_linearEquiv e he ⊤, htop]

/-- `HermitianIsometric` preserves both `scaleIdeal` and `normIdeal`
(`\label{thm:dyadic-norm-scale-window}`). -/
theorem hermitianIsometric_scaleIdeal_and_normIdeal_eq
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R}
    (hiso : UnimodularGram.HermitianIsometric B₁ B₂) :
    ScaleNormIdeals.scaleIdeal B₁ ⊤ = ScaleNormIdeals.scaleIdeal B₂ ⊤ ∧
      ScaleNormIdeals.normIdeal B₁ ⊤ = ScaleNormIdeals.normIdeal B₂ ⊤ :=
  ⟨hermitianIsometric_scaleIdeal_top_eq hiso, hermitianIsometric_normIdeal_top_eq hiso⟩

/-- **Dyadic Wild Valuation Window**: when `scaledTraceIdeal R ⊤ = 𝔪 ^ e` and
`scaleIdeal B L = 𝔪 ^ (2 * k)`, `𝔪 ^ (2 * k + e) ≤ normIdeal B L ≤ 𝔪 ^ (2 * k)`
(`\label{thm:dyadic-norm-scale-window}`). -/
theorem dyadic_normIdeal_window_of_scaleIdeal_even_pow [IsDomain R] [IsDiscreteValuationRing R]
    {e k : ℕ} (htr : InvolutiveDvr.scaledTraceIdeal R ⊤ = IsLocalRing.maximalIdeal R ^ e)
    {B : M →ₗ⋆[R] M →ₗ[R] R} (hB : B.IsSymm) {L : Submodule R M}
    (hscale : ScaleNormIdeals.scaleIdeal B L = IsLocalRing.maximalIdeal R ^ (2 * k)) :
    IsLocalRing.maximalIdeal R ^ (2 * k + e) ≤ ScaleNormIdeals.normIdeal B L ∧
      ScaleNormIdeals.normIdeal B L ≤ IsLocalRing.maximalIdeal R ^ (2 * k) := by
  refine ⟨?_, hscale ▸ ScaleNormIdeals.normIdeal_le_scaleIdeal B L⟩
  have hlow := scaledTraceIdeal_scaleIdeal_le hB L
  rwa [hscale, InvolutiveDvr.scaledTraceIdeal_maximalIdeal_even_pow, htr, ← pow_add] at hlow

/-- Unconditional dyadic trace-exponent valuation window for `IsDyadicRamifiedDvr R`
(`\label{thm:dyadic-norm-scale-window}`). -/
theorem exists_unique_dyadic_trace_window [IsDomain R] [IsDiscreteValuationRing R]
    (hR : InvolutiveDvr.IsDyadicRamifiedDvr R) :
    ∃! e : ℕ, 1 ≤ e ∧ InvolutiveDvr.scaledTraceIdeal R ⊤ = IsLocalRing.maximalIdeal R ^ e ∧
      ∀ (k : ℕ) {B : M →ₗ⋆[R] M →ₗ[R] R} (_ : B.IsSymm) {L : Submodule R M},
        ScaleNormIdeals.scaleIdeal B L = IsLocalRing.maximalIdeal R ^ (2 * k) →
          IsLocalRing.maximalIdeal R ^ (2 * k + e) ≤ ScaleNormIdeals.normIdeal B L ∧
            ScaleNormIdeals.normIdeal B L ≤ IsLocalRing.maximalIdeal R ^ (2 * k) := by
  obtain ⟨e, ⟨he1, htr, _⟩, huniq⟩ := hR.exists_unique_trace_exponent
  refine ⟨e, ⟨he1, htr, fun k _ hB _ hscale ↦
    dyadic_normIdeal_window_of_scaleIdeal_even_pow htr hB hscale⟩, fun e' ⟨he1', htr', _⟩ ↦
    huniq e' ⟨he1', htr', fun k ↦ by
      rw [InvolutiveDvr.scaledTraceIdeal_maximalIdeal_even_pow, htr', ← pow_add]⟩⟩

end SandwichLemmas

end NormScaleSandwich

section DyadicBinaryPlanes

/-- Dyadic binary Hermitian plane `A(a, c, 0) := HyperbolicPlanes.binaryHermitianForm a c 0`
(`\label{def:dyadic-binary-plane}`). -/
def dyadicBinaryPlane {R : Type*} [CommRing R] [StarRing R] (a c : R) :
    (R × R) →ₗ⋆[R] (R × R) →ₗ[R] R :=
  HyperbolicPlanes.binaryHermitianForm a c 0

/-- Definitional formula for `dyadicBinaryPlane` (`\label{def:dyadic-binary-plane}`). -/
theorem dyadicBinaryPlane_def {R : Type*} [CommRing R] [StarRing R] (a c : R) :
    dyadicBinaryPlane a c = HyperbolicPlanes.binaryHermitianForm a c 0 := rfl

/-- Pointwise evaluation formula for `dyadicBinaryPlane` (`\label{def:dyadic-binary-plane}`). -/
@[simp]
theorem dyadicBinaryPlane_apply {R : Type*} [CommRing R] [StarRing R] (a c : R) (x y : R × R) :
    dyadicBinaryPlane a c x y =
      star x.1 * a * y.1 + star x.1 * c * y.2 + star x.2 * star c * y.1 := by
  rw [dyadicBinaryPlane_def, HyperbolicPlanes.binaryHermitianForm_apply, mul_zero, zero_mul,
    add_zero]

/-- `dyadicBinaryPlane 0 c = HyperbolicPlanes.hermitianHyperbolicForm c`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem dyadicBinaryPlane_zero_left {R : Type*} [CommRing R] [StarRing R] (c : R) :
    dyadicBinaryPlane 0 c = HyperbolicPlanes.hermitianHyperbolicForm c :=
  (HyperbolicPlanes.hermitianHyperbolicForm_eq_binaryHermitianForm c).symm

/-- `(dyadicBinaryPlane a c).IsSymm ↔ IsSelfAdjoint a`
(`\label{thm:dyadic-binary-plane-separation}`). -/
@[scoped simp]
theorem isSymm_dyadicBinaryPlane_iff {R : Type*} [CommRing R] [StarRing R] (a c : R) :
    (dyadicBinaryPlane a c).IsSymm ↔ IsSelfAdjoint a := by
  rw [dyadicBinaryPlane_def, HyperbolicPlanes.isSymm_binaryHermitianForm_iff]
  exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, IsSelfAdjoint.zero R⟩⟩

/-- `dyadicBinaryPlane a c` is Hermitian when `IsSelfAdjoint a`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem isSymm_dyadicBinaryPlane {R : Type*} [CommRing R] [StarRing R] {a : R}
    (ha : IsSelfAdjoint a) (c : R) : (dyadicBinaryPlane a c).IsSymm :=
  (isSymm_dyadicBinaryPlane_iff a c).mpr ha

/-- Gram matrix of `dyadicBinaryPlane a c` on `stdProdBasis R`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem gramMatrix_dyadicBinaryPlane {R : Type*} [CommRing R] [StarRing R] (a c : R) :
    UnimodularGram.gramMatrix (HyperbolicPlanes.stdProdBasis R) (dyadicBinaryPlane a c) =
      Matrix.of ![![a, c], ![star c, 0]] := by
  rw [UnimodularGram.gramMatrix_def, dyadicBinaryPlane_def,
    HyperbolicPlanes.toMatrix_binaryHermitianForm]

/-- Gram determinant `-StarAlgebra.starNorm c` of `dyadicBinaryPlane a c`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem det_gramMatrix_dyadicBinaryPlane {R : Type*} [CommRing R] [StarRing R] (a c : R) :
    (UnimodularGram.gramMatrix (HyperbolicPlanes.stdProdBasis R) (dyadicBinaryPlane a c)).det =
      -StarAlgebra.starNorm c := by
  rw [UnimodularGram.gramMatrix_def, dyadicBinaryPlane_def,
    HyperbolicPlanes.det_toMatrix_binaryHermitianForm, mul_zero, zero_sub]

/-- `dyadicBinaryPlane a c` is unimodular when `IsSelfAdjoint a` and `IsUnit c`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem isUnimodularBasis_dyadicBinaryPlane {R : Type*} [CommRing R] [StarRing R] {a c : R}
    (ha : IsSelfAdjoint a) (hc : IsUnit c) :
    UnimodularGram.IsUnimodularBasis (HyperbolicPlanes.stdProdBasis R)
      (dyadicBinaryPlane a c) := by
  rw [UnimodularGram.isUnimodularBasis_iff, isSymm_dyadicBinaryPlane_iff,
    det_gramMatrix_dyadicBinaryPlane]
  exact ⟨ha, (InvolutiveDvr.isUnit_starNorm_iff.mpr hc).neg⟩

/-- Over any involutive DVR `R`, `Ideal.span {c} = Ideal.span {star c}`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem span_singleton_eq_span_singleton_star {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [StarRing R] (c : R) :
    Ideal.span {c} = Ideal.span {star c} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem, ← InvolutiveDvr.star_mem_ideal_iff]
    exact Ideal.subset_span rfl
  · rw [Ideal.span_singleton_le_iff_mem, InvolutiveDvr.star_mem_ideal_iff]
    exact Ideal.subset_span rfl

/-- Exact scale ideal `scaleIdeal (dyadicBinaryPlane a c) ⊤ = Ideal.span {c}`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem scaleIdeal_dyadicBinaryPlane_top {R : Type*} [CommRing R] [StarRing R] {a c : R}
    (hc : Ideal.span {c} = Ideal.span {star c}) (hac : Ideal.span {a} ≤ Ideal.span {c}) :
    ScaleNormIdeals.scaleIdeal (dyadicBinaryPlane a c) ⊤ = Ideal.span {c} := by
  refine le_antisymm ?_ ?_
  · rw [ScaleNormIdeals.scaleIdeal_le_iff]
    intro x _ y _
    rw [dyadicBinaryPlane_apply]
    have h₁ : star x.1 * a * y.1 ∈ Ideal.span {c} :=
      (by ring : star x.1 * a * y.1 = (star x.1 * y.1) * a) ▸
        Ideal.mul_mem_left _ _ (hac (Ideal.subset_span rfl))
    have h₂ : star x.1 * c * y.2 ∈ Ideal.span {c} :=
      (by ring : star x.1 * c * y.2 = (star x.1 * y.2) * c) ▸
        Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    have h₃ : star x.2 * star c * y.1 ∈ Ideal.span {c} :=
      (by ring : star x.2 * star c * y.1 = (star x.2 * y.1) * star c) ▸
        Ideal.mul_mem_left _ _ (hc.symm ▸ Ideal.subset_span rfl)
    exact add_mem (add_mem h₁ h₂) h₃
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem := ScaleNormIdeals.apply_mem_scaleIdeal (dyadicBinaryPlane a c)
      (Submodule.mem_top : ((1 : R), (0 : R)) ∈ ⊤) (Submodule.mem_top : ((0 : R), (1 : R)) ∈ ⊤)
    have hev : dyadicBinaryPlane a c (1, 0) (0, 1) = c := by
      simp only [dyadicBinaryPlane_apply, star_one, star_zero, mul_zero, zero_mul, one_mul,
        mul_one, add_zero, zero_add]
    rwa [hev] at hmem

/-- Over an involutive DVR `R`, `Ideal.span {a} ≤ Ideal.span {c}` implies
`scaleIdeal (dyadicBinaryPlane a c) ⊤ = Ideal.span {c}`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem scaleIdeal_dyadicBinaryPlane_dvr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [StarRing R] {a c : R} (hac : Ideal.span {a} ≤ Ideal.span {c}) :
    ScaleNormIdeals.scaleIdeal (dyadicBinaryPlane a c) ⊤ = Ideal.span {c} :=
  scaleIdeal_dyadicBinaryPlane_top (span_singleton_eq_span_singleton_star c) hac

/-- Exact norm ideal `normIdeal (dyadicBinaryPlane a c) ⊤ =
Ideal.span {a} ⊔ scaledTraceIdeal R (Ideal.span {c})`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem normIdeal_dyadicBinaryPlane_top {R : Type*} [CommRing R] [StarRing R] (a c : R) :
    ScaleNormIdeals.normIdeal (dyadicBinaryPlane a c) ⊤ =
      Ideal.span {a} ⊔ InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) := by
  have ha_mem : a ∈ ScaleNormIdeals.normIdeal (dyadicBinaryPlane a c) ⊤ := by
    have h0 := ScaleNormIdeals.self_mem_normIdeal (dyadicBinaryPlane a c)
      (Submodule.mem_top : ((1 : R), (0 : R)) ∈ ⊤)
    have hev0 : dyadicBinaryPlane a c (1, 0) (1, 0) = a := by
      simp only [dyadicBinaryPlane_apply, star_one, star_zero, one_mul, mul_one, mul_zero,
        zero_mul, add_zero]
    rwa [hev0] at h0
  refine le_antisymm ?_ (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ha_mem) ?_)
  · rw [ScaleNormIdeals.normIdeal_le_iff]
    intro x _
    rw [dyadicBinaryPlane_def, HyperbolicPlanes.binaryHermitianForm_self, mul_zero, add_zero]
    refine Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) ?_
    rw [InvolutiveDvr.scaledTraceIdeal_span_singleton]
    exact Ideal.subset_span ⟨star x.1 * x.2, congrArg StarAlgebra.starTrace (by ring)⟩
  · rw [InvolutiveDvr.scaledTraceIdeal_span_singleton, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    have h1r := ScaleNormIdeals.self_mem_normIdeal (dyadicBinaryPlane a c)
      (Submodule.mem_top : ((1 : R), r) ∈ ⊤)
    have heval : dyadicBinaryPlane a c (1, r) (1, r) = a + StarAlgebra.starTrace (r * c) := by
      rw [dyadicBinaryPlane_apply, StarAlgebra.starTrace_apply, star_one, star_mul]
      ring
    rw [heval] at h1r
    have hsub := (ScaleNormIdeals.normIdeal (dyadicBinaryPlane a c) ⊤).sub_mem h1r ha_mem
    rwa [add_sub_cancel_left] at hsub

/-- Realization of any admissible principal norm ideal `Ideal.span {a}` via `dyadicBinaryPlane a c`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem normIdeal_dyadicBinaryPlane_of_admissible {R : Type*} [CommRing R] [StarRing R] {a c : R}
    (htr : InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) ≤ Ideal.span {a}) :
    ScaleNormIdeals.normIdeal (dyadicBinaryPlane a c) ⊤ = Ideal.span {a} := by
  rw [normIdeal_dyadicBinaryPlane_top, sup_eq_left.mpr htr]

/-- Admissibility of `(Ideal.span {a} ⊔ scaledTraceIdeal R (Ideal.span {c}), Ideal.span {c})`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem isAdmissibleNormScalePair_dyadicBinaryPlane {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [StarRing R] {a c : R} (ha : IsSelfAdjoint a)
    (hac : Ideal.span {a} ≤ Ideal.span {c}) :
    IsAdmissibleNormScalePair R
      (Ideal.span {a} ⊔ InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c})) (Ideal.span {c}) := by
  rw [← normIdeal_dyadicBinaryPlane_top, ← scaleIdeal_dyadicBinaryPlane_dvr hac]
  exact isAdmissibleNormScalePair_normIdeal_scaleIdeal (isSymm_dyadicBinaryPlane ha c) ⊤

/-- Injectivity of `n ↦ maximalIdeal R ^ n` in a DVR (`\label{thm:dyadic-binary-plane-separation}`).
-/
theorem maximalIdeal_pow_injective (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    Function.Injective (fun n : ℕ ↦ IsLocalRing.maximalIdeal R ^ n) := by
  intro m n heq
  change IsLocalRing.maximalIdeal R ^ m = IsLocalRing.maximalIdeal R ^ n at heq
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton,
    ← IsDiscreteValuationRing.addVal_eq_iff_associated, hϖ.addVal_pow, hϖ.addVal_pow] at heq
  exact Nat.cast_inj.mp heq

/-- Strict antitonicity of `n ↦ maximalIdeal R ^ n` in a DVR
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem maximalIdeal_pow_strictAnti (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] :
    StrictAnti (fun n : ℕ ↦ IsLocalRing.maximalIdeal R ^ n) :=
  fun _ _ hmn ↦ lt_of_le_of_ne (Ideal.pow_le_pow_right hmn.le) fun heq ↦
    hmn.ne' (maximalIdeal_pow_injective R heq)

/-- Uniformizer `ϖ₂ = √-2` in `ℤ[√-2]_{(√-2)}` (`\label{def:dyadic-binary-plane}`). -/
noncomputable def zsqrtdNegTwoUniformizer :
    InvolutiveDvr.StarAtPrime (InvolutiveDvr.zsqrtdRamifiedIdeal 2)
      (InvolutiveDvr.zsqrtdRamifiedIdeal_comap_star 2) :=
  algebraMap (Zsqrtd (-((2 : ℕ) : ℤ))) _ Zsqrtd.sqrtd

/-- Definitional formula for `zsqrtdNegTwoUniformizer` (`\label{def:dyadic-binary-plane}`). -/
theorem zsqrtdNegTwoUniformizer_def :
    zsqrtdNegTwoUniformizer =
      algebraMap (Zsqrtd (-((2 : ℕ) : ℤ)))
        (InvolutiveDvr.StarAtPrime (InvolutiveDvr.zsqrtdRamifiedIdeal 2)
          (InvolutiveDvr.zsqrtdRamifiedIdeal_comap_star 2)) Zsqrtd.sqrtd := rfl

/-- `maximalIdeal` of `ℤ[√-2]_{(√-2)}` is generated by `zsqrtdNegTwoUniformizer`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem maximalIdeal_zsqrtdNegTwo_eq_span :
    IsLocalRing.maximalIdeal
        (InvolutiveDvr.StarAtPrime (InvolutiveDvr.zsqrtdRamifiedIdeal 2)
          (InvolutiveDvr.zsqrtdRamifiedIdeal_comap_star 2)) =
      Ideal.span {zsqrtdNegTwoUniformizer} := by
  let P := InvolutiveDvr.zsqrtdRamifiedIdeal 2
  let R₂ := InvolutiveDvr.StarAtPrime P (InvolutiveDvr.zsqrtdRamifiedIdeal_comap_star 2)
  refine (IsLocalization.AtPrime.map_eq_maximalIdeal P R₂).symm.trans ?_
  refine (congrArg (Ideal.map (algebraMap (Zsqrtd (-((2 : ℕ) : ℤ))) R₂))
    (InvolutiveDvr.zsqrtdRamifiedIdeal_def 2)).trans ?_
  rw [Ideal.map_span, Set.image_singleton, zsqrtdNegTwoUniformizer_def]

/-- `zsqrtdNegTwoUniformizer` is irreducible in `ℤ[√-2]_{(√-2)}`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem irreducible_zsqrtdNegTwoUniformizer : Irreducible zsqrtdNegTwoUniformizer := by
  let R₂ := InvolutiveDvr.StarAtPrime (InvolutiveDvr.zsqrtdRamifiedIdeal 2)
    (InvolutiveDvr.zsqrtdRamifiedIdeal_comap_star 2)
  have hne : zsqrtdNegTwoUniformizer ≠ 0 := fun h0 ↦ by
    have hmax : IsLocalRing.maximalIdeal R₂ = ⊥ := by
      rw [maximalIdeal_zsqrtdNegTwo_eq_span, h0, Ideal.span_singleton_zero]
    exact IsDiscreteValuationRing.not_a_field R₂ hmax
  exact IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal zsqrtdNegTwoUniformizer hne
    maximalIdeal_zsqrtdNegTwo_eq_span

/-- In `ℤ[√-2]_{(√-2)}`, `Ideal.span {2} = Ideal.span {zsqrtdNegTwoUniformizer} ^ 2`
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem span_two_zsqrtdNegTwo_eq_sq :
    let R₂ := InvolutiveDvr.StarAtPrime (InvolutiveDvr.zsqrtdRamifiedIdeal 2)
      (InvolutiveDvr.zsqrtdRamifiedIdeal_comap_star 2)
    Ideal.span {(2 : R₂)} = Ideal.span {zsqrtdNegTwoUniformizer} ^ 2 := by
  intro R₂
  let A₂ := Zsqrtd (-((2 : ℕ) : ℤ))
  have h2_eq : (2 : R₂) = -(zsqrtdNegTwoUniformizer ^ 2) := by
    rw [zsqrtdNegTwoUniformizer_def, ← map_ofNat (algebraMap A₂ R₂) 2, ← map_pow, ← map_neg]
    exact congrArg (algebraMap A₂ R₂) (by decide)
  rw [h2_eq, Ideal.span_singleton_neg, Ideal.span_singleton_pow]

/-- **Dyadic Wild Strict-Intermediate Separation on `ℤ[√-2]_{(√-2)}`** (Jacobowitz 1962, §§9--10):
`dyadicBinaryPlane 0 ϖ₂` and `dyadicBinaryPlane 2 ϖ₂` share scale `𝔪` and determinant
`-starNorm ϖ₂`, yet have norm ideals `𝔪 ^ 4 < 𝔪 ^ 2 < 𝔪` and are non-isometric
(`\label{thm:dyadic-binary-plane-separation}`). -/
theorem zsqrtdNegTwo_strict_intermediate_planes :
    let R₂ := InvolutiveDvr.StarAtPrime (InvolutiveDvr.zsqrtdRamifiedIdeal 2)
      (InvolutiveDvr.zsqrtdRamifiedIdeal_comap_star 2)
    let 𝔪 := IsLocalRing.maximalIdeal R₂
    ScaleNormIdeals.scaleIdeal (dyadicBinaryPlane (0 : R₂) zsqrtdNegTwoUniformizer) ⊤ = 𝔪 ∧
      ScaleNormIdeals.scaleIdeal (dyadicBinaryPlane (2 : R₂) zsqrtdNegTwoUniformizer) ⊤ = 𝔪 ∧
      ScaleNormIdeals.normIdeal (dyadicBinaryPlane (0 : R₂) zsqrtdNegTwoUniformizer) ⊤ = 𝔪 ^ 4 ∧
      ScaleNormIdeals.normIdeal (dyadicBinaryPlane (2 : R₂) zsqrtdNegTwoUniformizer) ⊤ = 𝔪 ^ 2 ∧
      (𝔪 ^ 4 < 𝔪 ^ 2 ∧ 𝔪 ^ 2 < 𝔪) ∧
      ¬ UnimodularGram.HermitianIsometric
          (dyadicBinaryPlane (0 : R₂) zsqrtdNegTwoUniformizer)
          (dyadicBinaryPlane (2 : R₂) zsqrtdNegTwoUniformizer) := by
  intro R₂ 𝔪
  have hmax : 𝔪 = Ideal.span {zsqrtdNegTwoUniformizer} := maximalIdeal_zsqrtdNegTwo_eq_span
  have h2_sq : Ideal.span {(2 : R₂)} = 𝔪 ^ 2 := by rw [hmax, span_two_zsqrtdNegTwo_eq_sq]
  have h2_le : Ideal.span {(2 : R₂)} ≤ Ideal.span {zsqrtdNegTwoUniformizer} := by
    rw [h2_sq, ← hmax]
    exact Ideal.pow_le_self (by decide : 2 ≠ 0)
  have htr4 : InvolutiveDvr.scaledTraceIdeal R₂ 𝔪 = 𝔪 ^ 4 :=
    InvolutiveDvr.scaledTraceIdeal_maximalIdeal_zsqrtdNegTwo.1
  have hs0 : ScaleNormIdeals.scaleIdeal
      (dyadicBinaryPlane (0 : R₂) zsqrtdNegTwoUniformizer) ⊤ = 𝔪 := by
    rw [scaleIdeal_dyadicBinaryPlane_dvr (by simp), ← hmax]
  have hs2 : ScaleNormIdeals.scaleIdeal
      (dyadicBinaryPlane (2 : R₂) zsqrtdNegTwoUniformizer) ⊤ = 𝔪 := by
    rw [scaleIdeal_dyadicBinaryPlane_dvr h2_le, ← hmax]
  have hn0 : ScaleNormIdeals.normIdeal
      (dyadicBinaryPlane (0 : R₂) zsqrtdNegTwoUniformizer) ⊤ = 𝔪 ^ 4 := by
    rw [normIdeal_dyadicBinaryPlane_top, Ideal.span_singleton_zero, bot_sup_eq, ← hmax, htr4]
  have hn2 : ScaleNormIdeals.normIdeal
      (dyadicBinaryPlane (2 : R₂) zsqrtdNegTwoUniformizer) ⊤ = 𝔪 ^ 2 := by
    rw [normIdeal_dyadicBinaryPlane_top, h2_sq, ← hmax, htr4,
      sup_eq_left.mpr (Ideal.pow_le_pow_right (by omega : 2 ≤ 4))]
  have hlt42 : 𝔪 ^ 4 < 𝔪 ^ 2 := maximalIdeal_pow_strictAnti R₂ (by omega : 2 < 4)
  have hlt21 : 𝔪 ^ 2 < 𝔪 := by
    simpa only [pow_one] using maximalIdeal_pow_strictAnti R₂ (by omega : 1 < 2)
  refine ⟨hs0, hs2, hn0, hn2, ⟨hlt42, hlt21⟩, fun hiso ↦ ?_⟩
  exact ne_of_lt hlt42 (hn0.symm.trans ((hermitianIsometric_normIdeal_top_eq hiso).trans hn2))

end DyadicBinaryPlanes

/-! ### 2. Dyadic Hyperbolic Plane Cancellation and Failure of Rank-One Cancellation -/

section HyperbolicBridgesAndCancellation

/-- `HyperbolicPlanes.hermitianHyperbolicForm c = EichlerTransvections.scaledHyperbolicForm c`
(`\label{prop:dyadic-hyperbolic-bridges}`). -/
theorem hermitianHyperbolicForm_eq_scaledHyperbolicForm {R : Type*} [CommRing R] [StarRing R]
    (c : R) :
    HyperbolicPlanes.hermitianHyperbolicForm c = EichlerTransvections.scaledHyperbolicForm c :=
  LinearMap.ext₂ fun x y ↦ by
    rw [HyperbolicPlanes.hermitianHyperbolicForm_apply,
      EichlerTransvections.scaledHyperbolicForm_apply]

/-- Equivalence `HyperbolicPlanes.AreIsometric ↔ UnimodularGram.HermitianIsometric`
(`\label{prop:dyadic-hyperbolic-bridges}`). -/
theorem areIsometric_iff_hermitianIsometric {R M₁ M₂ : Type*} [CommRing R] [StarRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {B₁ : M₁ →ₗ⋆[R] M₁ →ₗ[R] R} {B₂ : M₂ →ₗ⋆[R] M₂ →ₗ[R] R} :
    HyperbolicPlanes.AreIsometric B₁ B₂ ↔ UnimodularGram.HermitianIsometric B₁ B₂ :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e, he⟩, fun ⟨e, he⟩ ↦ ⟨e, he⟩⟩

/-- `HyperbolicPlanes.rankOne a = UnimodularGram.rankOneHermitian a`
(`\label{prop:dyadic-hyperbolic-bridges}`). -/
theorem rankOne_eq_rankOneHermitian {R : Type*} [CommRing R] [StarRing R] (a : R) :
    HyperbolicPlanes.rankOne a = UnimodularGram.rankOneHermitian a :=
  LinearMap.ext₂ fun _ _ ↦ rfl

/-- `HyperbolicPlanes.rankOne a = EichlerTransvections.rankOneHermitianForm a`
(`\label{prop:dyadic-hyperbolic-bridges}`). -/
theorem rankOne_eq_rankOneHermitianForm {R : Type*} [CommRing R] [StarRing R] (a : R) :
    HyperbolicPlanes.rankOne a = EichlerTransvections.rankOneHermitianForm a :=
  LinearMap.ext₂ fun _ _ ↦ rfl

/-- `normIdeal (hermitianHyperbolicForm c) ⊤ = scaledTraceIdeal R (Ideal.span {c})`
(`\label{prop:dyadic-hyperbolic-bridges}`). -/
theorem normIdeal_hermitianHyperbolicForm_top {R : Type*} [CommRing R] [StarRing R] (c : R) :
    ScaleNormIdeals.normIdeal (HyperbolicPlanes.hermitianHyperbolicForm c) ⊤ =
      InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) := by
  rw [← dyadicBinaryPlane_zero_left, normIdeal_dyadicBinaryPlane_top, Ideal.span_singleton_zero,
    bot_sup_eq]

/-- Over an involutive DVR, `scaleIdeal (hermitianHyperbolicForm c) ⊤ = Ideal.span {c}`
(`\label{prop:dyadic-hyperbolic-bridges}`). -/
theorem scaleIdeal_hermitianHyperbolicForm_top_dvr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [StarRing R] (c : R) :
    ScaleNormIdeals.scaleIdeal (HyperbolicPlanes.hermitianHyperbolicForm c) ⊤ = Ideal.span {c} := by
  rw [← dyadicBinaryPlane_zero_left]
  exact scaleIdeal_dyadicBinaryPlane_dvr (by simp)

/-- Over any involutive DVR `R`, `star c = u_c * c` for a unit `u_c : Rˣ`
(`\label{prop:dyadic-hyperbolic-bridges}`). -/
theorem exists_unit_star_eq_mul_of_dvr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [StarRing R] (c : R) :
    ∃ u_c : Rˣ, star c = (u_c : R) * c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨1, by simp⟩
  · have hass : Associated c (star c) := by
      rw [← IsDiscreteValuationRing.addVal_eq_iff_associated, InvolutiveDvr.addVal_star]
    obtain ⟨u, hu⟩ := hass
    exact ⟨u, by rw [← hu, mul_comm]⟩

/-- Self-adjoint elements of a trace-generated principal scaled trace ideal are single traces
(`\label{prop:dyadic-hyperbolic-bridges}`). -/
theorem exists_starTrace_mul_of_principal_scaledTraceIdeal {R : Type*} [CommRing R] [IsDomain R]
    [StarRing R] {c r₀ x : R}
    (hgen : InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) =
      Ideal.span {StarAlgebra.starTrace (r₀ * c)})
    (hsa : IsSelfAdjoint x) (hx : x ∈ InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c})) :
    ∃ γ : R, x = StarAlgebra.starTrace (γ * c) := by
  let t₀ := StarAlgebra.starTrace (r₀ * c)
  rw [hgen, Ideal.mem_span_singleton] at hx
  obtain ⟨q, rfl⟩ := hx
  rcases eq_or_ne t₀ 0 with ht₀ | ht₀
  · refine ⟨0, ?_⟩
    change t₀ * q = StarAlgebra.starTrace (0 * c)
    rw [ht₀, zero_mul, zero_mul, map_zero]
  · have ht₀_sa : star t₀ = t₀ := (StarAlgebra.isSelfAdjoint_starTrace (r₀ * c)).star_eq
    have hq_sa : IsSelfAdjoint q := by
      rw [isSelfAdjoint_iff]
      apply mul_left_cancel₀ ht₀
      have hprod : star (t₀ * q) = t₀ * q := hsa.star_eq
      rw [star_mul, ht₀_sa, mul_comm] at hprod
      exact hprod
    refine ⟨q * r₀, ?_⟩
    rw [(by ring : (q * r₀) * c = q * (r₀ * c)),
      EichlerTransvections.starTrace_mul_of_isSelfAdjoint hq_sa (r₀ * c), mul_comm]

/-- Over any involutive DVR `R`, `scaledTraceIdeal R (Ideal.span {c})` is generated by a single
trace `starTrace (r₀ * c)` (`\label{prop:dyadic-hyperbolic-bridges}`). -/
theorem exists_generator_scaledTraceIdeal_span_singleton {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [StarRing R] (c : R) :
    ∃ r₀ : R, InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) =
      Ideal.span {StarAlgebra.starTrace (r₀ * c)} := by
  let J := InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c})
  rcases eq_or_ne J ⊥ with hbot | hne
  · refine ⟨0, ?_⟩
    rw [show InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) = ⊥ from hbot, zero_mul, map_zero,
      Ideal.span_singleton_zero]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hϖ
    have hJn : J = IsLocalRing.maximalIdeal R ^ n := by
      rw [hn, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    have hex_not : ∃ r₀ : R,
        StarAlgebra.starTrace (r₀ * c) ∉ IsLocalRing.maximalIdeal R ^ (n + 1) := by
      by_contra hall
      push Not at hall
      have hle : J ≤ IsLocalRing.maximalIdeal R ^ (n + 1) := by
        rw [show J = InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) from rfl,
          InvolutiveDvr.scaledTraceIdeal_span_singleton, Ideal.span_le]
        rintro _ ⟨r, rfl⟩
        exact hall r
      rw [hJn] at hle
      exact not_le_of_gt (maximalIdeal_pow_strictAnti R (Nat.lt_succ_self n)) hle
    obtain ⟨r₀, hr₀_not⟩ := hex_not
    let t₀ := StarAlgebra.starTrace (r₀ * c)
    have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ by
      have h0' : StarAlgebra.starTrace (r₀ * c) = 0 := h0
      rw [h0'] at hr₀_not
      exact hr₀_not (IsLocalRing.maximalIdeal R ^ (n + 1)).zero_mem
    have ht₀_mem : t₀ ∈ J := by
      rw [show J = InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) from rfl,
        InvolutiveDvr.scaledTraceIdeal_span_singleton]
      exact Ideal.subset_span ⟨r₀, rfl⟩
    obtain ⟨m, u, ht₀_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht₀_ne hϖ
    have hspan_t₀ : Ideal.span {t₀} = IsLocalRing.maximalIdeal R ^ m := by
      rw [ht₀_eq, Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
        ← hϖ.maximalIdeal_eq]
    have hnm : n ≤ m := by
      by_contra hlt
      have hle_m : IsLocalRing.maximalIdeal R ^ m ≤ IsLocalRing.maximalIdeal R ^ n := by
        rw [← hspan_t₀, ← hJn, Ideal.span_singleton_le_iff_mem]
        exact ht₀_mem
      exact not_le_of_gt (maximalIdeal_pow_strictAnti R (Nat.lt_of_not_ge hlt)) hle_m
    have hmn : m < n + 1 := by
      by_contra hge
      have hle_succ : IsLocalRing.maximalIdeal R ^ m ≤ IsLocalRing.maximalIdeal R ^ (n + 1) :=
        Ideal.pow_le_pow_right (Nat.le_of_not_lt hge)
      exact hr₀_not (hle_succ (hspan_t₀ ▸ Ideal.subset_span rfl))
    have hmeq : m = n := by omega
    exact ⟨r₀, hJn.trans (hmeq ▸ hspan_t₀).symm⟩

/-- Over an involutive DVR, `IsSelfAdjoint x` lies in `scaledTraceIdeal R (Ideal.span {c})` iff
`x = starTrace (γ * c)` (`\label{prop:dyadic-hyperbolic-bridges}`). -/
theorem mem_scaledTraceIdeal_span_singleton_iff_exists_starTrace {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [StarRing R] {c x : R} (hsa : IsSelfAdjoint x) :
    x ∈ InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) ↔
      ∃ γ : R, x = StarAlgebra.starTrace (γ * c) := by
  refine ⟨fun hx ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
  · obtain ⟨r₀, hgen⟩ := exists_generator_scaledTraceIdeal_span_singleton c
    exact exists_starTrace_mul_of_principal_scaledTraceIdeal hgen hsa hx
  · rw [hγ, InvolutiveDvr.scaledTraceIdeal_span_singleton]
    exact Ideal.subset_span ⟨γ, rfl⟩

/-- Local integral domain hyperbolic plane cancellation in `scaleIdeal` form
(Jacobowitz 1962, Theorem 9.3, `\label{thm:dyadic-hyperbolic-cancellation}`). -/
theorem local_hyperbolic_cancellation_of_scaleIdeal_le {R M N : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [StarRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {c : R} (hc₀ : c ≠ 0) (huc : ∃ u_c : Rˣ, star c = (u_c : R) * c)
    {B_M : M →ₗ⋆[R] M →ₗ[R] R} {B_N : N →ₗ⋆[R] N →ₗ[R] R} (hBN : B_N.IsSymm)
    (hscale : ScaleNormIdeals.scaleIdeal B_N ⊤ ≤ Ideal.span {c})
    (htrace : ∀ z : N, ∃ γ : R, B_N z z = StarAlgebra.starTrace (γ * c))
    (hiso : UnimodularGram.HermitianIsometric
      (LinearMap.orthSumSesq (HyperbolicPlanes.hermitianHyperbolicForm c) B_M)
      (LinearMap.orthSumSesq (HyperbolicPlanes.hermitianHyperbolicForm c) B_N)) :
    UnimodularGram.HermitianIsometric B_M B_N := by
  rw [hermitianHyperbolicForm_eq_scaledHyperbolicForm c, UnimodularGram.hermitianIsometric_def]
    at hiso
  obtain ⟨Φ, hΦ⟩ := hiso
  have hdvd : ∀ x y : N, c ∣ B_N x y := fun x y ↦
    Ideal.mem_span_singleton.mp ((ScaleNormIdeals.scaleIdeal_le_iff.mp hscale) x trivial y trivial)
  exact EichlerTransvections.hyperbolic_plane_cancellation hc₀ huc hBN hdvd htrace Φ hΦ

/-- **Jacobowitz Theorem 9.3 in Ideal Form**: over any involutive DVR `R` and `c ≠ 0`,
`scaleIdeal B_N ⊤ ≤ Ideal.span {c}` and `normIdeal B_N ⊤ ≤ scaledTraceIdeal R (Ideal.span {c})`
imply cancellation of `H(c)` (`\label{thm:dyadic-hyperbolic-cancellation}`). -/
theorem dyadic_hyperbolic_cancellation_of_normIdeal_le {R M N : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [StarRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {c : R} (hc₀ : c ≠ 0) {B_M : M →ₗ⋆[R] M →ₗ[R] R} {B_N : N →ₗ⋆[R] N →ₗ[R] R}
    (hBN : B_N.IsSymm)
    (hscale : ScaleNormIdeals.scaleIdeal B_N ⊤ ≤ Ideal.span {c})
    (hnorm : ScaleNormIdeals.normIdeal B_N ⊤ ≤
      InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}))
    (hiso : UnimodularGram.HermitianIsometric
      (LinearMap.orthSumSesq (HyperbolicPlanes.hermitianHyperbolicForm c) B_M)
      (LinearMap.orthSumSesq (HyperbolicPlanes.hermitianHyperbolicForm c) B_N)) :
    UnimodularGram.HermitianIsometric B_M B_N :=
  local_hyperbolic_cancellation_of_scaleIdeal_le hc₀ (exists_unit_star_eq_mul_of_dvr c)
    hBN hscale (fun z ↦ (mem_scaledTraceIdeal_span_singleton_iff_exists_starTrace
      (UnimodularGram.isSelfAdjoint_diag_of_isSymm hBN z)).mp
      (hnorm (ScaleNormIdeals.self_mem_normIdeal B_N Submodule.mem_top))) hiso

/-- The `k`-fold orthogonal sum `H(c)^{⊥ k}` on `Fin k → R × R`
(`\label{def:dyadic-iterated-hyperbolic}`). -/
def multiHyperbolicForm {R : Type*} [CommRing R] [StarRing R] (c : R) (k : ℕ) :
    (Fin k → R × R) →ₗ⋆[R] (Fin k → R × R) →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R)
    (fun f g ↦ ∑ i : Fin k, HyperbolicPlanes.hermitianHyperbolicForm c (f i) (g i))
    (fun f₁ f₂ g ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, map_add, LinearMap.add_apply])
    (fun r f g ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply])
    (fun f g₁ g₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.add_apply, map_add])
    (fun r f g ↦ by
      rw [RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, map_smul])

/-- Evaluation formula for `multiHyperbolicForm` (`\label{def:dyadic-iterated-hyperbolic}`). -/
@[simp]
theorem multiHyperbolicForm_apply {R : Type*} [CommRing R] [StarRing R] (c : R) (k : ℕ)
    (f g : Fin k → R × R) :
    multiHyperbolicForm c k f g =
      ∑ i : Fin k, HyperbolicPlanes.hermitianHyperbolicForm c (f i) (g i) := rfl

/-- Iterated `k`-fold hyperbolic orthogonal sum `H(c)^{⊥ k} ⊥ B_M`
(`\label{def:dyadic-iterated-hyperbolic}`). -/
def iteratedHyperbolicSum {R M : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]
    (c : R) (k : ℕ) (B_M : M →ₗ⋆[R] M →ₗ[R] R) :
    ((Fin k → R × R) × M) →ₗ⋆[R] ((Fin k → R × R) × M) →ₗ[R] R :=
  LinearMap.orthSumSesq (multiHyperbolicForm c k) B_M

/-- Definitional formula for `iteratedHyperbolicSum` (`\label{def:dyadic-iterated-hyperbolic}`). -/
theorem iteratedHyperbolicSum_def {R M : Type*} [CommRing R] [StarRing R] [AddCommGroup M]
    [Module R M] (c : R) (k : ℕ) (B_M : M →ₗ⋆[R] M →ₗ[R] R) :
    iteratedHyperbolicSum c k B_M = LinearMap.orthSumSesq (multiHyperbolicForm c k) B_M := rfl

/-- Evaluation formula for `iteratedHyperbolicSum` (`\label{def:dyadic-iterated-hyperbolic}`). -/
@[simp]
theorem iteratedHyperbolicSum_apply {R M : Type*} [CommRing R] [StarRing R] [AddCommGroup M]
    [Module R M] (c : R) (k : ℕ) (B_M : M →ₗ⋆[R] M →ₗ[R] R) (u v : (Fin k → R × R) × M) :
    iteratedHyperbolicSum c k B_M u v =
      (∑ i : Fin k, HyperbolicPlanes.hermitianHyperbolicForm c (u.1 i) (v.1 i)) +
        B_M u.2 v.2 := rfl

/-- `multiHyperbolicForm c k` is Hermitian (`\label{thm:dyadic-hyperbolic-cancellation}`). -/
theorem isSymm_multiHyperbolicForm {R : Type*} [CommRing R] [StarRing R] (c : R) (k : ℕ) :
    (multiHyperbolicForm c k).IsSymm where
  eq f g := by
    simp only [multiHyperbolicForm_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (HyperbolicPlanes.isSymm_hermitianHyperbolicForm c).eq (f i) (g i)

/-- `iteratedHyperbolicSum c k B_M` is Hermitian when `B_M.IsSymm`
(`\label{thm:dyadic-hyperbolic-cancellation}`). -/
theorem isSymm_iteratedHyperbolicSum {R M : Type*} [CommRing R] [StarRing R] [AddCommGroup M]
    [Module R M] (c : R) (k : ℕ) {B_M : M →ₗ⋆[R] M →ₗ[R] R} (hBM : B_M.IsSymm) :
    (iteratedHyperbolicSum c k B_M).IsSymm :=
  (isSymm_multiHyperbolicForm c k).orthSumSesq hBM

/-- Over an involutive DVR, `scaleIdeal (multiHyperbolicForm c k) ⊤ ≤ Ideal.span {c}`
(`\label{thm:dyadic-hyperbolic-cancellation}`). -/
theorem scaleIdeal_multiHyperbolicForm_le {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [StarRing R] (c : R) (k : ℕ) :
    ScaleNormIdeals.scaleIdeal (multiHyperbolicForm c k) ⊤ ≤ Ideal.span {c} := by
  rw [ScaleNormIdeals.scaleIdeal_le_iff]
  intro f _ g _
  rw [multiHyperbolicForm_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← scaleIdeal_hermitianHyperbolicForm_top_dvr c]
  exact ScaleNormIdeals.apply_mem_scaleIdeal _ Submodule.mem_top Submodule.mem_top

/-- `normIdeal (multiHyperbolicForm c k) ⊤ ≤ scaledTraceIdeal R (Ideal.span {c})`
(`\label{thm:dyadic-hyperbolic-cancellation}`). -/
theorem normIdeal_multiHyperbolicForm_le {R : Type*} [CommRing R] [StarRing R] (c : R) (k : ℕ) :
    ScaleNormIdeals.normIdeal (multiHyperbolicForm c k) ⊤ ≤
      InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) := by
  rw [ScaleNormIdeals.normIdeal_le_iff]
  intro f _
  rw [multiHyperbolicForm_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← normIdeal_hermitianHyperbolicForm_top c]
  exact ScaleNormIdeals.self_mem_normIdeal _ Submodule.mem_top

/-- Base `k = 0` isometry `iteratedHyperbolicSum c 0 B_M ≃ B_M`
(`\label{thm:dyadic-hyperbolic-cancellation}`). -/
theorem iteratedHyperbolicSum_zero_isometric {R M : Type*} [CommRing R] [StarRing R]
    [AddCommGroup M] [Module R M] (c : R) (B_M : M →ₗ⋆[R] M →ₗ[R] R) :
    UnimodularGram.HermitianIsometric (iteratedHyperbolicSum c 0 B_M) B_M := by
  refine ⟨{
    toFun := fun u ↦ u.2
    invFun := fun m ↦ (0, m)
    left_inv := fun u ↦ Prod.ext (Subsingleton.elim _ _) rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }, fun u v ↦ ?_⟩
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, iteratedHyperbolicSum_apply,
    Finset.univ_eq_empty, Finset.sum_empty, zero_add]

/-- Single-plane `k = 1` isometry `iteratedHyperbolicSum c 1 B_M ≃ H(c) ⊥ B_M`
(`\label{thm:dyadic-hyperbolic-cancellation}`). -/
theorem iteratedHyperbolicSum_one_isometric {R M : Type*} [CommRing R] [StarRing R]
    [AddCommGroup M] [Module R M] (c : R) (B_M : M →ₗ⋆[R] M →ₗ[R] R) :
    UnimodularGram.HermitianIsometric (iteratedHyperbolicSum c 1 B_M)
      (LinearMap.orthSumSesq (HyperbolicPlanes.hermitianHyperbolicForm c) B_M) := by
  refine ⟨{
    toFun := fun u ↦ (u.1 0, u.2)
    invFun := fun p ↦ (fun _ ↦ p.1, p.2)
    left_inv := fun u ↦ Prod.ext (funext fun i ↦ congrArg u.1 (Subsingleton.elim 0 i)) rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }, fun u v ↦ ?_⟩
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.orthSumSesq_apply,
    iteratedHyperbolicSum_apply, Fin.sum_univ_one]

private def finSuccSplitEquiv (R α M : Type*) [Semiring R] [AddCommMonoid α] [Module R α]
    [AddCommMonoid M] [Module R M] (k : ℕ) :
    ((Fin (k + 1) → α) × M) ≃ₗ[R] (α × ((Fin k → α) × M)) where
  toFun u := (u.1 0, (fun i ↦ u.1 i.succ, u.2))
  invFun p := (Fin.cons p.1 p.2.1, p.2.2)
  left_inv u := Prod.ext (Fin.cons_self_tail u.1) rfl
  right_inv p := Prod.ext (by simp) (Prod.ext (funext fun i ↦ by simp) rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Step isometry `iteratedHyperbolicSum c (k + 1) B_M ≃ H(c) ⊥ iteratedHyperbolicSum c k B_M`
(`\label{thm:dyadic-hyperbolic-cancellation}`). -/
theorem iteratedHyperbolicSum_succ_isometric {R M : Type*} [CommRing R] [StarRing R]
    [AddCommGroup M] [Module R M] (c : R) (k : ℕ) (B_M : M →ₗ⋆[R] M →ₗ[R] R) :
    UnimodularGram.HermitianIsometric (iteratedHyperbolicSum c (k + 1) B_M)
      (LinearMap.orthSumSesq (HyperbolicPlanes.hermitianHyperbolicForm c)
        (iteratedHyperbolicSum c k B_M)) := by
  refine ⟨finSuccSplitEquiv R (R × R) M k, fun u v ↦ ?_⟩
  dsimp only [finSuccSplitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.orthSumSesq_apply, iteratedHyperbolicSum_apply]
  rw [Fin.sum_univ_succ, add_assoc]

/-- **Iterated `k`-Fold Hyperbolic Plane Cancellation**
(`\label{thm:dyadic-hyperbolic-cancellation}`). -/
theorem iterated_dyadic_hyperbolic_cancellation {R M N : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [StarRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {c : R} (hc₀ : c ≠ 0) (k : ℕ) {B_M : M →ₗ⋆[R] M →ₗ[R] R} {B_N : N →ₗ⋆[R] N →ₗ[R] R}
    (hBN : B_N.IsSymm)
    (hscale : ScaleNormIdeals.scaleIdeal B_N ⊤ ≤ Ideal.span {c})
    (hnorm : ScaleNormIdeals.normIdeal B_N ⊤ ≤
      InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}))
    (hiso : UnimodularGram.HermitianIsometric
      (iteratedHyperbolicSum c k B_M) (iteratedHyperbolicSum c k B_N)) :
    UnimodularGram.HermitianIsometric B_M B_N := by
  induction k with
  | zero =>
    exact (iteratedHyperbolicSum_zero_isometric c B_M).symm.trans
      (hiso.trans (iteratedHyperbolicSum_zero_isometric c B_N))
  | succ k ih =>
    have hiso_step := (iteratedHyperbolicSum_succ_isometric c k B_M).symm.trans
      (hiso.trans (iteratedHyperbolicSum_succ_isometric c k B_N))
    have htop_prod : (⊤ : Submodule R (Fin k → R × R)).prod (⊤ : Submodule R N) = ⊤ :=
      Submodule.prod_top
    have hscale_k : ScaleNormIdeals.scaleIdeal (iteratedHyperbolicSum c k B_N) ⊤ ≤
        Ideal.span {c} := by
      rw [iteratedHyperbolicSum_def, ← htop_prod, ScaleNormIdeals.scaleIdeal_orthSumSesq]
      exact sup_le (scaleIdeal_multiHyperbolicForm_le c k) hscale
    have hnorm_k : ScaleNormIdeals.normIdeal (iteratedHyperbolicSum c k B_N) ⊤ ≤
        InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) := by
      rw [iteratedHyperbolicSum_def, ← htop_prod, ScaleNormIdeals.normIdeal_orthSumSesq]
      exact sup_le (normIdeal_multiHyperbolicForm_le c k) hnorm
    exact ih (dyadic_hyperbolic_cancellation_of_normIdeal_le hc₀
      (isSymm_iteratedHyperbolicSum c k hBN) hscale_k hnorm_k hiso_step)

/-- **Failure of Rank-One Cancellation over `ℤ[i]_{(1+i)}`** (Jacobowitz 1962, §9,
`\label{thm:dyadic-rank-one-sharpness}`). -/
theorem gaussianDyadic_rankOne_cancellation_failure :
    let R₁ := InvolutiveDvr.StarAtPrime InvolutiveDvr.gaussianDyadicIdeal
      InvolutiveDvr.gaussianDyadicIdeal_comap_star
    InvolutiveDvr.IsDyadicRamifiedDvr R₁ ∧
      ¬ InvolutiveDvr.HasUnitStarTrace R₁ ∧
      UnimodularGram.HermitianIsometric
        (LinearMap.orthSumSesq (HyperbolicPlanes.rankOne (1 : R₁))
          (HyperbolicPlanes.hermitianHyperbolicForm (1 : R₁)))
        (LinearMap.orthSumSesq (HyperbolicPlanes.rankOne (1 : R₁))
          (LinearMap.orthSumSesq (HyperbolicPlanes.rankOne (1 : R₁))
            (HyperbolicPlanes.rankOne (-1 : R₁)))) ∧
      ¬ UnimodularGram.HermitianIsometric
          (HyperbolicPlanes.hermitianHyperbolicForm (1 : R₁))
          (LinearMap.orthSumSesq (HyperbolicPlanes.rankOne (1 : R₁))
            (HyperbolicPlanes.rankOne (-1 : R₁))) := by
  intro R₁
  have hnot_tr : ∀ z : R₁, ¬ IsUnit (StarAlgebra.starTrace z) := fun z hz ↦
    InvolutiveDvr.not_hasUnitStarTrace_gaussianDyadic
      (InvolutiveDvr.hasUnitStarTrace_def R₁ ▸ ⟨z, hz⟩)
  obtain ⟨hiso, hnot⟩ :=
    HyperbolicPlanes.rank_one_cancellation_counterexample_of_trace_nonunit hnot_tr
  exact ⟨InvolutiveDvr.isDyadicRamifiedDvr_gaussianDyadic,
    InvolutiveDvr.not_hasUnitStarTrace_gaussianDyadic,
    areIsometric_iff_hermitianIsometric.mp hiso,
    fun h ↦ hnot (areIsometric_iff_hermitianIsometric.mpr h)⟩

/-- Metabolic ternary identity `H(1) ⊥ ⟨1⟩ ≃ ⟨1, -1, 1⟩` over `ℤ[i]_{(1+i)}`
(`\label{thm:dyadic-rank-one-sharpness}`). -/
theorem gaussianDyadic_metabolic_three_isometry :
    let R₁ := InvolutiveDvr.StarAtPrime InvolutiveDvr.gaussianDyadicIdeal
      InvolutiveDvr.gaussianDyadicIdeal_comap_star
    UnimodularGram.HermitianIsometric
      (LinearMap.orthSumSesq (HyperbolicPlanes.hermitianHyperbolicForm (1 : R₁))
        (HyperbolicPlanes.rankOne (1 : R₁)))
      (HyperbolicPlanes.diagThree (1 : R₁) (-1 : R₁) (1 : R₁)) := by
  intro R₁
  exact areIsometric_iff_hermitianIsometric.mp
    (HyperbolicPlanes.areIsometric_orthSum_hyperbolic_rankOne isUnit_one (IsSelfAdjoint.one R₁))

/-- **Sharpness of the Norm-Ideal Bound in Jacobowitz Theorem 9.3**: over `R₁ = ℤ[i]_{(1+i)}`,
`B_N = ⟨1⟩ ⊥ ⟨-1⟩` satisfies `scaleIdeal B_N ⊤ = Ideal.span {1}`, yet
`normIdeal B_N ⊤ = ⊤ ≰ 𝔪 ^ 2 = scaledTraceIdeal R₁ (Ideal.span {1})`
(`\label{thm:dyadic-rank-one-sharpness}`). -/
theorem gaussianDyadic_normIdeal_bound_sharpness :
    let R₁ := InvolutiveDvr.StarAtPrime InvolutiveDvr.gaussianDyadicIdeal
      InvolutiveDvr.gaussianDyadicIdeal_comap_star
    let B_N := LinearMap.orthSumSesq (HyperbolicPlanes.rankOne (1 : R₁))
      (HyperbolicPlanes.rankOne (-1 : R₁))
    ScaleNormIdeals.scaleIdeal B_N ⊤ = Ideal.span {(1 : R₁)} ∧
      ScaleNormIdeals.normIdeal B_N ⊤ = ⊤ ∧
      InvolutiveDvr.scaledTraceIdeal R₁ (Ideal.span {(1 : R₁)}) =
        IsLocalRing.maximalIdeal R₁ ^ 2 ∧
      ¬ (ScaleNormIdeals.normIdeal B_N ⊤ ≤
          InvolutiveDvr.scaledTraceIdeal R₁ (Ideal.span {(1 : R₁)})) := by
  intro R₁ B_N
  have h1_top : Ideal.span {(1 : R₁)} = ⊤ := Ideal.span_singleton_one
  have hn_top : ScaleNormIdeals.normIdeal B_N ⊤ = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hmem := ScaleNormIdeals.self_mem_normIdeal B_N
      (Submodule.mem_top : ((1 : R₁), (0 : R₁)) ∈ ⊤)
    have hev : B_N (1, 0) (1, 0) = 1 := by
      simp only [B_N, LinearMap.orthSumSesq_apply, HyperbolicPlanes.rankOne_apply, star_one,
        star_zero, mul_one, mul_zero, add_zero]
    rwa [hev] at hmem
  have hs_top : ScaleNormIdeals.scaleIdeal B_N ⊤ = ⊤ :=
    top_le_iff.mp (hn_top ▸ ScaleNormIdeals.normIdeal_le_scaleIdeal B_N ⊤)
  have htr_sq : InvolutiveDvr.scaledTraceIdeal R₁ (Ideal.span {(1 : R₁)}) =
      IsLocalRing.maximalIdeal R₁ ^ 2 :=
    h1_top.symm ▸ InvolutiveDvr.scaledTraceIdeal_maximalIdeal_gaussianDyadic.2
  refine ⟨hs_top.trans h1_top.symm, hn_top, htr_sq, fun hle ↦ ?_⟩
  rw [hn_top, htr_sq] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal R₁).ne_top
    (top_le_iff.mp (hle.trans (Ideal.pow_le_self (by decide : 2 ≠ 0))))

end HyperbolicBridgesAndCancellation

end HermitianLattices.DyadicNormDefect
