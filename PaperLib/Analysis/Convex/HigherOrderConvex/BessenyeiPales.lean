module

public import PaperLib.Analysis.Convex.HigherOrderConvex.Defs
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Bessenyei–Páles Signed-Measure Integral Characterization of Higher-Order Convexity

This module develops algebraic moments and Weierstrass moment uniqueness for compactly supported
real signed Borel measures on `ℝ` (specializing to `[0, 1]`), proves the Bessenyei–Páles (2010)
signed-measure integral characterization of Popoviciu higher-order convexity on open intervals with
discrete specializations and sharpness counterexamples, and deduces moment-matching and strict
`(n + 1)`-st moment separation rigidity for finite Borel measures ordered over `n`-convex
functions. All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Convex.upperSimplex`, `PaperLib.Convex.diagSet`: upper-triangular simplex `Δ(I)` and
  diagonal `D(I)`.
* `PaperLib.MeasureTheory.SignedMeasure.signedMoment`: `k`-th algebraic moment of a real signed
  Borel measure.
* `PaperLib.Convex.forwardDiffSignedMeasure`, `PaperLib.Convex.midpointJensenSignedMeasure`:
  binomial forward-difference and three-point midpoint-Jensen signed Borel measures on `[0, 1]`.

## Main results

* Compact-support and `[0, 1]` Weierstrass moment uniqueness in
  `PaperLib.MeasureTheory.SignedMeasure`:
  `eq_zero_of_totalVariation_compl_eq_zero_of_signedMoment_eq_zero`,
  `eq_zero_of_totalVariation_compl_Icc_of_signedMoment_eq_zero`,
  `eq_zero_iff_forall_signedMoment_eq_zero`, `exists_signedMoment_ne_zero`,
  `existsUnique_minimal_signedMoment_ne_zero`.
* `PaperLib.Convex.bessenyei_pales_zero`, `PaperLib.Convex.bessenyei_pales_smooth`,
  `PaperLib.Convex.bessenyei_pales`, `PaperLib.Convex.bessenyei_pales_measure_sub`: Bessenyei–Páles
  theorem for `n = 0`, `C^n`, continuous functions, and differences of finite Borel measures on
  `[0, 1]`.
* `PaperLib.Convex.bessenyei_pales_forwardDiff`, `PaperLib.Convex.bessenyei_pales_midpoint_jensen`:
  discrete forward-difference and midpoint-Jensen specializations.
* `PaperLib.Convex.exists_signedMoment_neg_not_isConvexOfOrderOn`,
  `PaperLib.Convex.exists_not_diagSet_subset_not_isConvexOfOrderOn`,
  `PaperLib.Convex.exists_discontinuous_midpoint_jensen_not_isConvexOfOrderOn`: sharpness witnesses.
* `PaperLib.Convex.integral_pow_eq_of_forall_isConvexOfOrderOn_integral_le`,
  `PaperLib.Convex.integral_pow_succ_le_of_forall_isConvexOfOrderOn_integral_le`,
  `PaperLib.Convex.integral_pow_succ_lt_of_forall_isConvexOfOrderOn_integral_le`,
  `PaperLib.Convex.integral_pow_succ_lt_of_forall_isConvexOfOrderOn_univ_integral_le`,
  `PaperLib.Convex.not_forall_isConvexOfOrderOn_integral_le_of_eq_moments`,
  `PaperLib.Convex.not_forall_isConvexOfOrderOn_univ_integral_le_of_eq_moments`,
  `PaperLib.Convex.not_forall_isConvexOfOrderOn_integral_le_of_ne_of_eq_moments`: moment matching
  and strict `(n + 1)`-st moment separation rigidity on `[a, b]`.

## References

* M. Bessenyei and Zs. Páles, *Characterization of higher-order monotonicity via integral
  inequalities*, Proc. Roy. Soc. Edinburgh Sect. A **140** (2010), no. 4, 723–736,
  `doi:10.1017/s0308210509001188`.
* N. Mehmood, R. P. Agarwal, S. I. Butt, and J. Pečarić, *New generalizations of Popoviciu-type
  inequalities via new Green's functions and Montgomery identity*, J. Inequal. Appl. (2017),
  `doi:10.1186/s13660-017-1379-y`.
* S. I. Butt, J. Pečarić, and A. Vukelić, *Generalization of Popoviciu-type inequalities via
  Fink's identity*, Mediterr. J. Math. **13** (2016), no. 4, 1495–1511,
  `doi:10.1007/s00009-015-0573-8`.
* M. Kuczma, *An Introduction to the Theory of Functional Equations and Inequalities*, Birkhäuser,
  2009, `doi:10.1007/978-3-7643-8749-5`.
* Pl. Kannappan, *Functional Equations and Inequalities with Applications*, Springer Monographs in
  Mathematics, Springer, 2009, `doi:10.1007/978-0-387-89492-8`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace PaperLib.Convex

section UpperSimplexAndDiagonal

/-- The upper-triangular simplex `Δ(I) = {(x, y) ∈ I × I | x ≤ y}` over a subset `I ⊆ ℝ`. -/
@[expose]
def upperSimplex (I : Set ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2}

/-- Definitional unfolding of `PaperLib.Convex.upperSimplex`. -/
theorem upperSimplex_def (I : Set ℝ) : upperSimplex I = {p | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2} := rfl

@[simp, grind =]
theorem mem_upperSimplex {I : Set ℝ} {p : ℝ × ℝ} :
    p ∈ upperSimplex I ↔ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≤ p.2 := Iff.rfl

theorem upperSimplex_mono {I J : Set ℝ} (hIJ : I ⊆ J) : upperSimplex I ⊆ upperSimplex J :=
  fun _ hp ↦ ⟨hIJ hp.1, hIJ hp.2.1, hp.2.2⟩

/-- If `I ⊆ ℝ` is convex, then `PaperLib.Convex.upperSimplex I` is convex in `ℝ × ℝ`. -/
theorem convex_upperSimplex {I : Set ℝ} (hI : Convex ℝ I) : Convex ℝ (upperSimplex I) :=
  fun _ hp _ hq _ _ ha hb hab ↦ ⟨hI hp.1 hq.1 ha hb hab, hI hp.2.1 hq.2.1 ha hb hab,
    add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha) (mul_le_mul_of_nonneg_left hq.2.2 hb)⟩

/-- For convex `I ⊆ ℝ`, `p ∈ upperSimplex I`, and `t ∈ [0, 1]`, `p.1 + t * (p.2 - p.1) ∈ I`. -/
theorem add_mul_sub_mem_of_mem_upperSimplex {I : Set ℝ} (hI : Convex ℝ I) {p : ℝ × ℝ}
    (hp : p ∈ upperSimplex I) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    p.1 + t * (p.2 - p.1) ∈ I :=
  (show p.1 + t * (p.2 - p.1) = (1 - t) * p.1 + t * p.2 by ring) ▸
    hI hp.1 hp.2.1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- The diagonal `D(I) = {(x, y) ∈ ℝ × ℝ | x ∈ I ∧ x = y}` over a subset `I ⊆ ℝ`. -/
@[expose]
def diagSet (I : Set ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ I ∧ p.1 = p.2}

/-- Definitional unfolding of `PaperLib.Convex.diagSet`. -/
theorem diagSet_def (I : Set ℝ) : diagSet I = {p | p.1 ∈ I ∧ p.1 = p.2} := rfl

@[simp, grind =]
theorem mem_diagSet {I : Set ℝ} {p : ℝ × ℝ} : p ∈ diagSet I ↔ p.1 ∈ I ∧ p.1 = p.2 := Iff.rfl

theorem mk_self_mem_diagSet {I : Set ℝ} {x : ℝ} : (x, x) ∈ diagSet I ↔ x ∈ I := by simp

theorem diagSet_eq_image (I : Set ℝ) : diagSet I = (fun x ↦ (x, x)) '' I := by
  ext ⟨x, y⟩; simp only [mem_diagSet, Set.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨hx, hxy⟩ ↦ ⟨x, hx, rfl, hxy⟩, fun ⟨z, hz, hzx, hzy⟩ ↦ ⟨hzx ▸ hz, hzx.symm.trans hzy⟩⟩

/-- The diagonal `D(I)` is contained in `Δ(I)`. -/
theorem diagSet_subset_upperSimplex (I : Set ℝ) : diagSet I ⊆ upperSimplex I :=
  fun _ ⟨hx, hxy⟩ ↦ ⟨hx, hxy ▸ hx, hxy.le⟩

/-- If `K ⊆ ℝ` is compact, then `PaperLib.Convex.diagSet K` is compact in `ℝ × ℝ`. -/
theorem isCompact_diagSet {K : Set ℝ} (hK : IsCompact K) : IsCompact (diagSet K) :=
  diagSet_eq_image K ▸ hK.image (continuous_id.prodMk continuous_id)

/-- `Ω ⊆ upperSimplex I` is relatively open in `upperSimplex I` iff `Ω = U ∩ upperSimplex I` for
some open set `U ⊆ ℝ × ℝ`. -/
theorem isOpen_preimage_upperSimplex_iff {I : Set ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : Ω ⊆ upperSimplex I) :
    IsOpen ((Subtype.val : upperSimplex I → ℝ × ℝ) ⁻¹' Ω) ↔
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ Ω = U ∩ upperSimplex I := by
  rw [isOpen_induced_iff]
  refine ⟨fun ⟨U, hU, hpre⟩ ↦ ⟨U, hU, Set.Subset.antisymm (fun p hp ↦ ?_) (fun p ⟨hpU, hpΔ⟩ ↦ ?_)⟩,
    fun ⟨U, hU, hEq⟩ ↦ ⟨U, hU, by subst hEq; ext ⟨_, _⟩; simp⟩⟩
  · have hp' : (⟨p, hΩ hp⟩ : upperSimplex I) ∈ Subtype.val ⁻¹' U := hpre ▸ hp; exact ⟨hp', hΩ hp⟩
  · have hp' : (⟨p, hpΔ⟩ : upperSimplex I) ∈ Subtype.val ⁻¹' U := hpU; rwa [hpre] at hp'

end UpperSimplexAndDiagonal

end PaperLib.Convex

namespace PaperLib.MeasureTheory.SignedMeasure

open _root_.MeasureTheory _root_.MeasureTheory.SignedMeasure

section SignedMomentsAndUniqueness

private lemma lsmul_flip_eq_mul_real :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
  ext; simp

private lemma totalVariation_apply_eq_zero_iff {X : Type*} [MeasurableSpace X]
    (μ : SignedMeasure X) (E : Set X) : μ.totalVariation E = 0 ↔
      μ.toJordanDecomposition.posPart E = 0 ∧ μ.toJordanDecomposition.negPart E = 0 := by
  rw [totalVariation, FunLike.coe_add, Pi.add_apply, add_eq_zero]

private lemma integrable_of_continuousOn_of_totalVariation_compl_eq_zero (μ : SignedMeasure ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hsupp : μ.totalVariation Kᶜ = 0) {g : ℝ → ℝ}
    (hg : ContinuousOn g K) : μ.Integrable g := by
  rw [VectorMeasure.Integrable, ← μ.totalVariation_eq_variation,
    ← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
  exact hg.integrableOn_compact hK

private lemma integral_eq_posPart_sub_negPart {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X)
    {g : X → ℝ} (hg : μ.Integrable g) : ∫ᵛ x, g x ∂<•μ =
      (∫ x, g x ∂μ.toJordanDecomposition.posPart) - (∫ x, g x ∂μ.toJordanDecomposition.negPart) :=
  lsmul_flip_eq_mul_real ▸ VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ hg

private lemma abs_integral_le_of_abs_le_on_of_totalVariation_compl_eq_zero {X : Type*}
    [MeasurableSpace X] (μ : SignedMeasure X) {K : Set X} (hsupp : μ.totalVariation Kᶜ = 0)
    {g : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x ∈ K, |g x| ≤ C) :
    |∫ᵛ x, g x ∂<•μ| ≤ C * μ.totalVariation.real Set.univ := by
  have : IsFiniteMeasure μ.variation := by rw [← μ.totalVariation_eq_variation]; infer_instance
  have hae : ∀ᵐ x ∂μ.variation, ‖g x‖ ≤ C := by
    rw [← μ.totalVariation_eq_variation]
    filter_upwards [ae_iff.mpr hsupp] with x hx using by simpa [Real.norm_eq_abs] using hg x hx
  have hnormB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 :=
    lsmul_flip_eq_mul_real ▸ ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  calc |∫ᵛ x, g x ∂<•μ| = ‖∫ᵛ x, g x ∂<•μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ *
          μ.variation.real Set.univ := VectorMeasure.norm_integral_le_of_norm_le_const hae
    _ ≤ C * 1 * μ.variation.real Set.univ := by gcongr
    _ = C * μ.totalVariation.real Set.univ := by rw [mul_one, μ.totalVariation_eq_variation]

/-- The `k`-th algebraic moment `μ_k = ∫ᵛ t, t ^ k ∂<•μ` of a signed Borel measure `μ` on `ℝ`. -/
@[expose]
noncomputable def signedMoment (μ : SignedMeasure ℝ) (k : ℕ) : ℝ := ∫ᵛ t, t ^ k ∂<•μ

/-- Unapplied definitional unfolding of `PaperLib.MeasureTheory.SignedMeasure.signedMoment`. -/
theorem signedMoment_def : signedMoment = fun (μ : SignedMeasure ℝ) (k : ℕ) ↦ ∫ᵛ t, t ^ k ∂<•μ :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.MeasureTheory.SignedMeasure.signedMoment`. -/
@[grind =]
theorem signedMoment_apply (μ : SignedMeasure ℝ) (k : ℕ) : signedMoment μ k = ∫ᵛ t, t ^ k ∂<•μ :=
  rfl

@[simp, grind =]
theorem signedMoment_zero_measure (k : ℕ) : signedMoment (0 : SignedMeasure ℝ) k = 0 := by
  simp [signedMoment_apply]

@[simp, grind =]
theorem signedMoment_zero (μ : SignedMeasure ℝ) : signedMoment μ 0 = μ Set.univ := by
  have : IsFiniteMeasure μ.variation := by rw [← μ.totalVariation_eq_variation]; infer_instance
  simp [signedMoment_apply]

@[simp, grind =]
theorem signedMoment_neg (μ : SignedMeasure ℝ) (k : ℕ) : signedMoment (-μ) k = -signedMoment μ k :=
  VectorMeasure.integral_neg_vectorMeasure

@[simp, grind =]
theorem signedMoment_smul (c : ℝ) (μ : SignedMeasure ℝ) (k : ℕ) :
    signedMoment (c • μ) k = c * signedMoment μ k := by
  rw [signedMoment_apply, signedMoment_apply, VectorMeasure.integral_smul_vectorMeasure,
    smul_eq_mul]

theorem signedMoment_add {μ ν : SignedMeasure ℝ} {k : ℕ}
    (hμ : μ.Integrable (fun t : ℝ ↦ t ^ k)) (hν : ν.Integrable (fun t : ℝ ↦ t ^ k)) :
    signedMoment (μ + ν) k = signedMoment μ k + signedMoment ν k :=
  VectorMeasure.integral_add_vectorMeasure hμ hν

theorem signedMoment_sub {μ ν : SignedMeasure ℝ} {k : ℕ}
    (hμ : μ.Integrable (fun t : ℝ ↦ t ^ k)) (hν : ν.Integrable (fun t : ℝ ↦ t ^ k)) :
    signedMoment (μ - ν) k = signedMoment μ k - signedMoment ν k :=
  VectorMeasure.integral_sub_vectorMeasure hμ hν

theorem signedMoment_finsetSum {ι : Type*} (s : Finset ι) (μ : ι → SignedMeasure ℝ) {k : ℕ}
    (hμ : ∀ i ∈ s, (μ i).Integrable (fun t : ℝ ↦ t ^ k)) :
    signedMoment (∑ i ∈ s, μ i) k = ∑ i ∈ s, signedMoment (μ i) k :=
  VectorMeasure.integral_finsetSum_vectorMeasure hμ

/-- Jordan decomposition formula for `signedMoment μ k` when `t ↦ t ^ k` is `μ`-integrable. -/
theorem signedMoment_eq_posPart_sub_negPart (μ : SignedMeasure ℝ) {k : ℕ}
    (hk : μ.Integrable (fun t : ℝ ↦ t ^ k)) : signedMoment μ k =
      (∫ t, t ^ k ∂μ.toJordanDecomposition.posPart) -
        (∫ t, t ^ k ∂μ.toJordanDecomposition.negPart) :=
  integral_eq_posPart_sub_negPart μ hk

theorem signedMoment_eq_posPart_sub_negPart_of_totalVariation_compl_eq_zero (μ : SignedMeasure ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hsupp : μ.totalVariation Kᶜ = 0) (k : ℕ) : signedMoment μ k =
      (∫ t, t ^ k ∂μ.toJordanDecomposition.posPart) -
        (∫ t, t ^ k ∂μ.toJordanDecomposition.negPart) :=
  signedMoment_eq_posPart_sub_negPart μ
    (integrable_of_continuousOn_of_totalVariation_compl_eq_zero μ hK hsupp
      (continuous_pow k).continuousOn)

@[simp, grind =]
theorem signedMoment_toSignedMeasure (ρ : Measure ℝ) [IsFiniteMeasure ρ] (k : ℕ) :
    signedMoment ρ.toSignedMeasure k = ∫ t, t ^ k ∂ρ := by simp [signedMoment_apply]

theorem signedMoment_toSignedMeasure_sub {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] {k : ℕ} (h₁ : Integrable (fun t : ℝ ↦ t ^ k) ν₁)
    (h₂ : Integrable (fun t : ℝ ↦ t ^ k) ν₂) :
    signedMoment (ν₁.toSignedMeasure - ν₂.toSignedMeasure) k =
      (∫ t, t ^ k ∂ν₁) - (∫ t, t ^ k ∂ν₂) := by
  rw [signedMoment_sub (by simpa [VectorMeasure.Integrable] using h₁)
    (by simpa [VectorMeasure.Integrable] using h₂), signedMoment_toSignedMeasure,
    signedMoment_toSignedMeasure]

@[simp, grind =]
theorem signedMoment_dirac (a c : ℝ) (k : ℕ) :
    signedMoment (VectorMeasure.dirac a c) k = c * a ^ k := by
  rw [signedMoment_apply, VectorMeasure.integral_dirac]; simp

/-- **Weierstrass moment uniqueness for compactly supported signed Borel measures on `ℝ`:** if
`μ.totalVariation Kᶜ = 0` for compact `K ⊆ ℝ` and `∀ k, signedMoment μ k = 0`, then `μ = 0`. -/
theorem eq_zero_of_totalVariation_compl_eq_zero_of_signedMoment_eq_zero (μ : SignedMeasure ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hsupp : μ.totalVariation Kᶜ = 0)
    (hmom : ∀ k : ℕ, signedMoment μ k = 0) : μ = 0 := by
  obtain ⟨hpos, hneg⟩ := (totalVariation_apply_eq_zero_iff μ Kᶜ).mp hsupp
  have heq_mom : ∀ k : ℕ, ∫ t, t ^ k ∂μ.toJordanDecomposition.posPart =
      ∫ t, t ^ k ∂μ.toJordanDecomposition.negPart := fun k ↦ by
    linarith [signedMoment_eq_posPart_sub_negPart_of_totalVariation_compl_eq_zero μ hK hsupp k,
      hmom k]
  have hparts := Measure.toSignedMeasure_eq_toSignedMeasure_iff.mpr
    (TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support hK hpos hneg heq_mom)
  rw [← μ.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure, hparts,
    sub_self]

/-- **Weierstrass moment uniqueness on `[0, 1]`:** if `μ.totalVariation (Set.Icc 0 1)ᶜ = 0` and
`∀ k, signedMoment μ k = 0`, then `μ = 0`. -/
theorem eq_zero_of_totalVariation_compl_Icc_of_signedMoment_eq_zero (μ : SignedMeasure ℝ)
    (hsupp : μ.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ k : ℕ, signedMoment μ k = 0) : μ = 0 :=
  eq_zero_of_totalVariation_compl_eq_zero_of_signedMoment_eq_zero μ isCompact_Icc hsupp hmom

/-- A signed Borel measure `μ` supported on `[0, 1]` vanishes iff all of its moments vanish. -/
theorem eq_zero_iff_forall_signedMoment_eq_zero (μ : SignedMeasure ℝ)
    (hsupp : μ.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    μ = 0 ↔ ∀ k : ℕ, signedMoment μ k = 0 :=
  ⟨fun h ↦ by simp [h], eq_zero_of_totalVariation_compl_Icc_of_signedMoment_eq_zero μ hsupp⟩

/-- Every nonzero signed Borel measure `μ` supported on `[0, 1]` admits a smallest nonvanishing
moment index `n : ℕ` (`signedMoment μ n ≠ 0` and `∀ k < n, signedMoment μ k = 0`). -/
theorem exists_signedMoment_ne_zero (μ : SignedMeasure ℝ) (hμ : μ ≠ 0)
    (hsupp : μ.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∃ n : ℕ, signedMoment μ n ≠ 0 ∧ ∀ k < n, signedMoment μ k = 0 := by
  classical
  have hex : ∃ m : ℕ, signedMoment μ m ≠ 0 := by
    by_contra h; push Not at h
    exact hμ (eq_zero_of_totalVariation_compl_Icc_of_signedMoment_eq_zero μ hsupp h)
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ not_not.mp (Nat.find_min hex hk)⟩

/-- Unique existence of the smallest nonvanishing moment index `n : ℕ` for any nonzero signed Borel
measure `μ` supported on `[0, 1]`. -/
theorem existsUnique_minimal_signedMoment_ne_zero (μ : SignedMeasure ℝ) (hμ : μ ≠ 0)
    (hsupp : μ.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∃! n : ℕ, signedMoment μ n ≠ 0 ∧ ∀ k < n, signedMoment μ k = 0 := by
  obtain ⟨n, hn_ne, hn_min⟩ := exists_signedMoment_ne_zero μ hμ hsupp
  refine ⟨n, ⟨hn_ne, hn_min⟩, fun m ⟨hm_ne, hm_min⟩ ↦ ?_⟩
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact (hm_ne (hn_min m hlt)).elim
  · rfl
  · exact (hn_ne (hm_min n hgt)).elim

end SignedMomentsAndUniqueness

end PaperLib.MeasureTheory.SignedMeasure

namespace PaperLib.Convex

open PaperLib.MeasureTheory.SignedMeasure

section BessenyeiPalesTheorem

/-- **Bessenyei–Páles integral characterization, zero-order moment case (`n = 0`):** if
`diagSet I ⊆ Ω` and `0 ≤ ∫ᵛ t, f (p.1 + t * (p.2 - p.1)) ∂<•μ` for every `p ∈ Ω`, then
`0 ≤ signedMoment μ 0 * f x` for every `x ∈ I`. -/
theorem bessenyei_pales_zero {I : Set ℝ} {Ω : Set (ℝ × ℝ)} (hdiag : diagSet I ⊆ Ω)
    (μ : SignedMeasure ℝ) {f : ℝ → ℝ}
    (hint : ∀ p ∈ Ω, 0 ≤ ∫ᵛ t, f (p.1 + t * (p.2 - p.1)) ∂<•μ) :
    ∀ x ∈ I, 0 ≤ signedMoment μ 0 * f x := by
  have : IsFiniteMeasure μ.variation := by rw [← μ.totalVariation_eq_variation]; infer_instance
  intro x hx; simpa [signedMoment_zero, mul_comm] using hint (x, x) (hdiag ⟨hx, rfl⟩)

/-- **Bessenyei–Páles integral characterization, smooth (`C^n`) case (`1 ≤ n`):** let `I ⊆ ℝ` be
open and convex, `Ω ⊆ upperSimplex I` relatively open containing `diagSet I`, and `μ` supported on
`[0, 1]` with `∀ k < n, signedMoment μ k = 0`. If `f ∈ C^n(I, ℝ)` satisfies
`0 ≤ ∫ᵛ t, f (p.1 + t * (p.2 - p.1)) ∂<•μ` on `Ω`, then `signedMoment μ n * f` is `(n - 1)`-convex
on `I`. -/
theorem bessenyei_pales_smooth {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {Ω : Set (ℝ × ℝ)} (hΩ_sub : Ω ⊆ upperSimplex I)
    (hΩ_open : IsOpen ((Subtype.val : upperSimplex I → ℝ × ℝ) ⁻¹' Ω)) (hdiag : diagSet I ⊆ Ω)
    (μ : SignedMeasure ℝ) (hsupp : μ.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ k < n, signedMoment μ k = 0) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f I)
    (hint : ∀ p ∈ Ω, 0 ≤ ∫ᵛ t, f (p.1 + t * (p.2 - p.1)) ∂<•μ) :
    IsConvexOfOrderOn (n - 1) I (fun x ↦ signedMoment μ n * f x) := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rw [isConvexOfOrderOn_open_iff_iteratedDeriv_nonneg hI_open hI_conv
    (by rw [hn_eq]; exact contDiffOn_const.mul hf)]
  obtain ⟨U, hU_open, hΩU⟩ := (isOpen_preimage_upperSimplex_iff hΩ_sub).mp hΩ_open
  intro x₀ hx₀; rw [hn_eq, iteratedDeriv_const_mul_field]
  refine le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ ?_
  let D : ℝ := μ.totalVariation.real Set.univ * (n.factorial : ℝ) + 1
  have hD_pos : 0 < D := by
    dsimp only [D]; positivity [measureReal_nonneg (μ := μ.totalVariation) (s := Set.univ)]
  let ε : ℝ := δ₀ / D
  have hε : 0 < ε := div_pos hδ₀ hD_pos
  obtain ⟨δ₁, hδ₁_pos, hballI⟩ := Metric.isOpen_iff.mp hI_open x₀ hx₀
  obtain ⟨δ₂, hδ₂_pos, hballU⟩ := Metric.isOpen_iff.mp hU_open (x₀, x₀)
    ((hΩU ▸ hdiag ⟨hx₀, rfl⟩).1)
  have ho := taylor_isLittleO hI_conv hx₀ hf
  rw [nhdsWithin_eq_nhds.mpr (hI_open.mem_nhds hx₀)] at ho
  obtain ⟨δ₃, hδ₃_pos, hball_taylor⟩ := Metric.mem_nhds_iff.mp (ho.def hε)
  have hh_min : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  let h : ℝ := min δ₁ (min δ₂ δ₃) / 2
  have hh_pos : 0 < h := half_pos hh_min
  have hh_lt₁ : h < δ₁ := (half_lt_self hh_min).trans_le (min_le_left _ _)
  have hh_lt₂ : h < δ₂ :=
    (half_lt_self hh_min).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_lt₃ : h < δ₃ :=
    (half_lt_self hh_min).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hx₀h_I : x₀ + h ∈ I := hballI (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]; exact hh_lt₁)
  have hp_mem_Ω : (x₀, x₀ + h) ∈ Ω := hΩU.symm ▸ ⟨hballU (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hh_pos, max_eq_right hh_pos.le]; exact hh_lt₂), hx₀, hx₀h_I, by linarith⟩
  let c : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹ * iteratedDeriv k f x₀ * h ^ k
  let P : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (n + 1), c k * t ^ k
  let g : ℝ → ℝ := fun t ↦ f (x₀ + t * h)
  let R : ℝ → ℝ := fun t ↦ g t - P t
  have hint_h : 0 ≤ ∫ᵛ t, g t ∂<•μ := by
    simpa [g, add_sub_cancel_left] using hint (x₀, x₀ + h) hp_mem_Ω
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    hf.continuousOn.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ by
        simpa [add_sub_cancel_left] using
          add_mul_sub_mem_of_mem_upperSimplex (p := (x₀, x₀ + h)) hI_conv
            ⟨hx₀, hx₀h_I, by linarith⟩ ht
  have hg_int := integrable_of_continuousOn_of_totalVariation_compl_eq_zero μ isCompact_Icc hsupp
    hg_cont
  have hck_int : ∀ k : ℕ, μ.Integrable (fun t : ℝ ↦ c k * t ^ k) := fun k ↦
    integrable_of_continuousOn_of_totalVariation_compl_eq_zero μ isCompact_Icc hsupp
      (continuous_const.mul (continuous_pow k)).continuousOn
  have hP_int := VectorMeasure.Integrable.fun_finsetSum (Finset.range (n + 1)) fun k _ ↦ hck_int k
  have hP_int_eval : ∫ᵛ t, P t ∂<•μ =
      (n.factorial : ℝ)⁻¹ * (signedMoment μ n * iteratedDeriv n f x₀) * h ^ n := by
    have hsum := VectorMeasure.integral_finsetSum (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
      (Finset.range (n + 1)) (f := fun k t ↦ c k * t ^ k) fun k _ ↦ hck_int k
    change ∫ᵛ t, P t ∂<•μ = ∑ i ∈ Finset.range (n + 1), ∫ᵛ x, c i * x ^ i ∂<•μ at hsum
    have hterm : ∀ k : ℕ, (∫ᵛ t, c k * t ^ k ∂<•μ) = c k * signedMoment μ k := fun k ↦ by
      simpa [smul_eq_mul, signedMoment_apply] using
        VectorMeasure.integral_smul (f := fun t : ℝ ↦ t ^ k) μ
          (ContinuousLinearMap.lsmul ℝ ℝ).flip (c k)
    rw [hsum]; simp_rw [hterm]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
      rw [hmom k (Finset.mem_range.mp hk), mul_zero], zero_add]; dsimp only [c]; ring
  have hR_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |R t| ≤ ε * h ^ n := fun t ht ↦ by
    have hPt : P t = taylorWithinEval f n I x₀ (x₀ + t * h) := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_of_isOpen hI_open hx₀, smul_eq_mul]; dsimp only [c]; ring
    dsimp only [R, g]; rw [hPt]
    have hle : ‖f (x₀ + t * h) - taylorWithinEval f n I x₀ (x₀ + t * h)‖ ≤
        ε * ‖(x₀ + t * h - x₀) ^ n‖ := hball_taylor (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg (mul_nonneg ht.1 hh_pos.le)]
      exact (mul_le_of_le_one_left hh_pos.le ht.2).trans_lt hh_lt₃)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_pow,
      abs_of_nonneg (mul_nonneg ht.1 hh_pos.le), mul_pow] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (pow_nonneg hh_pos.le n) (pow_le_one₀ ht.1 ht.2)) hε.le)
  have hupp : ∫ᵛ x, R x ∂<•μ ≤ (ε * h ^ n) * μ.totalVariation.real Set.univ :=
    (abs_le.mp (abs_integral_le_of_abs_le_on_of_totalVariation_compl_eq_zero μ hsupp
      (mul_nonneg hε.le (pow_nonneg hh_pos.le n)) hR_bound)).2
  have hsplit : (∫ᵛ x, g x ∂<•μ) = (∫ᵛ x, P x ∂<•μ) + (∫ᵛ x, R x ∂<•μ) := by
    have hPR : P + R = g := by ext t; dsimp only [Pi.add_apply, R]; ring
    rw [← hPR]
    exact VectorMeasure.integral_add (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) hP_int
      (hg_int.sub hP_int)
  rw [hsplit, hP_int_eval] at hint_h
  have hdiv : 0 ≤ ((n.factorial : ℝ)⁻¹ * (signedMoment μ n * iteratedDeriv n f x₀) +
        ε * μ.totalVariation.real Set.univ) * h ^ n := by
    rw [show ((n.factorial : ℝ)⁻¹ * (signedMoment μ n * iteratedDeriv n f x₀) +
        ε * μ.totalVariation.real Set.univ) * h ^ n =
      (n.factorial : ℝ)⁻¹ * (signedMoment μ n * iteratedDeriv n f x₀) * h ^ n +
        (ε * h ^ n) * μ.totalVariation.real Set.univ by ring]; linarith [hint_h, hupp]
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmul_fac := mul_nonneg hfac_pos.le (nonneg_of_mul_nonneg_left hdiv (pow_pos hh_pos n))
  have hcancel : (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ *
        (signedMoment μ n * iteratedDeriv n f x₀) + ε * μ.totalVariation.real Set.univ) =
      signedMoment μ n * iteratedDeriv n f x₀ +
        ε * (μ.totalVariation.real Set.univ * (n.factorial : ℝ)) := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul]; ring
  have hεD : ε * (μ.totalVariation.real Set.univ * (n.factorial : ℝ)) ≤ δ₀ :=
    (mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) hε.le).trans_eq
      (div_mul_cancel₀ δ₀ hD_pos.ne')
  linarith

private lemma mollified_segment_integral_nonneg {K : Set ℝ} {g f : ℝ → ℝ} (hg_cont : Continuous g)
    {M_g : ℝ} (hg_bound : ∀ w : ℝ, ‖g w‖ ≤ M_g) (hg_eq : ∀ w ∈ K, g w = f w)
    (φ : ContDiffBump (0 : ℝ)) (μ : SignedMeasure ℝ)
    (hsupp : μ.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0) {p : ℝ × ℝ}
    (hpK : ∀ s ∈ Metric.ball (0 : ℝ) φ.rOut, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      p.1 + t * (p.2 - p.1) - s ∈ K)
    (hp_int : ∀ s ∈ Metric.ball (0 : ℝ) φ.rOut,
      0 ≤ ∫ᵛ t, f ((p.1 - s) + t * ((p.2 - s) - (p.1 - s))) ∂<•μ) :
    0 ≤ ∫ᵛ t, (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)
      (p.1 + t * (p.2 - p.1)) ∂<•μ := by
  let B : Set ℝ := Metric.ball (0 : ℝ) φ.rOut
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let H : ℝ → ℝ → ℝ := fun s t ↦ φ.normed volume s * g (p.1 + t * (p.2 - p.1) - s)
  have hH_cont : Continuous (Function.uncurry H) :=
    (φ.continuous_normed.comp continuous_fst).mul
      (hg_cont.comp ((continuous_const.add (continuous_snd.mul continuous_const)).sub
        continuous_fst))
  let C_φ : ℝ := 1 / volume.real (Metric.closedBall (0 : ℝ) φ.rIn)
  have hH_bound : ∀ q : ℝ × ℝ, ‖Function.uncurry H q‖ ≤ max C_φ 0 * M_g := fun ⟨s, _⟩ ↦ by
    dsimp only [Function.uncurry, H]; rw [norm_mul]
    refine mul_le_mul ?_ (hg_bound _) (norm_nonneg _) (le_max_right _ _)
    rw [Real.norm_of_nonneg (φ.nonneg_normed s)]
    exact (φ.normed_le_div_measure_closedBall_rIn volume s).trans (le_max_left _ _)
  have hconv_eq : ∀ u : ℝ, (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) u =
      ∫ s in B, φ.normed volume s * g (u - s) ∂volume := fun u ↦ by
    rw [convolution_lsmul]; symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    simp [Function.notMem_support.mp (by rwa [φ.support_normed_eq (μ := volume)])]
  let μp : Measure ℝ := μ.toJordanDecomposition.posPart
  let μn : Measure ℝ := μ.toJordanDecomposition.negPart
  have hHp : Integrable (Function.uncurry H) ((volume.restrict B).prod μp) :=
    Integrable.of_bound hH_cont.aestronglyMeasurable _ (Eventually.of_forall hH_bound)
  have hHn : Integrable (Function.uncurry H) ((volume.restrict B).prod μn) :=
    Integrable.of_bound hH_cont.aestronglyMeasurable _ (Eventually.of_forall hH_bound)
  have hF_smooth : ContDiff ℝ ∞ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hg_cont.locallyIntegrable
  have hF_int : μ.Integrable (fun t ↦
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (p.1 + t * (p.2 - p.1))) :=
    integrable_of_continuousOn_of_totalVariation_compl_eq_zero μ isCompact_Icc hsupp
      (hF_smooth.continuous.comp
        (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
  rw [integral_eq_posPart_sub_negPart μ hF_int]; simp_rw [hconv_eq]
  change (∫ t, (∫ s in B, H s t ∂volume) ∂μp) - (∫ t, (∫ s in B, H s t ∂volume) ∂μn) ≥ 0
  have hHp_left : Integrable (fun s ↦ ∫ t, H s t ∂μp) (volume.restrict B) := hHp.integral_prod_left
  have hHn_left : Integrable (fun s ↦ ∫ t, H s t ∂μn) (volume.restrict B) := hHn.integral_prod_left
  rw [← integral_integral_swap hHp, ← integral_integral_swap hHn, ← integral_sub hHp_left hHn_left]
  refine setIntegral_nonneg measurableSet_ball fun s hs ↦ ?_
  have hgs_int : μ.Integrable (fun t ↦ g (p.1 + t * (p.2 - p.1) - s)) :=
    integrable_of_continuousOn_of_totalVariation_compl_eq_zero μ isCompact_Icc hsupp
      (hg_cont.comp ((continuous_const.add
        (continuous_id.mul continuous_const)).sub continuous_const)).continuousOn
  dsimp only [H]
  rw [integral_const_mul, integral_const_mul, ← mul_sub,
    ← integral_eq_posPart_sub_negPart μ hgs_int]
  have hae_gf : (fun t ↦ g (p.1 + t * (p.2 - p.1) - s)) =ᵐ[μ.variation]
      (fun t ↦ f ((p.1 - s) + t * ((p.2 - s) - (p.1 - s)))) := by
    rw [← μ.totalVariation_eq_variation]
    filter_upwards [ae_iff.mpr hsupp] with t ht using by rw [hg_eq _ (hpK s hs t ht)]; congr 1; ring
  rw [VectorMeasure.integral_congr_ae hae_gf]
  exact mul_nonneg (φ.nonneg_normed s) (hp_int s hs)

/-- **Bessenyei–Páles (2010) signed-measure integral characterization (`1 ≤ n`):** let `I ⊆ ℝ` be
open and convex, `Ω ⊆ upperSimplex I` relatively open containing `diagSet I`, and `μ` supported on
`[0, 1]` with `∀ k < n, signedMoment μ k = 0`. If `f : ℝ → ℝ` is continuous on `I` and satisfies
`0 ≤ ∫ᵛ t, f (p.1 + t * (p.2 - p.1)) ∂<•μ` on `Ω`, then `x ↦ signedMoment μ n * f x` is
`(n - 1)`-convex on `I`. -/
theorem bessenyei_pales {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {Ω : Set (ℝ × ℝ)} (hΩ_sub : Ω ⊆ upperSimplex I)
    (hΩ_open : IsOpen ((Subtype.val : upperSimplex I → ℝ × ℝ) ⁻¹' Ω)) (hdiag : diagSet I ⊆ Ω)
    (μ : SignedMeasure ℝ) (hsupp : μ.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ k < n, signedMoment μ k = 0) {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hint : ∀ p ∈ Ω, 0 ≤ ∫ᵛ t, f (p.1 + t * (p.2 - p.1)) ∂<•μ) :
    IsConvexOfOrderOn (n - 1) I (fun x ↦ signedMoment μ n * f x) := by
  rw [isConvexOfOrderOn_iff_strictMono]
  obtain ⟨U, hU_open, hΩU⟩ := (isOpen_preimage_upperSimplex_iff hΩ_sub).mp hΩ_open
  intro x hx_mono hxI
  let a₀ : ℝ := x 0; let b₀ : ℝ := x (Fin.last ((n - 1) + 1))
  have hab₀ : a₀ ≤ b₀ := hx_mono.monotone (Fin.zero_le _)
  let V : Set (ℝ × ℝ) := U ∩ (I ×ˢ I)
  have hdiag_V : diagSet (Set.Icc a₀ b₀) ⊆ V := by
    rintro ⟨z, w⟩ hzw; obtain ⟨hz, hzw_eq⟩ : z ∈ Set.Icc a₀ b₀ ∧ z = w := hzw; subst hzw_eq
    have hzI := hI_conv.ordConnected.out (hxI 0) (hxI _) hz
    exact ⟨(hΩU ▸ hdiag ⟨hzI, rfl⟩).1, hzI, hzI⟩
  obtain ⟨δ, hδ_pos, hthick_V⟩ := (isCompact_diagSet isCompact_Icc).exists_thickening_subset_open
    (hU_open.inter (hI_open.prod hI_open)) hdiag_V
  let r : ℝ := δ / 4
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  let c : ℝ := a₀ - r; let d : ℝ := b₀ + r
  have hwide_le : c - 2 * r ≤ d + 2 * r := by dsimp only [c, d]; linarith
  let K_wide : Set ℝ := Set.Icc (c - 2 * r) (d + 2 * r)
  have hK_sub_I : K_wide ⊆ I := by
    have hleft : (c - 2 * r, a₀) ∈ V := hthick_V <| Metric.mem_thickening_iff.mpr
      ⟨(a₀, a₀), ⟨⟨le_rfl, hab₀⟩, rfl⟩, by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]; dsimp only [c, r]
        rw [show a₀ - δ / 4 - 2 * (δ / 4) - a₀ = -(3 * δ / 4) by ring, abs_neg,
          abs_of_pos (by positivity)]; exact max_lt (by linarith) hδ_pos⟩
    have hright : (d + 2 * r, b₀) ∈ V := hthick_V <| Metric.mem_thickening_iff.mpr
      ⟨(b₀, b₀), ⟨⟨hab₀, le_rfl⟩, rfl⟩, by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]; dsimp only [d, r]
        rw [show b₀ + δ / 4 + 2 * (δ / 4) - b₀ = 3 * δ / 4 by ring,
          abs_of_pos (by positivity)]; exact max_lt (by linarith) hδ_pos⟩
    exact fun _ hz ↦ hI_conv.ordConnected.out hleft.2.1 hright.2.1 hz
  let g : ℝ → ℝ := fun w ↦ f (Set.projIcc (c - 2 * r) (d + 2 * r) hwide_le w)
  have hg_cont : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp (hf.mono hK_sub_I)).comp continuous_projIcc
  have hg_eq : ∀ w ∈ K_wide, g w = f w := fun w hw ↦ by
    dsimp only [g]; rw [Set.projIcc_of_mem hwide_le hw]
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.mono hK_sub_I)
  have hg_bound : ∀ w : ℝ, ‖g w‖ ≤ max M_g 0 := fun w ↦
    (hM_g _ (Set.projIcc (c - 2 * r) (d + 2 * r) hwide_le w).2).trans (le_max_left _ _)
  let J : Set ℝ := Set.Ioo c d; let Ω_J : Set (ℝ × ℝ) := {p ∈ upperSimplex J | p.2 - p.1 < r}
  have hΩ_J_sub : Ω_J ⊆ upperSimplex J := fun _ hp ↦ hp.1
  have hΩ_J_open : IsOpen ((Subtype.val : upperSimplex J → ℝ × ℝ) ⁻¹' Ω_J) :=
    (isOpen_preimage_upperSimplex_iff hΩ_J_sub).mpr ⟨{p : ℝ × ℝ | p.2 - p.1 < r},
      isOpen_lt (continuous_snd.sub continuous_fst) continuous_const,
      by ext p; simp [Ω_J, and_comm]⟩
  have hshift_Ω : ∀ p ∈ Ω_J, ∀ s : ℝ, |s| < r → (p.1 - s, p.2 - s) ∈ Ω := by
    intro p ⟨⟨hp1, _, hple⟩, hsub_lt⟩ s hs
    let w₀ : ℝ := max a₀ (min b₀ p.1)
    have hw₀_mem : w₀ ∈ Set.Icc a₀ b₀ := ⟨le_max_left _ _, max_le hab₀ (min_le_left _ _)⟩
    have hdist_p1 : |p.1 - w₀| ≤ r := by
      dsimp only [w₀, c, d] at hp1 ⊢
      rcases le_total p.1 b₀ with hpb | hbp
      · rw [min_eq_right hpb]; rcases le_total a₀ p.1 with hap | hpa
        · rw [max_eq_right hap, sub_self, abs_zero]; exact hr_pos.le
        · rw [max_eq_left hpa, abs_of_nonpos (by linarith)]; linarith [hp1.1]
      · rw [min_eq_left hbp, max_eq_right hab₀, abs_of_nonneg (by linarith)]; linarith [hp1.2]
    have hV_mem : (p.1 - s, p.2 - s) ∈ V := hthick_V <| Metric.mem_thickening_iff.mpr
      ⟨(w₀, w₀), ⟨hw₀_mem, rfl⟩, by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hd1 : |(p.1 - s) - w₀| ≤ |p.1 - w₀| + |s| := by
          rw [show (p.1 - s) - w₀ = (p.1 - w₀) - s by ring]; exact abs_sub _ _
        have hd2 : |(p.2 - s) - w₀| ≤ (p.2 - p.1) + |p.1 - w₀| + |s| := by
          have h1 := abs_add_le (p.2 - p.1) ((p.1 - w₀) - s)
          rw [show (p.2 - p.1) + ((p.1 - w₀) - s) = (p.2 - s) - w₀ by ring,
            abs_of_nonneg (sub_nonneg.mpr hple)] at h1
          linarith [abs_sub (p.1 - w₀) s]
        dsimp only [r] at hdist_p1 hsub_lt hs; exact max_lt (by linarith) (by linarith)⟩
    exact hΩU.symm ▸ ⟨hV_mem.1, hV_mem.2.1, hV_mem.2.2, sub_le_sub_right hple s⟩
  let εSeq : ℕ → ℝ := fun m ↦ r / ((m : ℝ) + 2)
  have hε_pos : ∀ m : ℕ, 0 < εSeq m := fun m ↦ by dsimp only [εSeq]; positivity
  have hε_lt_r : ∀ m : ℕ, εSeq m < r := fun m ↦
    div_lt_self hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let φ : ℕ → ContDiffBump (0 : ℝ) :=
    fun m ↦ ⟨εSeq m / 2, εSeq m, half_pos (hε_pos m), half_lt_self (hε_pos m)⟩
  let F : ℕ → ℝ → ℝ := fun m ↦ (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hF_smooth : ∀ m : ℕ, ContDiff ℝ ∞ (F m) := fun m ↦
    (φ m).hasCompactSupport_normed.contDiff_convolution_left _ (φ m).contDiff_normed
      hg_cont.locallyIntegrable
  have hF_conv : ∀ m : ℕ, IsConvexOfOrderOn (n - 1) J (fun z ↦ signedMoment μ n * F m z) := by
    intro m
    refine bessenyei_pales_smooth hn isOpen_Ioo (convex_Ioo c d) hΩ_J_sub hΩ_J_open
      (fun p ⟨hpJ, hpeq⟩ ↦ ⟨⟨hpJ, hpeq ▸ hpJ, hpeq.le⟩, by rw [← hpeq, sub_self]; exact hr_pos⟩)
      μ hsupp hmom ((hF_smooth m).of_le (by simp)).contDiffOn fun p hp ↦ ?_
    refine mollified_segment_integral_nonneg hg_cont hg_bound hg_eq (φ m)
      μ hsupp (fun s hs t ht ↦ ?_) (fun s hs ↦ ?_)
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      have hs_abs : |s| < r := hs.trans (hε_lt_r m)
      have hsub_nn : 0 ≤ t * (p.2 - p.1) := mul_nonneg ht.1 (sub_nonneg.mpr hp.1.2.2)
      have hsub_le : t * (p.2 - p.1) ≤ p.2 - p.1 :=
        mul_le_of_le_one_left (sub_nonneg.mpr hp.1.2.2) ht.2
      exact ⟨by linarith [hp.1.1.1, (abs_lt.mp hs_abs).2],
        by linarith [hp.1.2.1.2, (abs_lt.mp hs_abs).1]⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      exact hint _ (hshift_Ω p hp s (hs.trans (hε_lt_r m)))
  have hrOut : Tendsto (fun m : ℕ ↦ (φ m).rOut) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa [φ, εSeq, div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hF_lim : ∀ u ∈ J,
      Tendsto (fun m : ℕ ↦ signedMoment μ n * F m u) atTop (𝓝 (signedMoment μ n * f u)) := by
    intro u hu
    have hconv := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hrOut hg_cont u
    rw [hg_eq u ⟨by linarith [hu.1], by linarith [hu.2]⟩] at hconv
    exact tendsto_const_nhds.mul hconv
  exact (isConvexOfOrderOn_of_tendsto (Eventually.of_forall hF_conv) hF_lim) x
    hx_mono.injective fun i ↦
      ⟨by dsimp only [c, a₀]; linarith [hx_mono.monotone (Fin.zero_le i)],
        by dsimp only [d, b₀]; linarith [hx_mono.monotone (Fin.le_last i)]⟩

/-- **Bessenyei–Páles specialization to a difference of two finite Borel measures on `[0, 1]`:** if
`ν₁, ν₂ : Measure ℝ` are finite Borel measures supported on `Set.Icc 0 1`, `1 ≤ n`,
`∀ k < n, ∫ t, t ^ k ∂ν₁ = ∫ t, t ^ k ∂ν₂`, and `f : ℝ → ℝ` is continuous on open convex `I` with
`∫ t, f (p.1 + t * (p.2 - p.1)) ∂ν₁ ≤ ∫ t, f (p.1 + t * (p.2 - p.1)) ∂ν₂` on `Ω`, then
`x ↦ ((∫ t, t ^ n ∂ν₂) - (∫ t, t ^ n ∂ν₁)) * f x` is `(n - 1)`-convex on `I`. -/
theorem bessenyei_pales_measure_sub {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {Ω : Set (ℝ × ℝ)} (hΩ_sub : Ω ⊆ upperSimplex I)
    (hΩ_open : IsOpen ((Subtype.val : upperSimplex I → ℝ × ℝ) ⁻¹' Ω)) (hdiag : diagSet I ⊆ Ω)
    {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hν₂ : ν₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ k < n, ∫ t, t ^ k ∂ν₁ = ∫ t, t ^ k ∂ν₂) {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hint : ∀ p ∈ Ω, ∫ t, f (p.1 + t * (p.2 - p.1)) ∂ν₁ ≤ ∫ t, f (p.1 + t * (p.2 - p.1)) ∂ν₂) :
    IsConvexOfOrderOn (n - 1) I (fun x ↦ ((∫ t, t ^ n ∂ν₂) - (∫ t, t ^ n ∂ν₁)) * f x) := by
  let μ : SignedMeasure ℝ := ν₂.toSignedMeasure - ν₁.toSignedMeasure
  have hsupp : μ.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [μ.totalVariation_eq_variation]
    exact nonpos_iff_eq_zero.mp ((VectorMeasure.variation_sub_le _).trans (by simp [hν₁, hν₂]))
  have hpow_int : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ρ (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      ∀ k : ℕ, Integrable (fun t : ℝ ↦ t ^ k) ρ := fun ρ _ hρ k ↦ by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρ)]
    exact (continuous_pow k).continuousOn.integrableOn_compact isCompact_Icc
  have hμ_mom : ∀ k < n, signedMoment μ k = 0 := fun k hk ↦ by
    rw [signedMoment_toSignedMeasure_sub (hpow_int ν₂ hν₂ k) (hpow_int ν₁ hν₁ k), hmom k hk,
      sub_self]
  rw [← signedMoment_toSignedMeasure_sub (hpow_int ν₂ hν₂ n) (hpow_int ν₁ hν₁ n)]
  refine bessenyei_pales hn hI_open hI_conv hΩ_sub hΩ_open hdiag μ hsupp hμ_mom hf fun p hp ↦ ?_
  have hg_cont : ContinuousOn (fun t : ℝ ↦ f (p.1 + t * (p.2 - p.1))) (Set.Icc 0 1) :=
    hf.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ add_mul_sub_mem_of_mem_upperSimplex hI_conv (hΩ_sub hp) ht
  have hg₂ : Integrable (fun t : ℝ ↦ f (p.1 + t * (p.2 - p.1))) ν₂ := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν₂)]
    exact hg_cont.integrableOn_compact isCompact_Icc
  have hg₁ : Integrable (fun t : ℝ ↦ f (p.1 + t * (p.2 - p.1))) ν₁ := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν₁)]
    exact hg_cont.integrableOn_compact isCompact_Icc
  rw [VectorMeasure.integral_sub_vectorMeasure (by simpa [VectorMeasure.Integrable] using hg₂)
    (by simpa [VectorMeasure.Integrable] using hg₁), VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  exact sub_nonneg.mpr (hint p hp)

end BessenyeiPalesTheorem

section DiscreteSpecializations

private lemma integrable_vectorMeasure_dirac (a c : ℝ) (g : ℝ → ℝ) :
    (VectorMeasure.dirac a c).Integrable g := by
  rw [VectorMeasure.Integrable, VectorMeasure.variation_dirac]
  have hd : Integrable g (Measure.dirac a) := integrable_dirac (by simp [eNorm_lt_top])
  simpa [eNorm_eq_nnNorm] using hd.smul_measure (ENNReal.coe_ne_top (r := ‖c‖₊))

private lemma variation_dirac_compl_Icc_eq_zero {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    (VectorMeasure.dirac a c).variation (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [VectorMeasure.variation_dirac, smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp [ha]

private lemma prod_range_add_one_eq_factorial (k : ℕ) :
    (∏ m ∈ Finset.range k, ((m : ℝ) + 1)) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

private lemma prod_erase_equidistant_inv {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    (∏ l ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
        (((j : ℕ) : ℝ) / (n : ℝ) - ((l : ℕ) : ℝ) / (n : ℝ))⁻¹) =
      ((n : ℝ) ^ n / (n.factorial : ℝ)) * ((-1 : ℝ) ^ (n - (j : ℕ)) * (n.choose j : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hj_le : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
  have hprod_fin :
      (∏ l ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, (((j : ℕ) : ℝ) - ((l : ℕ) : ℝ))) =
        (∏ l ∈ (Finset.range (n + 1)).erase (j : ℕ), (((j : ℕ) : ℝ) - (l : ℝ))) :=
    Finset.prod_bij (fun (l : Fin (n + 1)) _ ↦ (l : ℕ))
      (fun l hl ↦ Finset.mem_erase.mpr
        ⟨Fin.val_ne_of_ne (Finset.mem_erase.mp hl).1, Finset.mem_range.mpr l.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp (Finset.mem_erase.mp hm).2⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hm).1 (congrArg Fin.val h),
          Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
  have herase_split : (Finset.range (n + 1)).erase (j : ℕ) =
      Finset.range (j : ℕ) ∪ Finset.Ico ((j : ℕ) + 1) (n + 1) := by
    ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (j : ℕ)) (Finset.Ico ((j : ℕ) + 1) (n + 1)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2; omega
  have hleft :
      (∏ l ∈ Finset.range (j : ℕ), (((j : ℕ) : ℝ) - (l : ℝ))) = ((j : ℕ).factorial : ℝ) := by
    rw [← Finset.prod_range_reflect]
    refine (Finset.prod_congr rfl fun m hm ↦ ?_).trans (prod_range_add_one_eq_factorial j)
    have hm_lt : m < (j : ℕ) := Finset.mem_range.mp hm
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hright : (∏ l ∈ Finset.Ico ((j : ℕ) + 1) (n + 1), (((j : ℕ) : ℝ) - (l : ℝ))) =
      (-1 : ℝ) ^ (n - (j : ℕ)) * ((n - (j : ℕ)).factorial : ℝ) := by
    rw [Finset.prod_Ico_eq_prod_range, show n + 1 - ((j : ℕ) + 1) = n - (j : ℕ) by omega]
    have hcongr : (∏ m ∈ Finset.range (n - (j : ℕ)),
        (((j : ℕ) : ℝ) - (((j : ℕ) + 1 + m : ℕ) : ℝ))) =
          ∏ m ∈ Finset.range (n - (j : ℕ)), ((-1 : ℝ) * ((m : ℝ) + 1)) :=
      Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      prod_range_add_one_eq_factorial]
  have hcard : #((Finset.univ : Finset (Fin (n + 1))).erase j) = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  have hdenom : (∏ l ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
        (((j : ℕ) : ℝ) / (n : ℝ) - ((l : ℕ) : ℝ) / (n : ℝ))) =
      ((n : ℝ) ^ n)⁻¹ * ((-1 : ℝ) ^ (n - (j : ℕ)) *
        (((j : ℕ).factorial : ℝ) * ((n - (j : ℕ)).factorial : ℝ))) := by
    simp_rw [show ∀ l : Fin (n + 1), ((j : ℕ) : ℝ) / (n : ℝ) - ((l : ℕ) : ℝ) / (n : ℝ) =
      (n : ℝ)⁻¹ * (((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)) from fun _ ↦ by ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, inv_pow, hprod_fin, herase_split,
      Finset.prod_union hdisj, hleft, hright]; ring
  rw [Finset.prod_inv_distrib (s := (Finset.univ : Finset (Fin (n + 1))).erase j)
    (f := fun l : Fin (n + 1) ↦ ((j : ℕ) : ℝ) / (n : ℝ) - ((l : ℕ) : ℝ) / (n : ℝ)), hdenom]
  have hchoose : (n.choose j : ℝ) * (((j : ℕ).factorial : ℝ) * ((n - (j : ℕ)).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    exact_mod_cast (mul_assoc (n.choose j) (j : ℕ).factorial (n - (j : ℕ)).factorial ▸
      Nat.choose_mul_factorial_mul_factorial hj_le)
  have hjfac_ne := mul_ne_zero (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero (j : ℕ)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (j : ℕ))))
  have hsign_ne := pow_ne_zero (n - (j : ℕ)) (by norm_num : (-1 : ℝ) ≠ 0)
  have hsign_sq : (-1 : ℝ) ^ (n - (j : ℕ)) * (-1 : ℝ) ^ (n - (j : ℕ)) = 1 := by
    rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
  field_simp [hn_pos.ne', hfac_pos.ne', hjfac_ne, hsign_ne]
  rw [sq, hsign_sq, one_mul, ← hchoose]; ring

/-- The alternating binomial signed Borel measure
`μ^{(n)} = ∑_{j=0}^n (-1)^{n-j} (n.choose j) δ_{j/n}` on `[0, 1]`. -/
@[expose]
noncomputable def forwardDiffSignedMeasure (n : ℕ) : SignedMeasure ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    VectorMeasure.dirac ((j : ℝ) / (n : ℝ)) ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ))

theorem forwardDiffSignedMeasure_def (n : ℕ) : forwardDiffSignedMeasure n =
    ∑ j ∈ Finset.range (n + 1),
      VectorMeasure.dirac ((j : ℝ) / (n : ℝ)) ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ)) := rfl

private lemma variation_add_compl_Icc_eq_zero {μ₁ μ₂ : SignedMeasure ℝ}
    (h₁ : μ₁.variation (Set.Icc (0 : ℝ) 1)ᶜ = 0) (h₂ : μ₂.variation (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    (μ₁ + μ₂).variation (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
  nonpos_iff_eq_zero.mp ((VectorMeasure.variation_add_le _).trans
    (by rw [FunLike.coe_add, Pi.add_apply, h₁, h₂, add_zero]))

theorem totalVariation_compl_Icc_forwardDiffSignedMeasure {n : ℕ} (hn : 1 ≤ n) :
    (forwardDiffSignedMeasure n).totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [SignedMeasure.totalVariation_eq_variation, forwardDiffSignedMeasure_def]
  have hsum_zero : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ n) →
      (∑ j ∈ s, VectorMeasure.dirac ((j : ℝ) / (n : ℝ))
        ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ))).variation (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    intro s hs; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have ha_le : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs a (Finset.mem_cons_self a s)
      exact variation_add_compl_Icc_eq_zero
        (variation_dirac_compl_Icc_eq_zero ⟨div_nonneg (Nat.cast_nonneg a) hn_pos.le,
          (div_le_one hn_pos).mpr ha_le⟩ _)
        (ih fun j hj ↦ hs j (Finset.mem_cons_of_mem hj))
  exact hsum_zero (Finset.range (n + 1)) fun j hj ↦ Nat.le_of_lt_succ (Finset.mem_range.mp hj)

theorem integral_forwardDiffSignedMeasure (n : ℕ) (g : ℝ → ℝ) :
    ∫ᵛ t, g t ∂<•forwardDiffSignedMeasure n = ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * g ((j : ℝ) / (n : ℝ)) := by
  rw [forwardDiffSignedMeasure_def, VectorMeasure.integral_finsetSum_vectorMeasure
    (fun j _ ↦ integrable_vectorMeasure_dirac _ _ g)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [VectorMeasure.integral_dirac]; simp [mul_comm]

theorem integral_forwardDiffSignedMeasure_eq_dividedDiff {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    ∫ᵛ t, g t ∂<•forwardDiffSignedMeasure n = ((n.factorial : ℝ) / (n : ℝ) ^ n) *
      _root_.Lagrange.dividedDiff (fun j : Fin (n + 1) ↦ ((j : ℕ) : ℝ) / (n : ℝ)) g := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [integral_forwardDiffSignedMeasure, _root_.Lagrange.dividedDiff_apply, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prod_erase_equidistant_inv hn j]; field_simp [hn_pos.ne', hfac_pos.ne']

theorem signedMoment_forwardDiffSignedMeasure_eq_zero_of_lt {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    signedMoment (forwardDiffSignedMeasure n) k = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz_inj : Function.Injective (fun j : Fin (n + 1) ↦ ((j : ℕ) : ℝ) / (n : ℝ)) :=
    fun _ _ hij ↦ Fin.ext (Nat.cast_inj (R := ℝ).mp ((div_left_inj₀ hn_pos.ne').mp hij))
  rw [signedMoment_apply, integral_forwardDiffSignedMeasure_eq_dividedDiff hn,
    PaperLib.Lagrange.dividedDiff_pow_eq_zero_of_lt hz_inj hk, mul_zero]

theorem signedMoment_forwardDiffSignedMeasure_self {n : ℕ} (hn : 1 ≤ n) :
    signedMoment (forwardDiffSignedMeasure n) n = (n.factorial : ℝ) / (n : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hz_inj : Function.Injective (fun j : Fin (n + 1) ↦ ((j : ℕ) : ℝ) / (n : ℝ)) :=
    fun _ _ hij ↦ Fin.ext (Nat.cast_inj (R := ℝ).mp ((div_left_inj₀ hn_pos.ne').mp hij))
  rw [signedMoment_apply, integral_forwardDiffSignedMeasure_eq_dividedDiff hn,
    PaperLib.Lagrange.dividedDiff_pow_self_eq_one hz_inj, mul_one]

/-- **Forward-difference specialization of Bessenyei–Páles (`1 ≤ n`):** if `f : ℝ → ℝ` is
continuous on open convex `I` and `0 ≤ ∑_{j=0}^n (-1)^{n-j} (n.choose j) f(x + (j/n)(y - x))` on a
relatively open neighborhood `Ω ⊆ upperSimplex I` of `diagSet I`, then `f` is `(n - 1)`-convex on
`I`. -/
theorem bessenyei_pales_forwardDiff {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {Ω : Set (ℝ × ℝ)} (hΩ_sub : Ω ⊆ upperSimplex I)
    (hΩ_open : IsOpen ((Subtype.val : upperSimplex I → ℝ × ℝ) ⁻¹' Ω)) (hdiag : diagSet I ⊆ Ω)
    {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hfwd : ∀ p ∈ Ω, 0 ≤ ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * f (p.1 + ((j : ℝ) / (n : ℝ)) * (p.2 - p.1))) :
    IsConvexOfOrderOn (n - 1) I f := by
  have hbp := bessenyei_pales hn hI_open hI_conv hΩ_sub hΩ_open hdiag
    (forwardDiffSignedMeasure n) (totalVariation_compl_Icc_forwardDiffSignedMeasure hn)
    (fun k hk ↦ signedMoment_forwardDiffSignedMeasure_eq_zero_of_lt hn hk) hf fun p hp ↦ by
      rw [integral_forwardDiffSignedMeasure]; exact hfwd p hp
  rw [signedMoment_forwardDiffSignedMeasure_self hn] at hbp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine (hbp.const_mul (c := (n : ℝ) ^ n / (n.factorial : ℝ)) (by positivity)).congr fun x _ ↦ ?_
  dsimp only; field_simp [hn_pos.ne', hfac_pos.ne']

/-- The three-point midpoint-Jensen signed Borel measure
`μ^J = (1/2) μ^{(2)} = (1/2) δ_0 - δ_{1/2} + (1/2) δ_1` on `[0, 1]`. -/
@[expose]
noncomputable def midpointJensenSignedMeasure : SignedMeasure ℝ :=
  (1 / 2 : ℝ) • forwardDiffSignedMeasure 2

theorem midpointJensenSignedMeasure_def :
    midpointJensenSignedMeasure = (1 / 2 : ℝ) • forwardDiffSignedMeasure 2 := rfl

theorem totalVariation_compl_Icc_midpointJensenSignedMeasure :
    midpointJensenSignedMeasure.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [SignedMeasure.totalVariation_eq_variation, midpointJensenSignedMeasure_def,
    VectorMeasure.variation_smul, smul_apply, ← SignedMeasure.totalVariation_eq_variation,
    totalVariation_compl_Icc_forwardDiffSignedMeasure (by decide : 1 ≤ 2), smul_zero]

theorem integral_midpointJensenSignedMeasure (g : ℝ → ℝ) :
    ∫ᵛ t, g t ∂<•midpointJensenSignedMeasure = (g 0 + g 1) / 2 - g (1 / 2) := by
  rw [midpointJensenSignedMeasure_def, VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul,
    integral_forwardDiffSignedMeasure, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num; ring

theorem signedMoment_midpointJensenSignedMeasure_zero :
    signedMoment midpointJensenSignedMeasure 0 = 0 := by
  rw [midpointJensenSignedMeasure_def, signedMoment_smul,
    signedMoment_forwardDiffSignedMeasure_eq_zero_of_lt (by decide) (by decide), mul_zero]

@[simp]
theorem signedMoment_midpointJensenSignedMeasure_one :
    signedMoment midpointJensenSignedMeasure 1 = 0 := by
  rw [midpointJensenSignedMeasure_def, signedMoment_smul,
    signedMoment_forwardDiffSignedMeasure_eq_zero_of_lt (by decide) (by decide), mul_zero]

@[simp]
theorem signedMoment_midpointJensenSignedMeasure_two :
    signedMoment midpointJensenSignedMeasure 2 = 1 / 4 := by
  rw [midpointJensenSignedMeasure_def, signedMoment_smul,
    signedMoment_forwardDiffSignedMeasure_self (by decide)]
  norm_num

/-- **Midpoint-Jensen specialization of Bessenyei–Páles:** every continuous function `f : ℝ → ℝ` on
open convex `I` satisfying `f ((x + y) / 2) ≤ (f x + f y) / 2` on a relatively open neighborhood
`Ω ⊆ upperSimplex I` of `diagSet I` is `1`-convex (and hence convex) on `I`. -/
theorem bessenyei_pales_midpoint_jensen {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {Ω : Set (ℝ × ℝ)} (hΩ_sub : Ω ⊆ upperSimplex I)
    (hΩ_open : IsOpen ((Subtype.val : upperSimplex I → ℝ × ℝ) ⁻¹' Ω)) (hdiag : diagSet I ⊆ Ω)
    {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hmid : ∀ p ∈ Ω, f ((p.1 + p.2) / 2) ≤ (f p.1 + f p.2) / 2) :
    IsConvexOfOrderOn 1 I f ∧ ConvexOn ℝ I f := by
  have hf1 : IsConvexOfOrderOn 1 I f :=
    bessenyei_pales_forwardDiff (n := 2) (by decide) hI_open hI_conv hΩ_sub hΩ_open hdiag hf
      fun p hp ↦ by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
        rw [show p.1 + 1 / 2 * (p.2 - p.1) = (p.1 + p.2) / 2 by ring]; linarith [hmid p hp]
  exact ⟨hf1, (isConvexOfOrderOn_one_iff_convexOn hI_conv).mp hf1⟩

end DiscreteSpecializations

section SharpnessWitnesses

private lemma totalVariation_compl_Icc_dirac_sub {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : SignedMeasure.totalVariation
      (VectorMeasure.dirac a (1 : ℝ) - VectorMeasure.dirac b (1 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [SignedMeasure.totalVariation_eq_variation]
  refine nonpos_iff_eq_zero.mp ((VectorMeasure.variation_sub_le _).trans ?_)
  simp only [FunLike.coe_add, Pi.add_apply]
  rw [variation_dirac_compl_Icc_eq_zero ha, variation_dirac_compl_Icc_eq_zero hb, add_zero]

private lemma signedMoment_dirac_sub (a b : ℝ) (k : ℕ) :
    signedMoment (VectorMeasure.dirac a (1 : ℝ) - VectorMeasure.dirac b (1 : ℝ)) k =
      a ^ k - b ^ k := by
  rw [signedMoment_sub (integrable_vectorMeasure_dirac _ _ _)
    (integrable_vectorMeasure_dirac _ _ _), signedMoment_dirac, signedMoment_dirac]; ring

private lemma integral_dirac_sub (a b : ℝ) (g : ℝ → ℝ) :
    ∫ᵛ t, g t ∂<•(VectorMeasure.dirac a (1 : ℝ) - VectorMeasure.dirac b (1 : ℝ)) = g a - g b := by
  rw [VectorMeasure.integral_sub_vectorMeasure (integrable_vectorMeasure_dirac _ _ _)
    (integrable_vectorMeasure_dirac _ _ _), VectorMeasure.integral_dirac,
    VectorMeasure.integral_dirac]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]; ring

/-- **Sharpness of the leading moment sign `signedMoment μ n`:** for `μ = δ_0 - δ_1` on `[0, 1]`
(`n = 1`, `signedMoment μ 0 = 0`, `signedMoment μ 1 = -1 < 0`) and `f(x) = -x` on `ℝ`, the local
integral inequality holds on all of `upperSimplex Set.univ` and `signedMoment μ 1 * f` is
`0`-convex, whereas `f` itself is NOT `0`-convex on `ℝ`. -/
theorem exists_signedMoment_neg_not_isConvexOfOrderOn :
    ∃ (μ : SignedMeasure ℝ) (f : ℝ → ℝ),
      μ.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ signedMoment μ 0 = 0 ∧ signedMoment μ 1 < 0 ∧
      Continuous f ∧ (∀ p ∈ upperSimplex Set.univ, 0 ≤ ∫ᵛ t, f (p.1 + t * (p.2 - p.1)) ∂<•μ) ∧
      IsConvexOfOrderOn 0 Set.univ (fun x ↦ signedMoment μ 1 * f x) ∧
      ¬IsConvexOfOrderOn 0 Set.univ f := by
  let μ : SignedMeasure ℝ := VectorMeasure.dirac (0 : ℝ) 1 - VectorMeasure.dirac (1 : ℝ) 1
  let f : ℝ → ℝ := fun x ↦ -x
  have hm0 : signedMoment μ 0 = 0 := by rw [signedMoment_dirac_sub]; norm_num
  have hm1 : signedMoment μ 1 = -1 := by rw [signedMoment_dirac_sub]; norm_num
  refine ⟨μ, f, totalVariation_compl_Icc_dirac_sub ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩,
    hm0, by linarith, continuous_neg, ?_, ?_, ?_⟩
  · intro p ⟨_, _, hple⟩; dsimp only [μ, f]; rw [integral_dirac_sub]; linarith
  · rw [hm1, isConvexOfOrderOn_zero_iff_monotoneOn]; intro a _ b _ hab; dsimp only [f]; linarith
  · rw [isConvexOfOrderOn_zero_iff_monotoneOn]; intro hmono
    have h01 := hmono (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_le_one
    dsimp only [f] at h01; linarith

/-- **Sharpness of `diagSet I ⊆ Ω`:** on `I = (0, 3)`, `Ω = {p ∈ upperSimplex I | 2 < p.2 - p.1}`
is nonempty and relatively open in `upperSimplex I` omitting `diagSet I`, `μ = δ_1 - δ_0` has
`signedMoment μ 0 = 0` and `signedMoment μ 1 = 1 > 0`, and `f(x) = 3 x + sin(2 π x)` satisfies
`0 < ∫ᵛ t, f (x + t * (y - x)) ∂<•μ` on `Ω`, yet `signedMoment μ 1 * f` is NOT `0`-convex on `I`.
-/
theorem exists_not_diagSet_subset_not_isConvexOfOrderOn :
    ∃ (I : Set ℝ) (Ω : Set (ℝ × ℝ)) (μ : SignedMeasure ℝ) (f : ℝ → ℝ),
      IsOpen I ∧ Convex ℝ I ∧ Ω.Nonempty ∧ Ω ⊆ upperSimplex I ∧
      IsOpen ((Subtype.val : upperSimplex I → ℝ × ℝ) ⁻¹' Ω) ∧ ¬(diagSet I ⊆ Ω) ∧
      μ.totalVariation (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      signedMoment μ 0 = 0 ∧ 0 < signedMoment μ 1 ∧ ContDiff ℝ ∞ f ∧
      (∀ p ∈ Ω, 0 < ∫ᵛ t, f (p.1 + t * (p.2 - p.1)) ∂<•μ) ∧
      ¬IsConvexOfOrderOn 0 I (fun x ↦ signedMoment μ 1 * f x) := by
  let I : Set ℝ := Set.Ioo 0 3; let Ω : Set (ℝ × ℝ) := {p ∈ upperSimplex I | 2 < p.2 - p.1}
  let μ : SignedMeasure ℝ := VectorMeasure.dirac (1 : ℝ) 1 - VectorMeasure.dirac (0 : ℝ) 1
  let f : ℝ → ℝ := fun x ↦ 3 * x + Real.sin (2 * Real.pi * x)
  have hm0 : signedMoment μ 0 = 0 := by rw [signedMoment_dirac_sub]; norm_num
  have hm1 : signedMoment μ 1 = 1 := by rw [signedMoment_dirac_sub]; norm_num
  have hΩ_sub : Ω ⊆ upperSimplex I := fun _ hp ↦ hp.1
  refine ⟨I, Ω, μ, f, isOpen_Ioo, convex_Ioo 0 3,
    ⟨(1 / 4, 11 / 4), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩,
      by norm_num⟩,
    hΩ_sub, (isOpen_preimage_upperSimplex_iff hΩ_sub).mpr ⟨{p : ℝ × ℝ | 2 < p.2 - p.1},
      isOpen_lt continuous_const (continuous_snd.sub continuous_fst), by ext p; simp [Ω, and_comm]⟩,
    fun hsub ↦ by have hmem : ((1 : ℝ), (1 : ℝ)) ∈ Ω := hsub ⟨⟨by norm_num, by norm_num⟩, rfl⟩
                  linarith [hmem.2],
    totalVariation_compl_Icc_dirac_sub ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩,
    hm0, by linarith, by fun_prop, ?_, ?_⟩
  · intro p ⟨_, hp_gt⟩; dsimp only [μ, f]; rw [integral_dirac_sub]
    rw [show p.1 + (1 : ℝ) * (p.2 - p.1) = p.2 by ring,
      show p.1 + (0 : ℝ) * (p.2 - p.1) = p.1 by ring]
    linarith [Real.neg_one_le_sin (2 * Real.pi * p.2), Real.sin_le_one (2 * Real.pi * p.1)]
  · rw [hm1, isConvexOfOrderOn_zero_iff_monotoneOn]; intro hmono
    have hle := hmono (a := (1 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩
      (b := (3 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩ (by norm_num)
    dsimp only [f] at hle
    have hs1 : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hs2 : Real.sin (2 * Real.pi * (3 / 4 : ℝ)) = -1 := by
      rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
        Real.cos_pi]
    linarith

/-- **Sharpness of continuity of `f`:** there exists a discontinuous `ℚ`-linear function `f : ℝ → ℝ`
satisfying `0 ≤ ∫ᵛ t, f (p.1 + t * (p.2 - p.1)) ∂<•midpointJensenSignedMeasure` on
`upperSimplex Set.univ`, yet `signedMoment midpointJensenSignedMeasure 2 * f` is NOT `1`-convex on
`Set.univ`. -/
theorem exists_discontinuous_midpoint_jensen_not_isConvexOfOrderOn :
    ∃ f : ℝ → ℝ, ¬Continuous f ∧
      (∀ p ∈ upperSimplex Set.univ,
        0 ≤ ∫ᵛ t, f (p.1 + t * (p.2 - p.1)) ∂<•midpointJensenSignedMeasure) ∧
      ¬IsConvexOfOrderOn 1 Set.univ (fun x ↦ signedMoment midpointJensenSignedMeasure 2 * f x) := by
  let S : Submodule ℚ ℝ := Submodule.span ℚ {(1 : ℝ)}
  have hsqrt_notMem : Real.sqrt 2 ∉ S := fun hmem ↦ by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hmem
    rw [Rat.smul_def, mul_one] at hq; exact irrational_sqrt_two ⟨q, hq⟩
  obtain ⟨φ, hφ_ne, hφ_S⟩ := S.exists_dual_map_eq_bot_of_notMem hsqrt_notMem inferInstance
  let f : ℝ → ℝ := fun x ↦ (((φ (Real.sqrt 2))⁻¹ * φ x : ℚ) : ℝ)
  have hf_rat : ∀ q : ℚ, f (q : ℝ) = 0 := fun q ↦ by
    have hq_mem : (q : ℝ) ∈ S := Submodule.mem_span_singleton.mpr ⟨q, by simp [Rat.smul_def]⟩
    have hφq : φ (q : ℝ) = 0 := by
      have hmap : φ (q : ℝ) ∈ S.map φ := Submodule.mem_map_of_mem hq_mem
      rwa [hφ_S, Submodule.mem_bot] at hmap
    simp [f, hφq]
  have hf_sqrt : f (Real.sqrt 2) = 1 := by dsimp only [f]; rw [inv_mul_cancel₀ hφ_ne, Rat.cast_one]
  have hf_not_cont : ¬Continuous f := fun hcont ↦ by
    have heq := Rat.denseRange_cast.equalizer hcont continuous_const (funext hf_rat)
    linarith [congrFun heq (Real.sqrt 2)]
  refine ⟨f, hf_not_cont, ?_, ?_⟩
  · intro p _; rw [integral_midpointJensenSignedMeasure,
      show p.1 + (0 : ℝ) * (p.2 - p.1) = p.1 by ring,
      show p.1 + (1 : ℝ) * (p.2 - p.1) = p.2 by ring,
      show p.1 + (1 / 2 : ℝ) * (p.2 - p.1) = (1 / 2 : ℚ) • (p.1 + p.2) by
        rw [Rat.smul_def]; push_cast; ring]
    dsimp only [f]; rw [map_smul, map_add, smul_eq_mul]; push_cast; linarith
  · rw [signedMoment_midpointJensenSignedMeasure_two]; intro hconv
    have hconv_f : IsConvexOfOrderOn 1 Set.univ f :=
      (hconv.const_mul (c := 4) (by positivity)).congr fun _ _ ↦ by dsimp only; ring
    exact hf_not_cont (continuousOn_univ.mp
      (((isConvexOfOrderOn_one_iff_convexOn convex_univ).mp hconv_f).continuousOn isOpen_univ))

end SharpnessWitnesses

section MomentMatchingRigidity

private lemma iteratedDeriv_add_order (r k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv (r + k) f = iteratedDeriv r (iteratedDeriv k f) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_add, iteratedDeriv_succ, ih, ← iteratedDeriv_succ]

private lemma exists_smooth_isConvexOfOrderOn_not_higher {n m : ℕ} (hnm : n + 2 ≤ m) {c : ℝ}
    (hc : c ≠ 0) : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ IsConvexOfOrderOn n Set.univ F ∧
      ¬IsConvexOfOrderOn (m - 1) Set.univ (fun x ↦ c * F x) := by
  have ⟨S, hS_smooth, hS_deriv⟩ :
      ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ iteratedDeriv (n + 1) S = Real.sin := by
    rcases Nat.even_or_odd (n + 1) with ⟨p, hp⟩ | ⟨p, hp⟩
    · refine ⟨fun x ↦ (-1 : ℝ) ^ p * Real.sin x, by fun_prop, funext fun x ↦ ?_⟩
      rw [show n + 1 = 2 * p by omega, iteratedDeriv_const_mul_field,
        Real.iteratedDeriv_even_sin, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply,
        ← mul_assoc, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_mul]
    · refine ⟨fun x ↦ (-1 : ℝ) ^ (p + 1) * Real.cos x, by fun_prop, funext fun x ↦ ?_⟩
      rw [hp, iteratedDeriv_const_mul_field, Real.iteratedDeriv_odd_cos, Pi.mul_apply,
        Pi.pow_apply, Pi.neg_apply, Pi.one_apply, ← mul_assoc, ← mul_pow, mul_neg_one, neg_neg,
        one_pow, one_mul]
  let P : ℝ → ℝ := fun x ↦ x ^ (n + 1) / ((n + 1).factorial : ℝ)
  let F : ℝ → ℝ := fun x ↦ P x + S x
  have hF_smooth : ContDiff ℝ ∞ F := (by fun_prop : ContDiff ℝ ∞ P).add hS_smooth
  have hFn1 : iteratedDeriv (n + 1) F = fun x ↦ 1 + Real.sin x := funext fun x ↦ by
    have hadd : iteratedDeriv (n + 1) (P + S) x =
        iteratedDeriv (n + 1) P x + iteratedDeriv (n + 1) S x :=
      iteratedDeriv_add ((by fun_prop : ContDiff ℝ (n + 1 : ℕ) P).contDiffAt)
        (hS_smooth.contDiffAt.of_le (by simp))
    change iteratedDeriv (n + 1) (P + S) x = 1 + Real.sin x
    rw [hadd, hS_deriv]; dsimp only [P]
    rw [iteratedDeriv_div_const, iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero,
      mul_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))]
  have hF_conv : IsConvexOfOrderOn n Set.univ F :=
    isConvexOfOrderOn_of_contDiff_iteratedDeriv_nonneg (hF_smooth.of_le (by simp)) fun x _ ↦ by
      rw [hFn1]; linarith [Real.neg_one_le_sin x]
  refine ⟨F, hF_smooth, hF_conv, fun hhigher ↦ hc ?_⟩
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
  have hnonneg := (isConvexOfOrderOn_open_iff_iteratedDeriv_nonneg isOpen_univ convex_univ
    ((contDiff_const.mul hF_smooth).contDiffOn.of_le (by simp))).mp hhigher
  let r : ℕ := m - (n + 1)
  have hall : ∀ x : ℝ, 0 ≤ c * iteratedDeriv r Real.sin x := fun x ↦ by
    have hx := hnonneg x (Set.mem_univ x)
    rwa [hm_eq, iteratedDeriv_const_mul_field, show m = r + (n + 1) by omega,
      iteratedDeriv_add_order, hFn1, iteratedDeriv_const_add (by omega : 0 < r) 1] at hx
  rcases Nat.even_or_odd r with ⟨q, hq⟩ | ⟨q, hq⟩
  · have h1 := hall (Real.pi / 2); have h2 := hall (-(Real.pi / 2))
    rw [show r = 2 * q by omega, Real.iteratedDeriv_even_sin] at h1 h2
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Real.sin_pi_div_two,
      Real.sin_neg, mul_one, mul_neg] at h1 h2
    have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    have hzero : c * (-1 : ℝ) ^ q = 0 := by linarith
    rw [← mul_one c, ← hsq, ← mul_assoc, hzero, zero_mul]
  · have h1 := hall 0; have h2 := hall Real.pi
    rw [hq, Real.iteratedDeriv_odd_sin] at h1 h2
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Real.cos_zero, Real.cos_pi,
      mul_one, mul_neg] at h1 h2
    have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    have hzero : c * (-1 : ℝ) ^ q = 0 := by linarith
    rw [← mul_one c, ← hsq, ← mul_assoc, hzero, zero_mul]

private lemma integrable_of_continuous_of_compl_eq_zero {K : Set ℝ} (hK : IsCompact K)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ρ Kᶜ = 0) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g ρ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρ)]
  exact hg.continuousOn.integrableOn_compact hK

private lemma integral_pow_eq_of_forall_contDiff_isConvexOfOrderOn_univ_integral_le {n : ℕ}
    {ν₁ ν₂ : Measure ℝ}
    (hord : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → IsConvexOfOrderOn n Set.univ f →
      ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂)
    {k : ℕ} (hk : k ≤ n) : ∫ u, u ^ k ∂ν₁ = ∫ u, u ^ k ∂ν₂ := by
  have h1 := hord (fun u ↦ u ^ k) (by fun_prop) (isConvexOfOrderOn_pow_of_le hk Set.univ)
  have h2 := hord (fun u ↦ -(u ^ k)) (by fun_prop)
    (isConcaveOfOrderOn_iff_neg.mp (isConcaveOfOrderOn_pow_of_le hk Set.univ))
  rw [integral_neg, integral_neg] at h2; linarith

private lemma integral_pow_succ_le_of_forall_contDiff_isConvexOfOrderOn_univ_integral_le (n : ℕ)
    {ν₁ ν₂ : Measure ℝ}
    (hord : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → IsConvexOfOrderOn n Set.univ f →
      ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂) : ∫ u, u ^ (n + 1) ∂ν₁ ≤ ∫ u, u ^ (n + 1) ∂ν₂ :=
  hord (fun u ↦ u ^ (n + 1)) (by fun_prop) (isConvexOfOrderOn_pow_succ n)

private lemma not_forall_contDiff_isConvexOfOrderOn_univ_integral_le_of_eq_moments {m l : ℕ}
    (hml : m < l) {a b : ℝ} (hab : a < b) {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (hν₁ : ν₁ (Set.Icc a b)ᶜ = 0) (hν₂ : ν₂ (Set.Icc a b)ᶜ = 0)
    (hmom : ∀ k ≤ l, ∫ u, u ^ k ∂ν₁ = ∫ u, u ^ k ∂ν₂)
    (hne : ∫ u, u ^ (l + 1) ∂ν₁ ≠ ∫ u, u ^ (l + 1) ∂ν₂) :
    ¬∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → IsConvexOfOrderOn m Set.univ f →
      ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂ := by
  intro hord; have hba_pos : 0 < b - a := sub_pos.mpr hab
  let τ : ℝ → ℝ := fun u ↦ (u - a) / (b - a)
  have hτ_cont : Continuous τ := (continuous_id.sub continuous_const).div_const _
  let μ₁ : Measure ℝ := ν₁.map τ; let μ₂ : Measure ℝ := ν₂.map τ
  have hpre_Icc : τ ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = (Set.Icc a b)ᶜ := by
    ext u; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, τ]
    rw [div_nonneg_iff, div_le_one hba_pos]
    exact not_congr
      ⟨fun ⟨h1, _⟩ ↦ ⟨by rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith, by linarith⟩,
        fun ⟨_, _⟩ ↦ ⟨Or.inl ⟨by linarith, hba_pos.le⟩, by linarith⟩⟩
  have hμ₁_supp : μ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply hτ_cont.measurable measurableSet_Icc.compl, hpre_Icc, hν₁]
  have hμ₂_supp : μ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply hτ_cont.measurable measurableSet_Icc.compl, hpre_Icc, hν₂]
  have hmap_int : ∀ (ρ : Measure ℝ) (g : ℝ → ℝ), Continuous g →
      ∫ t, g t ∂ρ.map τ = ∫ u, g (τ u) ∂ρ := fun ρ g hg ↦
    integral_map hτ_cont.aemeasurable hg.aestronglyMeasurable
  have hbinom_int : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ρ (Set.Icc a b)ᶜ = 0 → ∀ k : ℕ,
      ∫ t, t ^ k ∂ρ.map τ = (b - a)⁻¹ ^ k *
        ∑ j ∈ Finset.range (k + 1), ((-a) ^ (k - j) * (k.choose j : ℝ)) * ∫ u, u ^ j ∂ρ := by
    intro ρ _ hρ k; rw [hmap_int ρ _ (continuous_pow k)]
    have hexp : ∀ u : ℝ, (τ u) ^ k = (b - a)⁻¹ ^ k *
        ∑ j ∈ Finset.range (k + 1), ((-a) ^ (k - j) * (k.choose j : ℝ)) * u ^ j := fun u ↦ by
      dsimp only [τ]; rw [div_eq_mul_inv, mul_pow, mul_comm _ ((b - a)⁻¹ ^ k),
        sub_eq_add_neg u a, add_pow]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp, integral_const_mul]
    rw [integral_finsetSum (Finset.range (k + 1))
      (f := fun j u ↦ ((-a) ^ (k - j) * (k.choose j : ℝ)) * u ^ j)
      fun j _ ↦ integrable_of_continuous_of_compl_eq_zero isCompact_Icc hρ
        (continuous_const.mul (continuous_pow j))]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  have hmom_lt : ∀ k < l + 1, ∫ t, t ^ k ∂μ₁ = ∫ t, t ^ k ∂μ₂ := fun k hk ↦ by
    rw [hbinom_int ν₁ hν₁ k, hbinom_int ν₂ hν₂ k]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj; rw [hmom j (by omega)]
  have hdiff_ne : (∫ t, t ^ (l + 1) ∂μ₂) - (∫ t, t ^ (l + 1) ∂μ₁) ≠ 0 := by
    rw [hbinom_int ν₂ hν₂ (l + 1), hbinom_int ν₁ hν₁ (l + 1), ← mul_sub]
    have hsplit : ∀ ρ : Measure ℝ, ∑ j ∈ Finset.range (l + 1 + 1),
          ((-a) ^ (l + 1 - j) * ((l + 1).choose j : ℝ)) * ∫ u, u ^ j ∂ρ =
        (∑ j ∈ Finset.range (l + 1),
          ((-a) ^ (l + 1 - j) * ((l + 1).choose j : ℝ)) * ∫ u, u ^ j ∂ρ) +
          ∫ u, u ^ (l + 1) ∂ρ := fun _ ↦ by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one]; ring
    have hlow_eq : ∑ j ∈ Finset.range (l + 1),
          ((-a) ^ (l + 1 - j) * ((l + 1).choose j : ℝ)) * ∫ u, u ^ j ∂ν₂ =
        ∑ j ∈ Finset.range (l + 1),
          ((-a) ^ (l + 1 - j) * ((l + 1).choose j : ℝ)) * ∫ u, u ^ j ∂ν₁ :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hmom j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hsplit ν₂, hsplit ν₁, hlow_eq, add_sub_add_left_eq_sub]
    exact mul_ne_zero (pow_ne_zero (l + 1) (inv_ne_zero hba_pos.ne')) (sub_ne_zero.mpr hne.symm)
  obtain ⟨F, hF_smooth, hF_conv, hF_not_higher⟩ :=
    exists_smooth_isConvexOfOrderOn_not_higher (by omega : m + 2 ≤ l + 1) hdiff_ne
  refine hF_not_higher <| bessenyei_pales_measure_sub (by omega : 1 ≤ l + 1) isOpen_univ
    convex_univ Subset.rfl ((isOpen_preimage_upperSimplex_iff Subset.rfl).mpr
      ⟨Set.univ, isOpen_univ, (Set.univ_inter _).symm⟩)
    (diagSet_subset_upperSimplex Set.univ) hμ₁_supp hμ₂_supp hmom_lt
    hF_smooth.continuous.continuousOn fun p ⟨_, _, hple⟩ ↦ ?_
  rw [hmap_int ν₁ _ (by fun_prop), hmap_int ν₂ _ (by fun_prop)]
  rcases eq_or_lt_of_le hple with heq | hlt
  · simp_rw [← heq, sub_self, mul_zero, add_zero]
    exact hord (fun _ ↦ F p.1) (by fun_prop) (isConvexOfOrderOn_const _)
  · have hslope_pos : 0 < (p.2 - p.1) / (b - a) := div_pos (sub_pos.mpr hlt) hba_pos
    let α : ℝ := p.1 - a * ((p.2 - p.1) / (b - a)); let β : ℝ := (p.2 - p.1) / (b - a)
    simp_rw [show (fun u : ℝ ↦ F (p.1 + τ u * (p.2 - p.1))) = fun u ↦ F (α + β * u) by
      ext u; dsimp only [τ, α, β]; congr 1; field_simp [hba_pos.ne']; ring]
    exact hord _ (hF_smooth.comp (by fun_prop))
      (by simpa using hF_conv.comp_affine_pos α hslope_pos)

private lemma integral_pow_succ_lt_of_forall_contDiff_isConvexOfOrderOn_univ_integral_le {n : ℕ}
    {a b : ℝ} (hab : a < b) {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (Set.Icc a b)ᶜ = 0) (hν₂ : ν₂ (Set.Icc a b)ᶜ = 0) (hne : ν₁ ≠ ν₂)
    (hord : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → IsConvexOfOrderOn n Set.univ f →
      ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂) : ∫ u, u ^ (n + 1) ∂ν₁ < ∫ u, u ^ (n + 1) ∂ν₂ := by
  refine lt_of_le_of_ne
    (integral_pow_succ_le_of_forall_contDiff_isConvexOfOrderOn_univ_integral_le n hord)
    fun heq_n1 ↦ ?_
  classical
  have hex_diff : ∃ m : ℕ, ∫ u, u ^ m ∂ν₁ ≠ ∫ u, u ^ m ∂ν₂ := by
    by_contra hall; push Not at hall
    exact hne (TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc hν₁ hν₂ hall)
  let m := Nat.find hex_diff
  have hm_ne : ∫ u, u ^ m ∂ν₁ ≠ ∫ u, u ^ m ∂ν₂ := Nat.find_spec hex_diff
  have hm_min : ∀ k < m, ∫ u, u ^ k ∂ν₁ = ∫ u, u ^ k ∂ν₂ :=
    fun k hk ↦ not_not.mp (Nat.find_min hex_diff hk)
  have hm_ge : n + 2 ≤ m := by
    by_contra hlt; push Not at hlt
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hmeq | hlt_n1
    · rw [hmeq] at hm_ne; exact hm_ne heq_n1
    · exact hm_ne (integral_pow_eq_of_forall_contDiff_isConvexOfOrderOn_univ_integral_le hord
        (Nat.le_of_lt_succ hlt_n1))
  exact not_forall_contDiff_isConvexOfOrderOn_univ_integral_le_of_eq_moments
    (l := m - 1) (by omega : n < m - 1) hab hν₁ hν₂ (fun k hk ↦ hm_min k (by omega))
    (by rwa [Nat.sub_add_cancel (by omega)]) hord

/-- **Moment matching up to degree `n` for measures on `[a, b]` ordered over `n`-convex functions:**
if `∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂` for every `f` that is `n`-convex on `Set.Icc a b`, then
`∫ u, u ^ k ∂ν₁ = ∫ u, u ^ k ∂ν₂` for every `k ≤ n`. -/
theorem integral_pow_eq_of_forall_isConvexOfOrderOn_integral_le {n : ℕ} {a b : ℝ}
    {ν₁ ν₂ : Measure ℝ}
    (hord : ∀ f : ℝ → ℝ, IsConvexOfOrderOn n (Set.Icc a b) f → ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂)
    {k : ℕ} (hk : k ≤ n) : ∫ u, u ^ k ∂ν₁ = ∫ u, u ^ k ∂ν₂ :=
  integral_pow_eq_of_forall_contDiff_isConvexOfOrderOn_univ_integral_le
    (fun f _ hf ↦ hord f (hf.mono (Set.subset_univ _))) hk

/-- **Degree-`(n + 1)` moment inequality for measures ordered over `n`-convex functions on
`Set.Icc a b`.** -/
theorem integral_pow_succ_le_of_forall_isConvexOfOrderOn_integral_le (n : ℕ) {a b : ℝ}
    {ν₁ ν₂ : Measure ℝ}
    (hord : ∀ f : ℝ → ℝ, IsConvexOfOrderOn n (Set.Icc a b) f → ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂) :
    ∫ u, u ^ (n + 1) ∂ν₁ ≤ ∫ u, u ^ (n + 1) ∂ν₂ :=
  integral_pow_succ_le_of_forall_contDiff_isConvexOfOrderOn_univ_integral_le n
    fun f _ hf ↦ hord f (hf.mono (Set.subset_univ _))

/-- **Strict `(n + 1)`-st moment separation for distinct finite Borel measures on `[a, b]` ordered
over `n`-convex functions on `Set.Icc a b`:** if `a < b`, `ν₁ ≠ ν₂` are finite Borel measures
supported on `Set.Icc a b`, and `∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂` for every `n`-convex `f` on
`Set.Icc a b`, then `∫ u, u ^ (n + 1) ∂ν₁ < ∫ u, u ^ (n + 1) ∂ν₂`. -/
theorem integral_pow_succ_lt_of_forall_isConvexOfOrderOn_integral_le {n : ℕ} {a b : ℝ}
    (hab : a < b) {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (Set.Icc a b)ᶜ = 0) (hν₂ : ν₂ (Set.Icc a b)ᶜ = 0) (hne : ν₁ ≠ ν₂)
    (hord : ∀ f : ℝ → ℝ, IsConvexOfOrderOn n (Set.Icc a b) f → ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂) :
    ∫ u, u ^ (n + 1) ∂ν₁ < ∫ u, u ^ (n + 1) ∂ν₂ :=
  integral_pow_succ_lt_of_forall_contDiff_isConvexOfOrderOn_univ_integral_le hab hν₁ hν₂ hne
    fun f _ hf ↦ hord f (hf.mono (Set.subset_univ _))

/-- **Strict `(n + 1)`-st moment separation for distinct finite Borel measures on `[a, b]` ordered
over `n`-convex functions on `Set.univ`.** -/
theorem integral_pow_succ_lt_of_forall_isConvexOfOrderOn_univ_integral_le {n : ℕ} {a b : ℝ}
    (hab : a < b) {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (Set.Icc a b)ᶜ = 0) (hν₂ : ν₂ (Set.Icc a b)ᶜ = 0) (hne : ν₁ ≠ ν₂)
    (hord : ∀ f : ℝ → ℝ, IsConvexOfOrderOn n Set.univ f → ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂) :
    ∫ u, u ^ (n + 1) ∂ν₁ < ∫ u, u ^ (n + 1) ∂ν₂ :=
  integral_pow_succ_lt_of_forall_contDiff_isConvexOfOrderOn_univ_integral_le hab hν₁ hν₂ hne
    fun f _ hf ↦ hord f hf

/-- **Compact-interval moment-matching rigidity (`m < l`, on `Set.Icc a b`):** if `a < b`,
`ν₁, ν₂ : Measure ℝ` are finite Borel measures supported on `Set.Icc a b`, `m < l`,
`∀ k ≤ l, ∫ u, u ^ k ∂ν₁ = ∫ u, u ^ k ∂ν₂`, and `∫ u, u ^ (l + 1) ∂ν₁ ≠ ∫ u, u ^ (l + 1) ∂ν₂`, then
`∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂` cannot hold for every `m`-convex function `f` on `Set.Icc a b`. -/
theorem not_forall_isConvexOfOrderOn_integral_le_of_eq_moments {m l : ℕ} (hml : m < l) {a b : ℝ}
    (hab : a < b) {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (Set.Icc a b)ᶜ = 0) (hν₂ : ν₂ (Set.Icc a b)ᶜ = 0)
    (hmom : ∀ k ≤ l, ∫ u, u ^ k ∂ν₁ = ∫ u, u ^ k ∂ν₂)
    (hne : ∫ u, u ^ (l + 1) ∂ν₁ ≠ ∫ u, u ^ (l + 1) ∂ν₂) :
    ¬∀ f : ℝ → ℝ, IsConvexOfOrderOn m (Set.Icc a b) f → ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂ :=
  fun hord ↦ not_forall_contDiff_isConvexOfOrderOn_univ_integral_le_of_eq_moments hml hab hν₁ hν₂
    hmom hne fun f _ hf ↦ hord f (hf.mono (Set.subset_univ _))

/-- **Global-domain moment-matching rigidity (`m < l`, on `Set.univ`):** if `a < b`,
`ν₁, ν₂ : Measure ℝ` are finite Borel measures supported on `Set.Icc a b`, `m < l`,
`∀ k ≤ l, ∫ u, u ^ k ∂ν₁ = ∫ u, u ^ k ∂ν₂`, and `∫ u, u ^ (l + 1) ∂ν₁ ≠ ∫ u, u ^ (l + 1) ∂ν₂`, then
`∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂` cannot hold for every `m`-convex function `f : ℝ → ℝ` on `Set.univ`.
-/
theorem not_forall_isConvexOfOrderOn_univ_integral_le_of_eq_moments {m l : ℕ} (hml : m < l)
    {a b : ℝ} (hab : a < b) {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (Set.Icc a b)ᶜ = 0) (hν₂ : ν₂ (Set.Icc a b)ᶜ = 0)
    (hmom : ∀ k ≤ l, ∫ u, u ^ k ∂ν₁ = ∫ u, u ^ k ∂ν₂)
    (hne : ∫ u, u ^ (l + 1) ∂ν₁ ≠ ∫ u, u ^ (l + 1) ∂ν₂) :
    ¬∀ f : ℝ → ℝ, IsConvexOfOrderOn m Set.univ f → ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂ :=
  fun hord ↦ not_forall_contDiff_isConvexOfOrderOn_univ_integral_le_of_eq_moments hml hab hν₁ hν₂
    hmom hne fun f _ hf ↦ hord f hf

/-- **Incomparability of distinct finite Borel measures sharing moments up to degree `n + 1`:** if
`a < b`, `ν₁ ≠ ν₂` are finite Borel measures supported on `Set.Icc a b`, and
`∫ u, u ^ (n + 1) ∂ν₁ = ∫ u, u ^ (n + 1) ∂ν₂`, then `ν₁` cannot be dominated by `ν₂` over the cone
of `n`-convex functions on `Set.Icc a b`. -/
theorem not_forall_isConvexOfOrderOn_integral_le_of_ne_of_eq_moments {n : ℕ} {a b : ℝ}
    (hab : a < b) {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ (Set.Icc a b)ᶜ = 0) (hν₂ : ν₂ (Set.Icc a b)ᶜ = 0) (hne : ν₁ ≠ ν₂)
    (heq_succ : ∫ u, u ^ (n + 1) ∂ν₁ = ∫ u, u ^ (n + 1) ∂ν₂) :
    ¬∀ f : ℝ → ℝ, IsConvexOfOrderOn n (Set.Icc a b) f → ∫ u, f u ∂ν₁ ≤ ∫ u, f u ∂ν₂ :=
  fun hord ↦ (integral_pow_succ_lt_of_forall_isConvexOfOrderOn_integral_le hab hν₁ hν₂ hne hord).ne
    heq_succ

end MomentMatchingRigidity

end PaperLib.Convex
