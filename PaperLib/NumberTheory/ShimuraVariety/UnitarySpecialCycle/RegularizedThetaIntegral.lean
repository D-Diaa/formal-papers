/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.DivisorCycleModularity
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsSingularLift
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaPair
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialDivisorGreen

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borcherds–Harvey–Moore Regularized Theta Integrals, Boundary Cancellation, and Modularity

This module develops the Borcherds–Harvey–Moore regularized theta integral on truncated fundamental
domains of `SL(2, ℤ) \ ℍ`, proves equivalence and cutoff independence between Harvey–Moore
`s`-Mellin regularization and height-`T` fundamental-domain truncation, formalizes cusp-boundary
cancellation and constant-term extraction, and establishes automorphic invariance and modularity
transfer for regularized theta lifts, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Truncated fundamental-domain strips and Harvey–Moore `s`-regularized theta integrals
   (`fdStrip`, `harveyMooreWeight`, `harveyMooreTruncPair`, `harveyMooreRegTotal`)**:
   Decomposes `truncatedFd T₂ = truncatedFd T₁ ∪ fdStrip T₁ T₂` (`T₁ ≤ T₂`), proves the uniform
   fundamental-domain lower bound `1 / 2 ≤ τ.im` on `ModularGroup.fd`, deduces Lebesgue dominated
   convergence `harveyMooreTruncPair k T s f g → truncatedPeterssonPair k T f g` as `s → 0⁺` for
   every `truncatedFd T`-integrable pair, and proves exact equivalence and cutoff-`T₀` independence
   between the Harvey–Moore `s = 0` constant term and Borcherds height-`T` truncation
   `regPeterssonPair`.
2. **Cusp-boundary cancellation and Stokes constant-term extraction**:
   Proves invariance of `HasRegPeterssonPair` and `regPeterssonPair` under asymptotically
   equivalent boundary counterterms, exact cancellation of divergent cusp boundary terms against
   counterterms for polar-holomorphic pairings `principalPartPoly S cPlus * holFourierPoly M b`,
   and exact height-independent cancellation of zero-pairing differences.
3. **Automorphic invariance and modularity of regularized theta lifts (`regThetaLift`)**:
   Establishes linearity, `U(d, 1)`-invariance, and projective `ℂ×`-invariance of the regularized
   theta lift `regThetaLift`, proves exact `q`-expansion matching when pairing a regularized theta
   functional against a modular special-cycle generating series (`IsModularCycleGeneratingSeries`),
   and proves Borcherds' dual obstruction criterion in an arbitrary `ℂ`-vector space `CH`.

## Main definitions

* `fdStrip`: cusp strip `{τ ∈ ModularGroup.fd | T₁ < τ.im ∧ τ.im ≤ T₂}` between heights `T₁, T₂`.
* `harveyMooreWeight`: Harvey–Moore regularization weight `(Im τ)^{-s}` on `ℍ`.
* `harveyMooreTruncPair`: `s`-weighted Petersson pairing over `truncatedFd T`.
* `harveyMooreRegTotal`: full Harvey–Moore `s`-regularized theta integral combining compact core,
  constant-mode Mellin tail `borcherdsMellinConst`, and decaying cusp remainder.
* `regThetaLift`: regularized Borcherds–Harvey–Moore theta lift
  `z ↦ regPeterssonPair k (theta z) f (ct z)`.

## Main results

* `half_le_im_of_mem_fd`, `truncatedPeterssonPair_add_fdStrip`,
  `tendsto_harveyMooreTruncPair_nhdsGT_zero`, `tendsto_harveyMooreRegTotal_sub_pole`,
  `harveyMoore_eq_truncatedFd_reg`.
* `hasRegPeterssonPair_congr_counterterm`, `regularizedTheta_boundary_cancellation`,
  `horizontalFourierCoeff_principalPart_cancellation`.
* `regThetaLift_unitary_invariant`, `regThetaLift_smul_invariant`,
  `qExpansion_coeff_regThetaLift_cycleSeries`, `borcherds_dual_regularized_obstruction`.

## References

* R. E. Borcherds, *Automorphic forms with singularities on Grassmannians*, Invent. Math. **132**
  (1998), no. 3, 491–562.
* J. A. Harvey and G. Moore, *Algebras, BPS states, and strings*, Nucl. Phys. B **463** (1996),
  no. 2–3, 315–368.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), Chapter 2.
* J. H. Bruinier and J. Funke, *On two geometric theta lifts*, Duke Math. J. **125** (2004),
  no. 1, 45–90.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.

## Tags

regularized theta integral, Harvey-Moore regularization, Borcherds lift, truncated fundamental
domain, boundary cancellation, constant term, modular generating series, unitary Shimura variety
-/

public noncomputable section

open Complex Filter Finset Matrix Matrix.SpecialLinearGroup MeasureTheory ModularForm
  ModularGroup Set Topology UpperHalfPlane
open PaperLib.BorcherdsSingularLift
open PaperLib.SpecialDivisorGreen
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaPair
open scoped BigOperators ComplexConjugate MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaIntegral

private lemma petersson_apply (k : ℤ) (f g : ℍ → ℂ) (τ : ℍ) :
    UpperHalfPlane.petersson k f g τ = conj (f τ) * g τ * (τ.im : ℂ) ^ k :=
  rfl

private lemma truncatedPeterssonPair_eq (k : ℤ) (T : ℝ) (f g : ℍ → ℂ) :
    truncatedPeterssonPair k T f g = UpperHalfPlane.peterssonInner k (truncatedFd T) f g :=
  rfl

private lemma regPeterssonTrunc_eq (k : ℤ) (f g : ℍ → ℂ) (counterterm : ℝ → ℂ) (T : ℝ) :
    regPeterssonTrunc k f g counterterm T = truncatedPeterssonPair k T f g - counterterm T :=
  rfl

private lemma mem_truncatedFd_iff (T : ℝ) (τ : ℍ) :
    τ ∈ truncatedFd T ↔ τ ∈ ModularGroup.fd ∧ τ.im ≤ T :=
  Iff.rfl

/-! ### 1. Fundamental-Domain Strips and Harvey–Moore `s`-Regularized Theta Integrals -/

section HarveyMooreRegularization

/-- Uniform vertical lower bound `1 / 2 ≤ τ.im` for every point `τ` in the standard `SL(2, ℤ)`
fundamental domain `ModularGroup.fd`. -/
theorem half_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : (1 / 2 : ℝ) ≤ τ.im := by
  have hnorm : 1 ≤ Complex.normSq (τ : ℂ) := hτ.1
  have hre : |τ.re| ≤ 1 / 2 := hτ.2
  have hre_sq : τ.re ^ 2 ≤ 1 / 4 := by
    have habs := abs_le.mp hre
    nlinarith [habs.1, habs.2]
  have hnsq : Complex.normSq (τ : ℂ) = τ.re ^ 2 + τ.im ^ 2 := by
    rw [Complex.normSq_apply]; simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have him_pos : 0 < τ.im := τ.im_pos
  nlinarith

/-- Cusp strip `{τ ∈ ModularGroup.fd | T₁ < τ.im ∧ τ.im ≤ T₂}` between truncation heights
`T₁` and `T₂`. -/
@[expose]
def fdStrip (T₁ T₂ : ℝ) : Set ℍ :=
  {τ : ℍ | τ ∈ ModularGroup.fd ∧ T₁ < τ.im ∧ τ.im ≤ T₂}

/-- Defining membership characterization of `fdStrip`. -/
theorem mem_fdStrip_iff (T₁ T₂ : ℝ) (τ : ℍ) :
    τ ∈ fdStrip T₁ T₂ ↔ τ ∈ ModularGroup.fd ∧ T₁ < τ.im ∧ τ.im ≤ T₂ :=
  Iff.rfl

/-- Empty strip when upper and lower heights coincide. -/
@[simp]
theorem fdStrip_self (T : ℝ) : fdStrip T T = ∅ := by
  ext τ
  simp only [fdStrip, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hlt hle
  exact not_lt_of_ge hle hlt

/-- Every cusp strip `fdStrip T₁ T₂` lies in `ModularGroup.fd`. -/
theorem fdStrip_subset_fd (T₁ T₂ : ℝ) : fdStrip T₁ T₂ ⊆ ModularGroup.fd :=
  fun _ h ↦ h.1

/-- Every cusp strip `fdStrip T₁ T₂` is contained in `truncatedFd T₂`. -/
theorem fdStrip_subset_truncatedFd (T₁ T₂ : ℝ) : fdStrip T₁ T₂ ⊆ truncatedFd T₂ :=
  fun _ h ↦ ⟨h.1, h.2.2⟩

/-- Measurability of the cusp strip `fdStrip T₁ T₂`. -/
theorem measurableSet_fdStrip (T₁ T₂ : ℝ) : MeasurableSet (fdStrip T₁ T₂) := by
  have him : Measurable (fun τ : ℍ ↦ τ.im) :=
    (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).measurable
  exact ModularGroup.isClosed_fd.measurableSet.inter
    ((measurableSet_lt measurable_const him).inter (measurableSet_le him measurable_const))

/-- Disjointness of `truncatedFd T₁` and `fdStrip T₁ T₂`. -/
theorem disjoint_truncatedFd_fdStrip (T₁ T₂ : ℝ) :
    Disjoint (truncatedFd T₁) (fdStrip T₁ T₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂.2.1

/-- Exact union decomposition `truncatedFd T₁ ∪ fdStrip T₁ T₂ = truncatedFd T₂` for `T₁ ≤ T₂`. -/
theorem truncatedFd_union_fdStrip {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    truncatedFd T₁ ∪ fdStrip T₁ T₂ = truncatedFd T₂ := by
  ext τ
  simp only [Set.mem_union, mem_truncatedFd_iff, mem_fdStrip_iff]
  constructor
  · rintro (⟨hfd, hle⟩ | ⟨hfd, _, hle⟩)
    · exact ⟨hfd, hle.trans h⟩
    · exact ⟨hfd, hle⟩
  · rintro ⟨hfd, hle⟩
    rcases le_or_gt τ.im T₁ with h1 | h1
    · exact Or.inl ⟨hfd, h1⟩
    · exact Or.inr ⟨hfd, h1, hle⟩

/-- **Strip-Splitting Identity for Truncated Petersson Pairings**: for `T₁ ≤ T₂` and any integrand
integrable on `truncatedFd T₂`,
`⟨f, g⟩_{𝒟_{T₂}} = ⟨f, g⟩_{𝒟_{T₁}} + ⟨f, g⟩_{fdStrip T₁ T₂}`. -/
theorem truncatedPeterssonPair_add_fdStrip {k : ℤ} {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) {f g : ℍ → ℂ}
    (hint : IntegrableOn (UpperHalfPlane.petersson k f g) (truncatedFd T₂) (volume : Measure ℍ)) :
    truncatedPeterssonPair k T₂ f g =
      truncatedPeterssonPair k T₁ f g + UpperHalfPlane.peterssonInner k (fdStrip T₁ T₂) f g := by
  have h1 := hint.mono_set (truncatedFd_mono h)
  have h2 := hint.mono_set (fdStrip_subset_truncatedFd T₁ T₂)
  rw [truncatedPeterssonPair_eq, truncatedPeterssonPair_eq, UpperHalfPlane.peterssonInner_def,
    UpperHalfPlane.peterssonInner_def, UpperHalfPlane.peterssonInner_def,
    ← truncatedFd_union_fdStrip h,
    setIntegral_union (disjoint_truncatedFd_fdStrip T₁ T₂) (measurableSet_fdStrip T₁ T₂) h1 h2]

/-- Harvey–Moore regularization weight `(Im τ)^{-s}` viewed in `ℂ`. -/
@[expose]
def harveyMooreWeight (s : ℝ) (τ : ℍ) : ℂ :=
  ((τ.im ^ (-s) : ℝ) : ℂ)

/-- Defining formula for `harveyMooreWeight`. -/
theorem harveyMooreWeight_def (s : ℝ) (τ : ℍ) :
    harveyMooreWeight s τ = ((τ.im ^ (-s) : ℝ) : ℂ) :=
  rfl

/-- Evaluation at `s = 0`: `harveyMooreWeight 0 τ = 1`. -/
@[simp]
theorem harveyMooreWeight_zero (τ : ℍ) : harveyMooreWeight 0 τ = 1 := by
  simp [harveyMooreWeight]

/-- Multiplicativity of `harveyMooreWeight` in the regularization parameter `s`. -/
theorem harveyMooreWeight_add (s₁ s₂ : ℝ) (τ : ℍ) :
    harveyMooreWeight (s₁ + s₂) τ = harveyMooreWeight s₁ τ * harveyMooreWeight s₂ τ := by
  rw [harveyMooreWeight_def, harveyMooreWeight_def, harveyMooreWeight_def, ← Complex.ofReal_mul,
    neg_add, Real.rpow_add τ.im_pos]

/-- Exact norm of `harveyMooreWeight s τ`. -/
theorem norm_harveyMooreWeight (s : ℝ) (τ : ℍ) : ‖harveyMooreWeight s τ‖ = τ.im ^ (-s) := by
  rw [harveyMooreWeight_def, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg τ.im_pos.le _)]

/-- Uniform bound `‖harveyMooreWeight s τ‖ ≤ 2` on `ModularGroup.fd` for all `s ∈ [0, 1]`. -/
theorem norm_harveyMooreWeight_le_two_of_mem_fd {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    ‖harveyMooreWeight s τ‖ ≤ 2 := by
  rw [norm_harveyMooreWeight, Real.rpow_neg τ.im_pos.le]
  have hhalf : (1 / 2 : ℝ) ≤ τ.im := half_le_im_of_mem_fd hτ
  rcases le_or_gt 1 τ.im with hge1 | hlt1
  · have h1 : (1 : ℝ) ≤ τ.im ^ s := Real.one_le_rpow hge1 hs0
    have hinv : (τ.im ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  · have hpow : τ.im ^ (1 : ℝ) ≤ τ.im ^ s :=
      Real.rpow_le_rpow_of_exponent_ge τ.im_pos hlt1.le hs1
    rw [Real.rpow_one] at hpow
    have hinv : (τ.im ^ s)⁻¹ ≤ τ.im⁻¹ := inv_anti₀ τ.im_pos hpow
    have h2 : τ.im⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
      simpa using this
    exact hinv.trans h2

/-- Pointwise continuity limit `harveyMooreWeight s τ → 1` as `s → 0`. -/
theorem tendsto_harveyMooreWeight_zero (τ : ℍ) :
    Tendsto (fun s : ℝ ↦ harveyMooreWeight s τ) (𝓝 (0 : ℝ)) (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ ↦ τ.im ^ (-s)) (𝓝 (0 : ℝ)) (𝓝 (τ.im ^ (-(0 : ℝ)))) :=
    (Continuous.continuousAt
      ((Real.continuous_const_rpow τ.im_pos.ne').comp continuous_neg)).tendsto
  have h2 : Tendsto (fun s : ℝ ↦ ((τ.im ^ (-s) : ℝ) : ℂ)) (𝓝 (0 : ℝ))
      (𝓝 (((τ.im ^ (-(0 : ℝ)) : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  simpa [harveyMooreWeight_def, Real.rpow_zero] using h2

/-- Compact-core Harvey–Moore `s`-weighted Petersson pairing over `truncatedFd T`:
`∫_{τ ∈ 𝒟_T} conj(f τ) · g τ · (Im τ)^{k - s} dμ(τ)`. -/
@[expose]
def harveyMooreTruncPair (k : ℤ) (T s : ℝ) (f g : ℍ → ℂ) : ℂ :=
  truncatedPeterssonPair k T f (fun τ ↦ harveyMooreWeight s τ * g τ)

/-- Defining formula for `harveyMooreTruncPair`. -/
theorem harveyMooreTruncPair_def (k : ℤ) (T s : ℝ) (f g : ℍ → ℂ) :
    harveyMooreTruncPair k T s f g =
      truncatedPeterssonPair k T f (fun τ ↦ harveyMooreWeight s τ * g τ) :=
  rfl

/-- Evaluation at `s = 0` recovers `truncatedPeterssonPair k T f g`. -/
@[simp]
theorem harveyMooreTruncPair_zero (k : ℤ) (T : ℝ) (f g : ℍ → ℂ) :
    harveyMooreTruncPair k T 0 f g = truncatedPeterssonPair k T f g := by
  simp [harveyMooreTruncPair]

/-- Vanishing of `harveyMooreTruncPair` when the right argument is `0`. -/
@[simp]
theorem harveyMooreTruncPair_zero_right (k : ℤ) (T s : ℝ) (f : ℍ → ℂ) :
    harveyMooreTruncPair k T s f 0 = 0 := by
  have hfn : (fun τ : ℍ ↦ harveyMooreWeight s τ * (0 : ℍ → ℂ) τ) = 0 := by
    ext τ; simp
  rw [harveyMooreTruncPair_def, hfn, truncatedPeterssonPair_zero_right]

/-- **Dominated Convergence of the Compact-Core Harvey–Moore Integral as `s → 0⁺`**:
for any functions `f, g : ℍ → ℂ` whose Petersson integrand is integrable on `truncatedFd T`,
`harveyMooreTruncPair k T s f g → truncatedPeterssonPair k T f g` as `s → 0⁺`. -/
theorem tendsto_harveyMooreTruncPair_nhdsGT_zero {k : ℤ} {T : ℝ} {f g : ℍ → ℂ}
    (hint : IntegrableOn (UpperHalfPlane.petersson k f g) (truncatedFd T) (volume : Measure ℍ)) :
    Tendsto (fun s : ℝ ↦ harveyMooreTruncPair k T s f g) (𝓝[>] (0 : ℝ))
      (𝓝 (truncatedPeterssonPair k T f g)) := by
  have hrew : ∀ s : ℝ, harveyMooreTruncPair k T s f g =
      ∫ τ in truncatedFd T, harveyMooreWeight s τ * UpperHalfPlane.petersson k f g τ := by
    intro s
    rw [harveyMooreTruncPair_def, truncatedPeterssonPair_eq, UpperHalfPlane.peterssonInner_def]
    refine setIntegral_congr_fun (measurableSet_truncatedFd T) fun τ _ ↦ ?_
    rw [petersson_apply, petersson_apply]
    ring
  simp_rw [hrew]
  rw [truncatedPeterssonPair_eq, UpperHalfPlane.peterssonInner_def]
  have hmeas_w : ∀ s : ℝ, Measurable (harveyMooreWeight s) := fun s ↦ by
    have him : Measurable (fun τ : ℍ ↦ τ.im) :=
      (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).measurable
    exact Complex.continuous_ofReal.measurable.comp (him.pow_const (-s))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun τ : ℍ ↦ 2 * ‖UpperHalfPlane.petersson k f g τ‖) ?_ ?_ (hint.norm.const_mul 2) ?_
  · exact Eventually.of_forall fun s ↦
      (hmeas_w s).aestronglyMeasurable.mul hint.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    filter_upwards [ae_restrict_mem (measurableSet_truncatedFd T)] with τ hτ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_harveyMooreWeight_le_two_of_mem_fd hs.1.le hs.2.le (truncatedFd_subset_fd T hτ))
      (norm_nonneg _)
  · refine ae_of_all _ fun τ ↦ ?_
    have hpt := (tendsto_harveyMooreWeight_zero τ).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [one_mul] using hpt.mul_const (UpperHalfPlane.petersson k f g τ)

/-- Full Harvey–Moore `s`-regularized theta integral splitting `ModularGroup.fd` at cutoff height
`T₀`: compact core `harveyMooreTruncPair k T₀ s f g`, analytic continuation of the constant cusp
mode `borcherdsMellinConst c₀ T₀ s`, and decaying cusp-tail contribution `cuspTail s`. -/
@[expose]
def harveyMooreRegTotal (k : ℤ) (T₀ : ℝ) (f g : ℍ → ℂ) (c₀ : ℝ) (cuspTail : ℝ → ℂ)
    (s : ℝ) : ℂ :=
  harveyMooreTruncPair k T₀ s f g + (borcherdsMellinConst c₀ T₀ s : ℂ) + cuspTail s

/-- Defining formula for `harveyMooreRegTotal`. -/
theorem harveyMooreRegTotal_def (k : ℤ) (T₀ : ℝ) (f g : ℍ → ℂ) (c₀ : ℝ) (cuspTail : ℝ → ℂ)
    (s : ℝ) :
    harveyMooreRegTotal k T₀ f g c₀ cuspTail s =
      harveyMooreTruncPair k T₀ s f g + (borcherdsMellinConst c₀ T₀ s : ℂ) + cuspTail s :=
  rfl

/-- **Harvey–Moore `s = 0` Constant-Term Extraction**:
for `T₀ > 0`, `truncatedFd T₀`-integrable Petersson integrand, and decaying cusp remainder
`cuspTail s → L_tail` as `s → 0⁺`, subtracting the simple pole `c₀ / s` converges to
`truncatedPeterssonPair k T₀ f g - c₀ log T₀ + L_tail`. -/
theorem tendsto_harveyMooreRegTotal_sub_pole {k : ℤ} {T₀ c₀ : ℝ} (hT₀ : 0 < T₀)
    {f g : ℍ → ℂ} {cuspTail : ℝ → ℂ} {L_tail : ℂ}
    (hint : IntegrableOn (UpperHalfPlane.petersson k f g) (truncatedFd T₀) (volume : Measure ℍ))
    (htail : Tendsto cuspTail (𝓝[>] (0 : ℝ)) (𝓝 L_tail)) :
    Tendsto (fun s : ℝ ↦ harveyMooreRegTotal k T₀ f g c₀ cuspTail s - (c₀ : ℂ) / (s : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (truncatedPeterssonPair k T₀ f g - ((c₀ * Real.log T₀ : ℝ) : ℂ) + L_tail)) := by
  have h1 := tendsto_harveyMooreTruncPair_nhdsGT_zero hint
  have h2_real := tendsto_borcherdsMellinConst_sub_pole c₀ hT₀
  have h2 : Tendsto (fun s : ℝ ↦ (borcherdsMellinConst c₀ T₀ s : ℂ) - (c₀ : ℂ) / (s : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-((c₀ * Real.log T₀ : ℝ) : ℂ))) := by
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp h2_real
    have hlim2 : ((-c₀ * Real.log T₀ : ℝ) : ℂ) = -((c₀ * Real.log T₀ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hlim2] at hcomp
    refine hcomp.congr fun s ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_sub, Complex.ofReal_div]
  have hsum := (h1.add h2).add htail
  have hlim : truncatedPeterssonPair k T₀ f g + -((c₀ * Real.log T₀ : ℝ) : ℂ) + L_tail =
      truncatedPeterssonPair k T₀ f g - ((c₀ * Real.log T₀ : ℝ) : ℂ) + L_tail := by ring
  rw [hlim] at hsum
  refine hsum.congr fun s ↦ ?_
  rw [harveyMooreRegTotal_def]
  ring

/-- **Equivalence of Harvey–Moore `s`-Regularization and Borcherds Height-`T` Truncated
Fundamental-Domain Regularization (Cutoff Independence)**:
if `petersson k f g` is integrable on `truncatedFd T` for all `T ≥ T₀ > 0`, the cusp strip splits
as `⟨f, g⟩_{fdStrip T₀ T} = borcherdsTruncConst c₀ T₀ T + tailStrip T` with `tailStrip T → L_tail`
as `T → ∞`, and `cuspTail s → L_tail` as `s → 0⁺`, then:
1. `HasRegPeterssonPair k f g (fun T ↦ (c₀ * Real.log T : ℂ)) val` holds with
   `val = truncatedPeterssonPair k T₀ f g - c₀ log T₀ + L_tail`;
2. The Harvey–Moore constant term at `s = 0` equals the Borcherds height-`T` regularized pairing
   `regPeterssonPair k f g (fun T ↦ (c₀ * Real.log T : ℂ))`, independent of `T₀`. -/
theorem harveyMoore_eq_truncatedFd_reg {k : ℤ} {T₀ c₀ : ℝ} (hT₀ : 0 < T₀)
    {f g : ℍ → ℂ} {cuspTail tailStrip : ℝ → ℂ} {L_tail : ℂ}
    (hint : ∀ T : ℝ, T₀ ≤ T →
      IntegrableOn (UpperHalfPlane.petersson k f g) (truncatedFd T) (volume : Measure ℍ))
    (hstrip : ∀ᶠ T : ℝ in atTop,
      UpperHalfPlane.peterssonInner k (fdStrip T₀ T) f g =
        (borcherdsTruncConst c₀ T₀ T : ℂ) + tailStrip T)
    (htail_T : Tendsto tailStrip atTop (𝓝 L_tail))
    (htail_s : Tendsto cuspTail (𝓝[>] (0 : ℝ)) (𝓝 L_tail)) :
    HasRegPeterssonPair k f g (fun T : ℝ ↦ ((c₀ * Real.log T : ℝ) : ℂ))
        (truncatedPeterssonPair k T₀ f g - ((c₀ * Real.log T₀ : ℝ) : ℂ) + L_tail) ∧
      Tendsto (fun s : ℝ ↦ harveyMooreRegTotal k T₀ f g c₀ cuspTail s - (c₀ : ℂ) / (s : ℂ))
        (𝓝[>] (0 : ℝ))
        (𝓝 (regPeterssonPair k f g (fun T : ℝ ↦ ((c₀ * Real.log T : ℝ) : ℂ)))) := by
  have hreg : HasRegPeterssonPair k f g (fun T : ℝ ↦ ((c₀ * Real.log T : ℝ) : ℂ))
      (truncatedPeterssonPair k T₀ f g - ((c₀ * Real.log T₀ : ℝ) : ℂ) + L_tail) := by
    rw [hasRegPeterssonPair_iff]
    have hconst : Tendsto (fun T : ℝ ↦
        truncatedPeterssonPair k T₀ f g - ((c₀ * Real.log T₀ : ℝ) : ℂ) + tailStrip T)
        atTop (𝓝 (truncatedPeterssonPair k T₀ f g - ((c₀ * Real.log T₀ : ℝ) : ℂ) + L_tail)) :=
      tendsto_const_nhds.add htail_T
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop T₀, hstrip] with T hT hst
    have hT_pos : 0 < T := lt_of_lt_of_le hT₀ hT
    rw [regPeterssonTrunc_eq, truncatedPeterssonPair_add_fdStrip hT (hint T hT), hst]
    have hsub := borcherdsTruncConst_sub_log c₀ hT₀ hT_pos
    have hsubC : (borcherdsTruncConst c₀ T₀ T : ℂ) - ((c₀ * Real.log T : ℝ) : ℂ) =
        -((c₀ * Real.log T₀ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, hsub]
      push_cast
      ring
    linear_combination -hsubC
  refine ⟨hreg, ?_⟩
  rw [regPeterssonPair_eq_of_hasRegPeterssonPair hreg]
  exact tendsto_harveyMooreRegTotal_sub_pole hT₀ (hint T₀ le_rfl) htail_s

end HarveyMooreRegularization

/-! ### 2. Cusp-Boundary Cancellation and Constant-Term Extraction -/

section BoundaryCancellation

/-- **Boundary Counterterm Shift & Cancellation**: if two cusp counterterms differ by a limit `δ`
as `T → ∞`, then `HasRegPeterssonPair` transfers with exact shift `val + δ` (and is invariant
when `δ = 0`). -/
theorem hasRegPeterssonPair_congr_counterterm {k : ℤ} {f g : ℍ → ℂ} {ct₁ ct₂ : ℝ → ℂ}
    {val δ : ℂ} (h : HasRegPeterssonPair k f g ct₁ val)
    (hdiff : Tendsto (fun T : ℝ ↦ ct₁ T - ct₂ T) atTop (𝓝 δ)) :
    HasRegPeterssonPair k f g ct₂ (val + δ) := by
  rw [hasRegPeterssonPair_iff] at h ⊢
  refine (h.add hdiff).congr fun T ↦ ?_
  rw [regPeterssonTrunc_eq, regPeterssonTrunc_eq]
  ring

/-- Exact invariance of `regPeterssonPair` under asymptotically equivalent boundary counterterms. -/
theorem regPeterssonPair_congr_counterterm {k : ℤ} {f g : ℍ → ℂ} {ct₁ ct₂ : ℝ → ℂ} {val : ℂ}
    (h : HasRegPeterssonPair k f g ct₁ val)
    (hdiff : Tendsto (fun T : ℝ ↦ ct₁ T - ct₂ T) atTop (𝓝 0)) :
    regPeterssonPair k f g ct₂ = regPeterssonPair k f g ct₁ := by
  have h2 := hasRegPeterssonPair_congr_counterterm h hdiff
  rw [add_zero] at h2
  rw [regPeterssonPair_eq_of_hasRegPeterssonPair h2, regPeterssonPair_eq_of_hasRegPeterssonPair h]

/-- **Cusp-Boundary Cancellation for Polar-Holomorphic Theta Pairings**:
when the height-`T` truncated theta pairing decomposes into a horizontal polar-holomorphic Fourier
constant term `c_bdry * horizontalFourierCoeff (principalPartPoly S cPlus * holFourierPoly M b) 0 T`
at height `T`, a divergent cusp boundary term `boundaryDiv T` asymptotically matched by
`counterterm T` (`boundaryDiv T - counterterm T → 0`), and a convergent interior remainder
`rem T → R_lim`, the divergent boundary terms cancel identically and `regPeterssonPair` equals
`c_bdry * principalPartPairing S cPlus b + R_lim`. -/
theorem regularizedTheta_boundary_cancellation {k : ℤ} {theta f : ℍ → ℂ}
    {counterterm boundaryDiv rem : ℝ → ℂ} {S M : Finset ℕ} (hSM : S ⊆ M) (cPlus b : ℕ → ℂ)
    (c_bdry R_lim : ℂ)
    (hdecomp : ∀ᶠ T : ℝ in atTop,
      truncatedPeterssonPair k T theta f =
        c_bdry * horizontalFourierCoeff
            (fun z : ℂ ↦ principalPartPoly S cPlus z * holFourierPoly M b z) 0 T +
          boundaryDiv T + rem T)
    (hcancel : Tendsto (fun T : ℝ ↦ boundaryDiv T - counterterm T) atTop (𝓝 0))
    (hrem : Tendsto rem atTop (𝓝 R_lim)) :
    HasRegPeterssonPair k theta f counterterm (c_bdry * principalPartPairing S cPlus b + R_lim) ∧
      regPeterssonPair k theta f counterterm = c_bdry * principalPartPairing S cPlus b + R_lim := by
  have hreg : HasRegPeterssonPair k theta f counterterm
      (c_bdry * principalPartPairing S cPlus b + R_lim) := by
    rw [hasRegPeterssonPair_iff]
    have ht : Tendsto (fun T : ℝ ↦
        c_bdry * principalPartPairing S cPlus b + (boundaryDiv T - counterterm T) + rem T)
        atTop (𝓝 (c_bdry * principalPartPairing S cPlus b + R_lim)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hcancel).add hrem
    refine ht.congr' ?_
    filter_upwards [hdecomp] with T hT
    rw [regPeterssonTrunc_eq, hT,
      horizontalFourierCoeff_principalPartPoly_mul_holFourierPoly hSM cPlus b T]
    ring
  exact ⟨hreg, regPeterssonPair_eq_of_hasRegPeterssonPair hreg⟩

/-- **Exact Height-Independent Cancellation of Zero-Pairing Horizontal Differences**:
if `principalPartPairing S cPlus b₁ = principalPartPairing S cPlus b₂` with `S ⊆ M`, then the
difference of the corresponding polar-holomorphic products has identically zero `0`-th horizontal
Fourier mode at every height `y : ℝ`. -/
theorem horizontalFourierCoeff_principalPart_cancellation {S M : Finset ℕ} (hSM : S ⊆ M)
    (cPlus b₁ b₂ : ℕ → ℂ)
    (heq : principalPartPairing S cPlus b₁ = principalPartPairing S cPlus b₂) (y : ℝ) :
    horizontalFourierCoeff (fun z : ℂ ↦ principalPartPoly S cPlus z * holFourierPoly M b₁ z) 0 y -
      horizontalFourierCoeff (fun z : ℂ ↦ principalPartPoly S cPlus z * holFourierPoly M b₂ z) 0 y =
      0 := by
  rw [horizontalFourierCoeff_principalPartPoly_mul_holFourierPoly hSM cPlus b₁ y,
    horizontalFourierCoeff_principalPartPoly_mul_holFourierPoly hSM cPlus b₂ y, heq, sub_self]

end BoundaryCancellation

/-! ### 3. Automorphic Invariance and Modularity of Regularized Theta Lifts -/

section AutomorphicInvarianceAndModularity

/-- Pointwise Borcherds–Harvey–Moore regularized theta lift `Φ(z, f) = ⟨Θ(·, z), f⟩^{reg}`
associated to a theta kernel family `theta : α → ℍ → ℂ`, test form `f : ℍ → ℂ`, and
point-dependent cusp counterterm `counterterm : α → ℝ → ℂ`. -/
@[expose]
def regThetaLift {α : Type*} (k : ℤ) (theta : α → ℍ → ℂ) (f : ℍ → ℂ)
    (counterterm : α → ℝ → ℂ) (z : α) : ℂ :=
  regPeterssonPair k (theta z) f (counterterm z)

/-- Defining formula for `regThetaLift`. -/
theorem regThetaLift_def {α : Type*} (k : ℤ) (theta : α → ℍ → ℂ) (f : ℍ → ℂ)
    (counterterm : α → ℝ → ℂ) (z : α) :
    regThetaLift k theta f counterterm z = regPeterssonPair k (theta z) f (counterterm z) :=
  rfl

/-- Evaluation of `regThetaLift` from a pointwise `HasRegPeterssonPair` witness. -/
theorem regThetaLift_eq_of_hasRegPeterssonPair {α : Type*} {k : ℤ} {theta : α → ℍ → ℂ}
    {f : ℍ → ℂ} {counterterm : α → ℝ → ℂ} {z : α} {val : ℂ}
    (h : HasRegPeterssonPair k (theta z) f (counterterm z) val) :
    regThetaLift k theta f counterterm z = val :=
  regPeterssonPair_eq_of_hasRegPeterssonPair h

/-- Vanishing of `regThetaLift` for the zero test function and zero counterterm. -/
@[simp]
theorem regThetaLift_zero_right {α : Type*} (k : ℤ) (theta : α → ℍ → ℂ) (z : α) :
    regThetaLift k theta 0 (fun _ ↦ 0) z = 0 := by
  refine regThetaLift_eq_of_hasRegPeterssonPair ?_
  rw [hasRegPeterssonPair_zero_iff]
  simp

/-- Right additivity of `regThetaLift` on convergent pairs. -/
theorem regThetaLift_add_right {α : Type*} {k : ℤ} {theta : α → ℍ → ℂ} {f₁ f₂ : ℍ → ℂ}
    {ct₁ ct₂ : α → ℝ → ℂ} {z : α} {v₁ v₂ : ℂ}
    (hint₁ : ∀ T : ℝ,
      IntegrableOn (UpperHalfPlane.petersson k (theta z) f₁) (truncatedFd T) (volume : Measure ℍ))
    (hint₂ : ∀ T : ℝ,
      IntegrableOn (UpperHalfPlane.petersson k (theta z) f₂) (truncatedFd T) (volume : Measure ℍ))
    (h₁ : HasRegPeterssonPair k (theta z) f₁ (ct₁ z) v₁)
    (h₂ : HasRegPeterssonPair k (theta z) f₂ (ct₂ z) v₂) :
    regThetaLift k theta (f₁ + f₂) (fun w ↦ ct₁ w + ct₂ w) z =
      regThetaLift k theta f₁ ct₁ z + regThetaLift k theta f₂ ct₂ z := by
  have hadd := hasRegPeterssonPair_add_right hint₁ hint₂ h₁ h₂
  rw [regThetaLift_eq_of_hasRegPeterssonPair hadd,
    regThetaLift_eq_of_hasRegPeterssonPair h₁, regThetaLift_eq_of_hasRegPeterssonPair h₂]

/-- Right `ℂ`-scalar linearity of `regThetaLift`. -/
theorem regThetaLift_smul_right {α : Type*} {k : ℤ} (a : ℂ) {theta : α → ℍ → ℂ} {f : ℍ → ℂ}
    {ct : α → ℝ → ℂ} {z : α} {v : ℂ} (h : HasRegPeterssonPair k (theta z) f (ct z) v) :
    regThetaLift k theta (a • f) (fun w ↦ a • ct w) z = a * regThetaLift k theta f ct z := by
  have hsm := hasRegPeterssonPair_smul_right a h
  rw [regThetaLift_eq_of_hasRegPeterssonPair hsm, regThetaLift_eq_of_hasRegPeterssonPair h]

/-- Pointwise congruence for `regThetaLift` when two points share the same theta kernel and
asymptotically equivalent cusp counterterms. -/
theorem regThetaLift_congr_point {α : Type*} {k : ℤ} {theta : α → ℍ → ℂ} {f : ℍ → ℂ}
    {ct : α → ℝ → ℂ} {z₁ z₂ : α} {val : ℂ}
    (htheta : theta z₁ = theta z₂)
    (hreg : HasRegPeterssonPair k (theta z₂) f (ct z₂) val)
    (hct : Tendsto (fun T : ℝ ↦ ct z₂ T - ct z₁ T) atTop (𝓝 0)) :
    regThetaLift k theta f ct z₁ = regThetaLift k theta f ct z₂ := by
  rw [regThetaLift_def, regThetaLift_def, htheta]
  exact regPeterssonPair_congr_counterterm hreg hct

/-- **Exact `U(d, 1)`-Automorphic Invariance of Special-Cycle Regularized Theta Lifts**:
for any theta kernel `kernel (specialCycleParam v z)` depending on the signature `(d, 1)`
transverse parameter `R(v, z)` and any `g ∈ U(d, 1)` preserving the cusp counterterm
asymptotically, `regThetaLift` is invariant under `(v, z) ↦ (g *ᵥ v, g *ᵥ z)`. -/
theorem regThetaLift_unitary_invariant {d : ℕ} {k : ℤ} (kernel : ℝ → ℍ → ℂ)
    {f : ℍ → ℂ} {ct : ((Fin (d + 1) → ℂ) × (Fin (d + 1) → ℂ)) → ℝ → ℂ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {v z : Fin (d + 1) → ℂ} {val : ℂ}
    (hreg : HasRegPeterssonPair k (kernel (specialCycleParam v z)) f (ct (v, z)) val)
    (hct : Tendsto (fun T : ℝ ↦ ct (v, z) T - ct (g *ᵥ v, g *ᵥ z) T) atTop (𝓝 0)) :
    regThetaLift k (fun p ↦ kernel (specialCycleParam p.1 p.2)) f ct (g *ᵥ v, g *ᵥ z) =
      regThetaLift k (fun p ↦ kernel (specialCycleParam p.1 p.2)) f ct (v, z) := by
  refine regThetaLift_congr_point ?_ hreg hct
  dsimp only
  rw [specialCycleParam_mulVec_of_isUnitarySig hg]

/-- **Projective `ℂ×`-Invariance of Special-Cycle Regularized Theta Lifts**:
for any `c ≠ 0` and any theta kernel `kernel (specialCycleParam v z)` with asymptotically
`ℂ×`-invariant counterterm, `regThetaLift` descends to the complex unit ball `B_d`. -/
theorem regThetaLift_smul_invariant {d : ℕ} {k : ℤ} (kernel : ℝ → ℍ → ℂ)
    {f : ℍ → ℂ} {ct : (Fin (d + 1) → ℂ) → ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    {v z : Fin (d + 1) → ℂ} {val : ℂ}
    (hreg : HasRegPeterssonPair k (kernel (specialCycleParam v z)) f (ct z) val)
    (hct : Tendsto (fun T : ℝ ↦ ct z T - ct (c • z) T) atTop (𝓝 0)) :
    regThetaLift k (fun w ↦ kernel (specialCycleParam v w)) f ct (c • z) =
      regThetaLift k (fun w ↦ kernel (specialCycleParam v w)) f ct z := by
  refine regThetaLift_congr_point ?_ hreg hct
  rw [specialCycleParam_smul_right hc]

/-- **Modularity of Regularized Theta-Lift Generating Series**:
for a modular special-cycle generating series `Z : ℕ → CH` of weight `k_mod` and period `h` for
`Γ`, whenever a linear functional `ℓ : CH →ₗ[ℂ] ℂ` realizes the regularized theta-lift pairing
`ℓ (Z m) = regThetaLift k theta f ct (idx m)` for all `m`, the sequence of regularized theta lifts
is the exact `q`-expansion of the canonical weight-`k_mod` modular form
`cycleModularFormLinearMap hh hΓ hZ ℓ`. -/
theorem qExpansion_coeff_regThetaLift_cycleSeries
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne] {k_mod : ℤ} {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {CH α : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k_mod h Z) (ℓ : CH →ₗ[ℂ] ℂ)
    {k : ℤ} (theta : α → ℍ → ℂ) (f : ℍ → ℂ) (ct : α → ℝ → ℂ) (idx : ℕ → α)
    (hmatch : ∀ m : ℕ, ℓ (Z m) = regThetaLift k theta f ct (idx m)) (m : ℕ) :
    (UpperHalfPlane.qExpansion h (cycleModularFormLinearMap hh hΓ hZ ℓ)).coeff m =
      regThetaLift k theta f ct (idx m) := by
  rw [qExpansion_coeff_cycleModularFormLinearMap hh hΓ hZ ℓ m, hmatch m]

/-- **Borcherds Dual Regularized Obstruction Criterion in `CH`**:
if `Z : ℕ → CH` is a modular generating series of weight `k_mod` and period `h` for `Γ`, and a
principal-part coefficient family `(S, cPlus)` satisfies the Borcherds obstruction vanishing
`principalPartPairing S cPlus (fun m ↦ (qExpansion h ϕ).coeff m) = 0` against every
`ϕ : ModularForm Γ k_mod`, then the finite cycle relation `∑_{m ∈ S} cPlus m • Z m = 0` holds
identically in `CH`. -/
theorem borcherds_dual_regularized_obstruction
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k_mod : ℤ} {h : ℝ}
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k_mod h Z) (S : Finset ℕ) (cPlus : ℕ → ℂ)
    (hobs : ∀ ϕ : ModularForm Γ k_mod,
      principalPartPairing S cPlus (fun m ↦ (UpperHalfPlane.qExpansion h ϕ).coeff m) = 0) :
    (∑ m ∈ S, cPlus m • Z m) = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ (∑ m ∈ S, cPlus m • Z m)]
  intro ℓ
  obtain ⟨ϕ, hϕ⟩ := hZ ℓ
  rw [map_sum]
  have hrew : (∑ m ∈ S, ℓ (cPlus m • Z m)) =
      principalPartPairing S cPlus (fun m ↦ (UpperHalfPlane.qExpansion h ϕ).coeff m) := by
    rw [principalPartPairing_eq_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul, hϕ m]
  rw [hrew, hobs ϕ]

end AutomorphicInvarianceAndModularity

/-! ### 4. Closed Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness verifying the fundamental-domain height lower bound at `i ∈ 𝒟`, Harvey–Moore
dominated convergence for Ramanujan's weight-`12` cusp form `Δ` on `truncatedFd 2`, exact
equivalence of Harvey–Moore `s`-regularization and Borcherds height-`T` truncation at
`(c₀, T₀) = (2, 2)`, and exact boundary cancellation for polar-holomorphic pairings. -/
private example :
    (1 / 2 : ℝ) ≤ UpperHalfPlane.I.im ∧
    Tendsto (fun s : ℝ ↦
        harveyMooreTruncPair 12 2 s (⇑CuspForm.discriminant) (⇑CuspForm.discriminant))
      (𝓝[>] (0 : ℝ))
      (𝓝 (truncatedPeterssonPair 12 2 (⇑CuspForm.discriminant) (⇑CuspForm.discriminant))) ∧
    Tendsto (fun s : ℝ ↦
        harveyMooreRegTotal 12 2 0 0 2 (fun _ ↦ 0) s - (2 : ℂ) / (s : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-((2 * Real.log 2 : ℝ) : ℂ))) ∧
    horizontalFourierCoeff
        (fun z : ℂ ↦ principalPartPoly ({0, 1} : Finset ℕ) (fun _ ↦ (1 : ℂ)) z *
          holFourierPoly ({0, 1} : Finset ℕ) (fun n ↦ if n = 0 then 3 else 4) z) 0 5 -
      horizontalFourierCoeff
        (fun z : ℂ ↦ principalPartPoly ({0, 1} : Finset ℕ) (fun _ ↦ (1 : ℂ)) z *
          holFourierPoly ({0, 1} : Finset ℕ) (fun n ↦ if n = 0 then 5 else 2) z) 0 5 = 0 := by
  have hI_fd : UpperHalfPlane.I ∈ ModularGroup.fd := by
    refine ⟨?_, ?_⟩
    · simp [Complex.normSq_I]
    · simp
  have h1 : (1 / 2 : ℝ) ≤ UpperHalfPlane.I.im := half_le_im_of_mem_fd hI_fd
  have hΔ_int : IntegrableOn
      (UpperHalfPlane.petersson 12 (⇑CuspForm.discriminant) (⇑CuspForm.discriminant))
      (truncatedFd 2) (volume : Measure ℍ) :=
    (UpperHalfPlane.integrableOn_petersson_fd_left 12 𝒮ℒ
      CuspForm.discriminant CuspForm.discriminant).mono_set (truncatedFd_subset_fd 2)
  have h2 := tendsto_harveyMooreTruncPair_nhdsGT_zero hΔ_int
  have h0_int : IntegrableOn (UpperHalfPlane.petersson 12 (0 : ℍ → ℂ) (0 : ℍ → ℂ))
      (truncatedFd 2) (volume : Measure ℍ) := by
    have hz : UpperHalfPlane.petersson 12 (0 : ℍ → ℂ) (0 : ℍ → ℂ) = 0 := by
      ext τ; simp
    rw [hz]
    exact integrableOn_zero
  have h3_raw := tendsto_harveyMooreRegTotal_sub_pole (c₀ := 2) (by norm_num : (0 : ℝ) < 2)
    h0_int (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) (𝓝[>] 0) (𝓝 0))
  have h3 : Tendsto (fun s : ℝ ↦
      harveyMooreRegTotal 12 2 0 0 2 (fun _ ↦ 0) s - (2 : ℂ) / (s : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-((2 * Real.log 2 : ℝ) : ℂ))) := by
    simpa [truncatedPeterssonPair_zero_left] using h3_raw
  have h4 := horizontalFourierCoeff_principalPart_cancellation (S := ({0, 1} : Finset ℕ))
    Finset.Subset.rfl (fun _ ↦ (1 : ℂ)) (fun n ↦ if n = 0 then 3 else 4)
    (fun n ↦ if n = 0 then 5 else 2) (by
      rw [principalPartPairing_eq_sum, principalPartPairing_eq_sum,
        Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      norm_num) 5
  exact ⟨h1, h2, h3, h4⟩

end ConcreteWitnesses

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.RegularizedThetaIntegral
