module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Combination
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Weighted Multivariate Gaussian Mixtures, Critical Points, and Modes

Smoothness, score and Riesz gradient formulas, cocompact decay, critical-point and mode sets,
elementary finiteness base cases, Carreira-Perpiñán--Williams isotropic convex-hull confinement,
algebraic fiber-merging and positive-support reductions, and hypothesis-sharpness counterexamples
for multivariate Gaussian mixture densities on `EuclideanSpace ℝ ι`, proved under standard Lean
axioms.

## Main definitions

* `PaperLib.Statistics.Multivariate.weightedGaussianMixtureReal`: general real-weighted
  multivariate Gaussian mixture density function.
* `PaperLib.Statistics.Multivariate.gaussianMixtureCriticalSet`,
  `PaperLib.Statistics.Multivariate.gaussianMixtureModeSet`,
  `PaperLib.Statistics.Multivariate.gaussianMixtureGlobalMaxSet`: critical-point, local-mode, and
  global-maximizer sets of a weighted multivariate Gaussian mixture.

## Main results

* `multivariateGaussianMixturePDFReal_eq_weightedGaussianMixtureReal`
  (in `PaperLib.Statistics.Multivariate`),
  `PaperLib.Statistics.Multivariate.exists_injective_weightedGaussianMixtureReal_eq`,
  `PaperLib.Statistics.Multivariate.exists_pos_weights_weightedGaussianMixtureReal_eq`: exact
  bridge to `StdSimplex` mixture densities, quotient merging of duplicate component parameters, and
  restriction to strictly positive weights.
* `PaperLib.Statistics.Multivariate.multivariateGaussianPDFReal_comm`,
  `PaperLib.Statistics.Multivariate.multivariateGaussianPDFReal_le`,
  `PaperLib.Statistics.Multivariate.multivariateGaussianPDFReal_eq_max_iff`,
  `PaperLib.Statistics.Multivariate.tendsto_multivariateGaussianPDFReal_cocompact`,
  `PaperLib.Statistics.Multivariate.contDiff_multivariateGaussianPDFReal`,
  `PaperLib.Statistics.Multivariate.hasGradientAt_multivariateGaussianPDFReal`,
  `PaperLib.Statistics.Multivariate.gradient_multivariateGaussianPDFReal`,
  `PaperLib.Statistics.Multivariate.toEuclideanLin_gradient_multivariateGaussianPDFReal`,
  `PaperLib.Statistics.Multivariate.fderiv_multivariateGaussianPDFReal_eq_zero_iff`,
  `PaperLib.Statistics.Multivariate.gradient_weightedGaussianMixtureReal`: unconditional
  location-argument symmetry and smoothness, sharp peak bound, cocompact vanishing, exact Riesz
  gradient, covariance score identity, and unique single-Gaussian stationary point.
* `PaperLib.Statistics.Multivariate.gaussianMixtureGlobalMaxSet_subset_modeSet`,
  `PaperLib.Statistics.Multivariate.gaussianMixtureModeSet_subset_criticalSet`,
  `PaperLib.Statistics.Multivariate.gaussianMixtureGlobalMaxSet_nonempty`: critical-set,
  local-mode, and global-maximizer inclusions and Weierstrass nonemptiness.
* `PaperLib.Statistics.Multivariate.finite_gaussianMixtureCriticalSet_of_isEmpty`,
  `PaperLib.Statistics.Multivariate.gaussianMixtureCriticalSet_unique`,
  `PaperLib.Statistics.Multivariate.finite_gaussianMixtureCriticalSet_of_subsingleton`,
  `PaperLib.Statistics.Multivariate.eq_centerMass_of_mem_gaussianMixtureCriticalSet_scalar`,
  `PaperLib.Statistics.Multivariate.gaussianMixtureCriticalSet_subset_convexHull_of_scalar`:
  zero-dimensional and single-component finiteness and isotropic convex-hull confinement.
* `PaperLib.Statistics.Multivariate.infinite_gaussianMixtureCriticalSet_of_isEmpty`,
  `PaperLib.Statistics.Multivariate.infinite_gaussianMixtureCriticalSet_zero_weights`,
  `PaperLib.Statistics.Multivariate.infinite_gaussianMixtureCriticalSet_zero_cov`,
  `PaperLib.Statistics.Multivariate.infinite_gaussianMixtureCriticalSet_signed_cancel`: sharpness
  of nonemptiness, weight positivity, covariance positive definiteness, and parameter distinctness.

## References

* M. Á. Carreira-Perpiñán and C. K. I. Williams, *On the Number of Modes of a Gaussian Mixture*,
  Scale Space Methods in Computer Vision, Springer, Berlin, 2003,
  `doi:10.1007/3-540-44935-3_44`.
* S. Ray and B. G. Lindsay, *The topography of multivariate normal mixtures*, Ann. Statist. 33
  (2005), 2042–2065, `doi:10.1214/009053605000000417`.
* C. Améndola, A. Engström, and C. Haase, *Maximum number of modes of Gaussian mixtures*, Inf.
  Inference 9 (2020), 587–624, `doi:10.1093/imaiai/iaz013`.
-/

public section

noncomputable section

open Convexity Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.Statistics.Multivariate

open TauCeti.Probability

universe u v

variable {κ : Type u} {ι : Type v} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-! ### Weighted multivariate Gaussian mixtures and simplex bridge -/

/-- Weighted finite linear combination of multivariate Gaussian density kernels on
`EuclideanSpace ℝ ι`:
$f_{w, m, S}(x) = \sum_{k \in \kappa} w_k \varphi_{m_k, S_k}(x)$. -/
def weightedGaussianMixtureReal (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ k, w k * multivariateGaussianPDFReal (m k) (S k) x

/-- Function-level unfolding of `PaperLib.Statistics.Multivariate.weightedGaussianMixtureReal`. -/
theorem weightedGaussianMixtureReal_def (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    weightedGaussianMixtureReal w m S =
      fun x ↦ ∑ k, w k * multivariateGaussianPDFReal (m k) (S k) x := by rfl

/-- Pointwise evaluation of `PaperLib.Statistics.Multivariate.weightedGaussianMixtureReal`. -/
@[simp, grind =]
theorem weightedGaussianMixtureReal_apply (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedGaussianMixtureReal w m S x =
      ∑ k, w k * multivariateGaussianPDFReal (m k) (S k) x := by rfl

/-- With identically zero weights, `weightedGaussianMixtureReal` vanishes identically. -/
@[simp, grind =]
theorem weightedGaussianMixtureReal_zero_weights (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    weightedGaussianMixtureReal (0 : κ → ℝ) m S = 0 := by
  ext x
  simp

/-- Over an empty component index type, `weightedGaussianMixtureReal` vanishes identically. -/
theorem weightedGaussianMixtureReal_of_isEmpty [IsEmpty κ] (w : κ → ℝ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    weightedGaussianMixtureReal w m S = 0 := by
  ext x
  simp

/-- A weighted Gaussian mixture with nonnegative weights is nonnegative everywhere. -/
theorem weightedGaussianMixtureReal_nonneg {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ weightedGaussianMixtureReal w m S x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (multivariateGaussianPDFReal_nonneg (m k) (S k) x)

/-- A nonnegative-weight Gaussian mixture with at least one positive-weight positive-definite
component is strictly positive everywhere. -/
theorem weightedGaussianMixtureReal_pos_of_exists {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (h : ∃ k, 0 < w k ∧ (S k).PosDef) (x : EuclideanSpace ℝ ι) :
    0 < weightedGaussianMixtureReal w m S x := by
  obtain ⟨k, hwk, hSk⟩ := h
  exact Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (hw j) (multivariateGaussianPDFReal_nonneg (m j) (S j) x))
    ⟨k, Finset.mem_univ k, mul_pos hwk (multivariateGaussianPDFReal_pos hSk.det_pos (m k) x)⟩

/-- A nonempty Gaussian mixture with strictly positive weights and positive-definite covariances is
strictly positive everywhere. -/
theorem weightedGaussianMixtureReal_pos [Nonempty κ] {w : κ → ℝ} (hw : ∀ k, 0 < w k)
    (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef)
    (x : EuclideanSpace ℝ ι) :
    0 < weightedGaussianMixtureReal w m S x := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  exact weightedGaussianMixtureReal_pos_of_exists (fun k ↦ (hw k).le) ⟨k₀, hw k₀, hS k₀⟩ x

/-- Every `weightedGaussianMixtureReal` is Borel-measurable. -/
@[fun_prop]
theorem measurable_weightedGaussianMixtureReal (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    Measurable (weightedGaussianMixtureReal w m S) := by
  unfold weightedGaussianMixtureReal
  fun_prop

/-- When every positive-weight component has positive-definite covariance, the probability mixture
density `multivariateGaussianMixturePDFReal p m S` equals `weightedGaussianMixtureReal` with the
coerced simplex weights. -/
theorem multivariateGaussianMixturePDFReal_eq_weightedGaussianMixtureReal
    {p : StdSimplex ℝ≥0 κ} {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, 0 < p.weights k → (S k).PosDef) :
    multivariateGaussianMixturePDFReal p m S =
      weightedGaussianMixtureReal (fun k ↦ (p.weights k : ℝ)) m S :=
  funext fun x ↦ multivariateGaussianMixturePDFReal_eq_sum_of_posDef hS x

/-- Pointwise form of `multivariateGaussianMixturePDFReal_eq_weightedGaussianMixtureReal`. -/
theorem multivariateGaussianMixturePDFReal_apply_eq_weightedGaussianMixtureReal
    {p : StdSimplex ℝ≥0 κ} {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, 0 < p.weights k → (S k).PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianMixturePDFReal p m S x =
      weightedGaussianMixtureReal (fun k ↦ (p.weights k : ℝ)) m S x :=
  multivariateGaussianMixturePDFReal_eq_sum_of_posDef hS x

/-- Grouping identical component parameter pairs `(m k, S k)` merges any nonempty positive-weight
mixture into an equal mixture over a nonempty finite index type with pairwise distinct component
parameters `(m' k', S' k')`. -/
theorem exists_injective_weightedGaussianMixtureReal_eq [Nonempty κ] {w : κ → ℝ}
    (hw : ∀ k, 0 < w k) (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) :
    ∃ (κ' : Type u) (_ : Fintype κ') (_ : Nonempty κ') (w' : κ' → ℝ)
      (m' : κ' → EuclideanSpace ℝ ι) (S' : κ' → Matrix ι ι ℝ),
      (∀ k', 0 < w' k') ∧ (∀ k', (S' k').PosDef) ∧
      Function.Injective (fun k' ↦ (m' k', S' k')) ∧
      weightedGaussianMixtureReal w m S = weightedGaussianMixtureReal w' m' S' := by
  classical
  let s : Setoid κ :=
    { r := fun k₁ k₂ ↦ m k₁ = m k₂ ∧ S k₁ = S k₂
      iseqv := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩,
        fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩ }
  let κ' := Quotient s
  let w' : κ' → ℝ := fun q ↦ ∑ k with Quotient.mk s k = q, w k
  let m' : κ' → EuclideanSpace ℝ ι := Quotient.lift m fun _ _ h ↦ h.1
  let S' : κ' → Matrix ι ι ℝ := Quotient.lift S fun _ _ h ↦ h.2
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  refine ⟨κ', inferInstance, ⟨Quotient.mk s k₀⟩, w', m', S', ?_, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨k, rfl⟩ := Quotient.exists_rep q
    exact Finset.sum_pos (fun j _ ↦ hw j) ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
  · intro q
    obtain ⟨k, rfl⟩ := Quotient.exists_rep q
    exact hS k
  · intro q₁ q₂ hq
    obtain ⟨k₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨k₂, rfl⟩ := Quotient.exists_rep q₂
    have hm : m k₁ = m k₂ := congrArg Prod.fst hq
    have hSm : S k₁ = S k₂ := congrArg Prod.snd hq
    exact Quotient.sound ⟨hm, hSm⟩
  · ext x
    simp only [weightedGaussianMixtureReal_apply]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := Quotient.mk s)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hterm : ∀ k ∈ Finset.filter (fun k ↦ Quotient.mk s k = q) Finset.univ,
        w k * multivariateGaussianPDFReal (m k) (S k) x =
          w k * multivariateGaussianPDFReal (m' q) (S' q) x := by
      intro k hk
      have hkq : Quotient.mk s k = q := (Finset.mem_filter.mp hk).2
      subst hkq
      rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]

/-- Restricting a nonnegative-weight mixture with at least one positive weight to its positive
support `{k : κ // 0 < w k}` yields an equal mixture with strictly positive weights and
positive-definite covariances. -/
theorem exists_pos_weights_weightedGaussianMixtureReal_eq {w : κ → ℝ}
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_pos : ∃ k, 0 < w k)
    (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, 0 < w k → (S k).PosDef) :
    ∃ (κ' : Type u) (_ : Fintype κ') (_ : Nonempty κ') (w' : κ' → ℝ)
      (m' : κ' → EuclideanSpace ℝ ι) (S' : κ' → Matrix ι ι ℝ),
      (∀ k', 0 < w' k') ∧ (∀ k', (S' k').PosDef) ∧
      weightedGaussianMixtureReal w m S = weightedGaussianMixtureReal w' m' S' := by
  classical
  let κ' : Type u := {k : κ // 0 < w k}
  obtain ⟨k₀, hk₀⟩ := hw_pos
  refine ⟨κ', inferInstance, ⟨⟨k₀, hk₀⟩⟩, fun k' ↦ w k'.1, fun k' ↦ m k'.1, fun k' ↦ S k'.1,
    fun k' ↦ k'.2, fun k' ↦ hS k'.1 k'.2, ?_⟩
  ext x
  simp only [weightedGaussianMixtureReal_apply]
  have hsub : ∑ k' : κ', w k'.1 * multivariateGaussianPDFReal (m k'.1) (S k'.1) x =
      ∑ k ∈ Finset.filter (fun k ↦ 0 < w k) Finset.univ,
        w k * multivariateGaussianPDFReal (m k) (S k) x := by
    refine (Finset.sum_subtype (Finset.filter (fun k ↦ 0 < w k) Finset.univ)
      (fun k ↦ by simp) (fun k ↦ w k * multivariateGaussianPDFReal (m k) (S k) x)).symm
  rw [hsub]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
  have hwk : w k = 0 := le_antisymm (not_lt.mp fun hpos ↦ hk (Finset.mem_filter.mpr
    ⟨Finset.mem_univ k, hpos⟩)) (hw_nonneg k)
  simp [hwk]

/-! ### Symmetry, bounds, cocompact decay, smoothness, and score/gradient identities -/

/-- Unconditional symmetry of `multivariateGaussianPDFReal` in its location `m` and evaluation
point `x` for any matrix `S`. -/
theorem multivariateGaussianPDFReal_comm (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x = multivariateGaussianPDFReal x S m := by
  rw [congrFun (multivariateGaussianPDFReal_def m S) x,
    congrFun (multivariateGaussianPDFReal_def x S) m]
  have hneg : x - m = -(m - x) := (neg_sub m x).symm
  rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Evaluation of `multivariateGaussianPDFReal m S` at the mean `x = m`. -/
@[simp, grind =]
theorem multivariateGaussianPDFReal_self (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussianPDFReal m S m =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [congrFun (multivariateGaussianPDFReal_def m S) m]
  simp

private lemma inner_inv_toEuclideanLin_pos {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {z : EuclideanSpace ℝ ι} (hz : z ≠ 0) :
    0 < ⟪z, S⁻¹.toEuclideanLin z⟫ := by
  have hz' : z.ofLp ≠ 0 := fun h ↦ hz (WithLp.ofLp_injective 2 h)
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial, dotProduct_comm]
  exact hS.inv.dotProduct_mulVec_pos hz'

private lemma inner_inv_toEuclideanLin_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (z : EuclideanSpace ℝ ι) :
    0 ≤ ⟪z, S⁻¹.toEuclideanLin z⟫ := by
  by_cases hz : z = 0
  · simp [hz]
  · exact (inner_inv_toEuclideanLin_pos hS hz).le

/-- Sharp peak bound for a multivariate Gaussian density with positive-definite covariance `S`. -/
theorem multivariateGaussianPDFReal_le {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [congrFun (multivariateGaussianPDFReal_def m S) x]
  have hquad : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
    inner_inv_toEuclideanLin_nonneg hS (x - m)
  have hexp : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < S.det := hS.det_pos
    positivity
  simpa using mul_le_mul_of_nonneg_left hexp hc

/-- For positive-definite `S`, `multivariateGaussianPDFReal m S x` attains its normalizing peak
constant if and only if `x = m`. -/
theorem multivariateGaussianPDFReal_eq_max_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {m x : EuclideanSpace ℝ ι} :
    multivariateGaussianPDFReal m S x =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) ↔ x = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ multivariateGaussianPDFReal_self m S⟩
  rw [congrFun (multivariateGaussianPDFReal_def m S) x] at h
  have hdet : 0 < S.det := hS.det_pos
  have hc : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    positivity
  have hexp : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) = 1 :=
    mul_left_cancel₀ hc.ne' (by simpa using h)
  simp only [Real.exp_eq_one_iff] at hexp
  have hq : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ = 0 := by linarith
  by_contra hne
  exact (inner_inv_toEuclideanLin_pos hS (sub_ne_zero.mpr hne)).ne' hq

/-- Uniform quadratic coercivity of the precision quadratic form `z ↦ ⟪z, S⁻¹ z⟫` for
positive-definite `S`. -/
theorem exists_pos_forall_le_inner_inv_toEuclideanLin {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ c > 0, ∀ z : EuclideanSpace ℝ ι, c * ‖z‖ ^ 2 ≤ ⟪z, S⁻¹.toEuclideanLin z⟫ := by
  by_cases hι : Nonempty ι
  · let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
    let q : EuclideanSpace ℝ ι → ℝ := fun u ↦ ⟪u, L u⟫
    have hq_cont : Continuous q := continuous_id.inner L.continuous
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn hne hq_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      simp [h0] at hu₀_norm
    have hc_pos : 0 < q u₀ := by
      simpa [q, L, Matrix.toEuclideanCLM_apply] using inner_inv_toEuclideanLin_pos hS hu₀_ne
    refine ⟨q u₀, hc_pos, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let u : EuclideanSpace ℝ ι := ‖z‖⁻¹ • z
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hmin : q u₀ ≤ q u := hu₀_min hu_mem
      have hqu : q u = ‖z‖⁻¹ ^ 2 * ⟪z, S⁻¹.toEuclideanLin z⟫ := by
        simp only [q, u, L, Matrix.toEuclideanCLM_apply, map_smul, real_inner_smul_left,
          real_inner_smul_right]
        ring
      rw [hqu] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖z‖)
      have hcancel : ‖z‖⁻¹ ^ 2 * ⟪z, S⁻¹.toEuclideanLin z⟫ * ‖z‖ ^ 2 =
          ⟪z, S⁻¹.toEuclideanLin z⟫ := by
        have hnz : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
        rw [inv_pow, mul_right_comm, inv_mul_cancel₀ hnz, one_mul]
      rwa [hcancel] at hmul
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
    rw [Subsingleton.elim z 0]
    simp

/-- For positive-definite `S`, `multivariateGaussianPDFReal m S` vanishes along the cocompact
filter on `EuclideanSpace ℝ ι`. -/
theorem tendsto_multivariateGaussianPDFReal_cocompact {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m : EuclideanSpace ℝ ι) :
    Tendsto (multivariateGaussianPDFReal m S) (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
  by_cases hι : Nonempty ι
  · obtain ⟨c, hc_pos, hcoerc⟩ := exists_pos_forall_le_inner_inv_toEuclideanLin hS
    have hnorm : Tendsto (fun x : EuclideanSpace ℝ ι ↦ ‖x - m‖)
        (cocompact (EuclideanSpace ℝ ι)) atTop := by
      simpa [dist_eq_norm] using tendsto_dist_right_cocompact_atTop m
    have hsq : Tendsto (fun x : EuclideanSpace ℝ ι ↦ ‖x - m‖ ^ 2)
        (cocompact (EuclideanSpace ℝ ι)) atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm
    have hscaled : Tendsto (fun x : EuclideanSpace ℝ ι ↦ (c / 2) * ‖x - m‖ ^ 2)
        (cocompact (EuclideanSpace ℝ ι)) atTop :=
      Tendsto.const_mul_atTop (half_pos hc_pos) hsq
    have hneg : Tendsto (fun x : EuclideanSpace ℝ ι ↦ -((c / 2) * ‖x - m‖ ^ 2))
        (cocompact (EuclideanSpace ℝ ι)) atBot :=
      tendsto_neg_atTop_atBot.comp hscaled
    have hquad_bot : Tendsto (fun x : EuclideanSpace ℝ ι ↦ -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)
        (cocompact (EuclideanSpace ℝ ι)) atBot := by
      refine tendsto_atBot_mono (fun x ↦ ?_) hneg
      have hx := hcoerc (x - m)
      linarith
    have hexp : Tendsto
        (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2))
        (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hquad_bot
    have hmul := hexp.const_mul
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
    rw [mul_zero] at hmul
    simpa only [multivariateGaussianPDFReal_def] using hmul
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [Filter.cocompact_eq_bot]
    exact tendsto_bot

/-- When all component covariances `S k` are positive definite, `weightedGaussianMixtureReal w m S`
vanishes along the cocompact filter on `EuclideanSpace ℝ ι`. -/
theorem tendsto_weightedGaussianMixtureReal_cocompact {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι) :
    Tendsto (weightedGaussianMixtureReal w m S) (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
  classical
  rw [weightedGaussianMixtureReal_def]
  have hsum : ∀ s : Finset κ,
      Tendsto (fun x : EuclideanSpace ℝ ι ↦
        ∑ k ∈ s, w k * multivariateGaussianPDFReal (m k) (S k) x)
        (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      have hk0 : Tendsto (fun x ↦ w k * multivariateGaussianPDFReal (m k) (S k) x)
          (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
        simpa using (tendsto_multivariateGaussianPDFReal_cocompact (hS k) (m k)).const_mul (w k)
      simpa using hk0.add ih
  exact hsum Finset.univ

/-- Unconditional smoothness (and real-analyticity for `n = ⊤`) of `multivariateGaussianPDFReal m S`
for every mean `m` and matrix `S`. -/
@[fun_prop]
theorem contDiff_multivariateGaussianPDFReal {n : WithTop ℕ∞} (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    ContDiff ℝ n (multivariateGaussianPDFReal m S) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  have hfun : multivariateGaussianPDFReal m S = fun x : EuclideanSpace ℝ ι ↦
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x - m, L (x - m)⟫ / 2) := by
    ext x
    simp [multivariateGaussianPDFReal_def, L, Matrix.toEuclideanCLM_apply]
  rw [hfun]
  have hsub : ContDiff ℝ n (fun x : EuclideanSpace ℝ ι ↦ x - m) := contDiff_id.sub contDiff_const
  exact contDiff_const.mul (ContDiff.exp ((hsub.inner ℝ (L.contDiff.comp hsub)).neg.div_const 2))

/-- Every `multivariateGaussianPDFReal m S` is globally Fréchet-differentiable over `ℝ`. -/
@[fun_prop]
theorem differentiable_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Differentiable ℝ (multivariateGaussianPDFReal m S) :=
  (contDiff_multivariateGaussianPDFReal (n := 1) m S).differentiable one_ne_zero

/-- Every `multivariateGaussianPDFReal m S` is continuous. -/
@[fun_prop]
theorem continuous_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Continuous (multivariateGaussianPDFReal m S) :=
  (contDiff_multivariateGaussianPDFReal (n := 0) m S).continuous

/-- Unconditional smoothness (and real-analyticity for `n = ⊤`) of
`weightedGaussianMixtureReal w m S`. -/
@[fun_prop]
theorem contDiff_weightedGaussianMixtureReal {n : WithTop ℕ∞} (w : κ → ℝ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    ContDiff ℝ n (weightedGaussianMixtureReal w m S) := by
  rw [weightedGaussianMixtureReal_def]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_multivariateGaussianPDFReal (m k) (S k))

/-- Global Fréchet differentiability of `weightedGaussianMixtureReal w m S`. -/
@[fun_prop]
theorem differentiable_weightedGaussianMixtureReal (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    Differentiable ℝ (weightedGaussianMixtureReal w m S) :=
  (contDiff_weightedGaussianMixtureReal (n := 1) w m S).differentiable one_ne_zero

/-- Continuity of `weightedGaussianMixtureReal w m S`. -/
@[fun_prop]
theorem continuous_weightedGaussianMixtureReal (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    Continuous (weightedGaussianMixtureReal w m S) :=
  (contDiff_weightedGaussianMixtureReal (n := 0) w m S).continuous

/-- Exact Fréchet derivative of `multivariateGaussianPDFReal m S` at `x` when `S` is positive
definite. -/
theorem hasFDerivAt_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m x : EuclideanSpace ℝ ι) :
    HasFDerivAt (multivariateGaussianPDFReal m S)
      (toDual ℝ (EuclideanSpace ℝ ι)
        (-(multivariateGaussianPDFReal m S x) • S⁻¹.toEuclideanLin (x - m))) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  have hsymm : ∀ u v, ⟪L u, v⟫ = ⟪u, L v⟫ := fun u v ↦ by
    have h1 : S⁻¹.IsHermitian := hS.inv.isHermitian
    simpa [L, Matrix.toEuclideanCLM_apply] using (Matrix.isSymmetric_toEuclideanLin_iff.mpr h1) u v
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x :=
    (hasFDerivAt_id x).sub_const m
  have hLsub : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ L (y - m)) L x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using L.hasFDerivAt.comp x hsub
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (-1 / 2 : ℝ) * ⟪y - m, L (y - m)⟫)
      (-(toDual ℝ (EuclideanSpace ℝ ι) (L (x - m)))) x := by
    have hraw := (hsub.inner ℝ hLsub).const_mul (-1 / 2 : ℝ)
    refine hraw.congr_fderiv ?_
    ext h
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      neg_apply, toDual_apply_apply, smul_eq_mul]
    rw [← hsymm (x - m) h, real_inner_comm (L (x - m)) h]
    ring
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hexp : HasFDerivAt
      (fun y : EuclideanSpace ℝ ι ↦ c * Real.exp ((-1 / 2 : ℝ) * ⟪y - m, L (y - m)⟫))
      (c • (Real.exp ((-1 / 2 : ℝ) * ⟪x - m, L (x - m)⟫) •
        -(toDual ℝ (EuclideanSpace ℝ ι) (L (x - m))))) x :=
    hquad.exp.const_mul c
  have hfun : multivariateGaussianPDFReal m S =
      fun y : EuclideanSpace ℝ ι ↦ c * Real.exp ((-1 / 2 : ℝ) * ⟪y - m, L (y - m)⟫) := by
    ext y
    rw [congrFun (multivariateGaussianPDFReal_def m S) y]
    simp only [c, L, Matrix.toEuclideanCLM_apply]
    congr 2
    ring
  rw [hfun]
  refine hexp.congr_fderiv ?_
  ext h
  simp only [smul_apply, neg_apply, toDual_apply_apply, map_smul, smul_eq_mul, L,
    Matrix.toEuclideanCLM_apply]
  ring

/-- Exact Riesz gradient of `multivariateGaussianPDFReal m S` at `x` when `S` is positive
definite: $\nabla_x \varphi_{m, S}(x) = -\varphi_{m, S}(x)\, S^{-1}(x - m)$. -/
theorem hasGradientAt_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m x : EuclideanSpace ℝ ι) :
    HasGradientAt (multivariateGaussianPDFReal m S)
      (-(multivariateGaussianPDFReal m S x) • S⁻¹.toEuclideanLin (x - m)) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_multivariateGaussianPDFReal hS m x)

/-- Pointwise gradient formula for `multivariateGaussianPDFReal m S` when `S` is positive
definite. -/
theorem gradient_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m x : EuclideanSpace ℝ ι) :
    gradient (multivariateGaussianPDFReal m S) x =
      -(multivariateGaussianPDFReal m S x) • S⁻¹.toEuclideanLin (x - m) :=
  (hasGradientAt_multivariateGaussianPDFReal hS m x).gradient

/-- Covariance-multiplied score identity
$S \nabla_x \varphi_{m, S}(x) = \varphi_{m, S}(x) (m - x)$ for positive-definite `S`. -/
theorem toEuclideanLin_gradient_multivariateGaussianPDFReal {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (m x : EuclideanSpace ℝ ι) :
    S.toEuclideanLin (gradient (multivariateGaussianPDFReal m S) x) =
      multivariateGaussianPDFReal m S x • (m - x) := by
  rw [gradient_multivariateGaussianPDFReal hS m x, map_smul]
  have hinv : S.toEuclideanLin (S⁻¹.toEuclideanLin (x - m)) = x - m := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hS.det_pos.ne' (x - m)
  rw [hinv, neg_smul, ← smul_neg, neg_sub]

omit [DecidableEq ι] in
private lemma fderiv_eq_zero_iff_gradient_eq_zero {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} :
    fderiv ℝ f x = 0 ↔ gradient f x = 0 := by
  rw [← toDual_gradient (𝕜 := ℝ) (F := EuclideanSpace ℝ ι) (f := f) (x := x)]
  exact map_eq_zero_iff (toDual ℝ (EuclideanSpace ℝ ι)) (toDual ℝ (EuclideanSpace ℝ ι)).injective

/-- For positive-definite `S`, the gradient of `multivariateGaussianPDFReal m S` vanishes at `x` if
and only if `x = m`. -/
theorem gradient_multivariateGaussianPDFReal_eq_zero_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {m x : EuclideanSpace ℝ ι} :
    gradient (multivariateGaussianPDFReal m S) x = 0 ↔ x = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, gradient_multivariateGaussianPDFReal hS]⟩
  have hscore := toEuclideanLin_gradient_multivariateGaussianPDFReal hS m x
  rw [h, map_zero] at hscore
  have hpos : 0 < multivariateGaussianPDFReal m S x :=
    multivariateGaussianPDFReal_pos hS.det_pos m x
  have hsub : m - x = 0 := (smul_eq_zero.mp hscore.symm).resolve_left hpos.ne'
  exact (sub_eq_zero.mp hsub).symm

/-- For positive-definite `S`, the Fréchet derivative of `multivariateGaussianPDFReal m S` vanishes
at `x` if and only if `x = m`. -/
theorem fderiv_multivariateGaussianPDFReal_eq_zero_iff {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {m x : EuclideanSpace ℝ ι} :
    fderiv ℝ (multivariateGaussianPDFReal m S) x = 0 ↔ x = m :=
  fderiv_eq_zero_iff_gradient_eq_zero.trans (gradient_multivariateGaussianPDFReal_eq_zero_iff hS)

/-- Exact `HasGradientAt` formula for `weightedGaussianMixtureReal w m S` when every `S k` is
positive definite. -/
theorem hasGradientAt_weightedGaussianMixtureReal {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (weightedGaussianMixtureReal w m S)
      (-∑ k, (w k * multivariateGaussianPDFReal (m k) (S k) x) •
        (S k)⁻¹.toEuclideanLin (x - m k)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, weightedGaussianMixtureReal_def, ← Finset.sum_fn]
  have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
    (hasFDerivAt_multivariateGaussianPDFReal (hS k) (m k) x).const_mul (w k)
  refine hsum.congr_fderiv ?_
  simp only [map_neg, map_sum, map_smul, neg_smul, smul_neg, Finset.sum_neg_distrib, mul_smul]

/-- Pointwise gradient formula for `weightedGaussianMixtureReal w m S` when every `S k` is positive
definite:
$\nabla f_{w, m, S}(x) = -\sum_{k \in \kappa} w_k \varphi_{m_k, S_k}(x)\, S_k^{-1}(x - m_k)$. -/
theorem gradient_weightedGaussianMixtureReal {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    gradient (weightedGaussianMixtureReal w m S) x =
      -∑ k, (w k * multivariateGaussianPDFReal (m k) (S k) x) •
        (S k)⁻¹.toEuclideanLin (x - m k) :=
  (hasGradientAt_weightedGaussianMixtureReal hS w m x).gradient

/-! ### Critical-point, local-mode, and global-maximizer sets -/

/-- Set of critical (stationary) points of `weightedGaussianMixtureReal w m S`. -/
def gaussianMixtureCriticalSet (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | fderiv ℝ (weightedGaussianMixtureReal w m S) x = 0}

/-- Definitional unfolding of `PaperLib.Statistics.Multivariate.gaussianMixtureCriticalSet`. -/
theorem gaussianMixtureCriticalSet_def (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    gaussianMixtureCriticalSet w m S =
      {x | fderiv ℝ (weightedGaussianMixtureReal w m S) x = 0} := by rfl

/-- Membership characterization for `gaussianMixtureCriticalSet` via `fderiv`. -/
@[simp, grind =]
theorem mem_gaussianMixtureCriticalSet_iff {w : κ → ℝ} {m : κ → EuclideanSpace ℝ ι}
    {S : κ → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ gaussianMixtureCriticalSet w m S ↔
      fderiv ℝ (weightedGaussianMixtureReal w m S) x = 0 := by rfl

/-- Membership characterization for `gaussianMixtureCriticalSet` via the Riesz `gradient`. -/
theorem mem_gaussianMixtureCriticalSet_iff_gradient_eq_zero {w : κ → ℝ}
    {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ gaussianMixtureCriticalSet w m S ↔
      gradient (weightedGaussianMixtureReal w m S) x = 0 :=
  fderiv_eq_zero_iff_gradient_eq_zero

/-- Explicit score-sum characterization of `gaussianMixtureCriticalSet` when all `S k` are positive
definite. -/
theorem mem_gaussianMixtureCriticalSet_iff_sum_eq_zero {w : κ → ℝ}
    {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef)
    {x : EuclideanSpace ℝ ι} :
    x ∈ gaussianMixtureCriticalSet w m S ↔
      ∑ k, (w k * multivariateGaussianPDFReal (m k) (S k) x) •
        (S k)⁻¹.toEuclideanLin (x - m k) = 0 := by
  rw [mem_gaussianMixtureCriticalSet_iff_gradient_eq_zero,
    gradient_weightedGaussianMixtureReal hS w m x, neg_eq_zero]

/-- Two parameterizations defining the same mixture function have the same critical set. -/
theorem gaussianMixtureCriticalSet_congr {κ' : Type*} [Fintype κ']
    {w : κ → ℝ} {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    {w' : κ' → ℝ} {m' : κ' → EuclideanSpace ℝ ι} {S' : κ' → Matrix ι ι ℝ}
    (h : weightedGaussianMixtureReal w m S = weightedGaussianMixtureReal w' m' S') :
    gaussianMixtureCriticalSet w m S = gaussianMixtureCriticalSet w' m' S' := by
  simp only [gaussianMixtureCriticalSet_def, h]

/-- Set of local modes (local maximizers) of `weightedGaussianMixtureReal w m S`. -/
def gaussianMixtureModeSet (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | IsLocalMax (weightedGaussianMixtureReal w m S) x}

/-- Definitional unfolding of `PaperLib.Statistics.Multivariate.gaussianMixtureModeSet`. -/
theorem gaussianMixtureModeSet_def (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    gaussianMixtureModeSet w m S =
      {x | IsLocalMax (weightedGaussianMixtureReal w m S) x} := by rfl

/-- Membership characterization for `gaussianMixtureModeSet`. -/
@[simp, grind =]
theorem mem_gaussianMixtureModeSet_iff {w : κ → ℝ} {m : κ → EuclideanSpace ℝ ι}
    {S : κ → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ gaussianMixtureModeSet w m S ↔ IsLocalMax (weightedGaussianMixtureReal w m S) x := by rfl

/-- Two parameterizations defining the same mixture function have the same local-mode set. -/
theorem gaussianMixtureModeSet_congr {κ' : Type*} [Fintype κ']
    {w : κ → ℝ} {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    {w' : κ' → ℝ} {m' : κ' → EuclideanSpace ℝ ι} {S' : κ' → Matrix ι ι ℝ}
    (h : weightedGaussianMixtureReal w m S = weightedGaussianMixtureReal w' m' S') :
    gaussianMixtureModeSet w m S = gaussianMixtureModeSet w' m' S' := by
  simp only [gaussianMixtureModeSet_def, h]

/-- Every local mode of `weightedGaussianMixtureReal w m S` is a critical point. -/
theorem gaussianMixtureModeSet_subset_criticalSet (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    gaussianMixtureModeSet w m S ⊆ gaussianMixtureCriticalSet w m S :=
  fun _ hx ↦ hx.fderiv_eq_zero

/-- Set of global maximizers of `weightedGaussianMixtureReal w m S` on `EuclideanSpace ℝ ι`. -/
def gaussianMixtureGlobalMaxSet (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | IsMaxOn (weightedGaussianMixtureReal w m S) Set.univ x}

/-- Definitional unfolding of `PaperLib.Statistics.Multivariate.gaussianMixtureGlobalMaxSet`. -/
theorem gaussianMixtureGlobalMaxSet_def (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    gaussianMixtureGlobalMaxSet w m S =
      {x | IsMaxOn (weightedGaussianMixtureReal w m S) Set.univ x} := by rfl

/-- Membership characterization for `gaussianMixtureGlobalMaxSet`. -/
@[simp, grind =]
theorem mem_gaussianMixtureGlobalMaxSet_iff {w : κ → ℝ} {m : κ → EuclideanSpace ℝ ι}
    {S : κ → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ gaussianMixtureGlobalMaxSet w m S ↔
      IsMaxOn (weightedGaussianMixtureReal w m S) Set.univ x := by rfl

/-- Two parameterizations defining the same mixture function have the same global-maximizer set. -/
theorem gaussianMixtureGlobalMaxSet_congr {κ' : Type*} [Fintype κ']
    {w : κ → ℝ} {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    {w' : κ' → ℝ} {m' : κ' → EuclideanSpace ℝ ι} {S' : κ' → Matrix ι ι ℝ}
    (h : weightedGaussianMixtureReal w m S = weightedGaussianMixtureReal w' m' S') :
    gaussianMixtureGlobalMaxSet w m S = gaussianMixtureGlobalMaxSet w' m' S' := by
  simp only [gaussianMixtureGlobalMaxSet_def, h]

/-- Every global maximizer of `weightedGaussianMixtureReal w m S` is a local mode. -/
theorem gaussianMixtureGlobalMaxSet_subset_modeSet (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    gaussianMixtureGlobalMaxSet w m S ⊆ gaussianMixtureModeSet w m S :=
  fun _ hx ↦ hx.isLocalMax Filter.univ_mem

/-- Every global maximizer of `weightedGaussianMixtureReal w m S` is a critical point. -/
theorem gaussianMixtureGlobalMaxSet_subset_criticalSet (w : κ → ℝ) (m : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) :
    gaussianMixtureGlobalMaxSet w m S ⊆ gaussianMixtureCriticalSet w m S :=
  (gaussianMixtureGlobalMaxSet_subset_modeSet w m S).trans
    (gaussianMixtureModeSet_subset_criticalSet w m S)

/-- Every nonempty positive-weight Gaussian mixture with positive-definite covariances attains a
global maximum on `EuclideanSpace ℝ ι`. -/
theorem gaussianMixtureGlobalMaxSet_nonempty [Nonempty κ] {w : κ → ℝ} (hw : ∀ k, 0 < w k)
    (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) :
    (gaussianMixtureGlobalMaxSet w m S).Nonempty := by
  let f := weightedGaussianMixtureReal w m S
  have hf_pos : 0 < f 0 := weightedGaussianMixtureReal_pos hw m hS 0
  have hf_tend : Tendsto f (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) :=
    tendsto_weightedGaussianMixtureReal_cocompact hS w m
  have hmem : f ⁻¹' Iio (f 0) ∈ cocompact (EuclideanSpace ℝ ι) :=
    hf_tend (Iio_mem_nhds hf_pos)
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp hmem
  let L : Set (EuclideanSpace ℝ ι) := {x | f 0 ≤ f x}
  have hL_closed : IsClosed L :=
    isClosed_le continuous_const (continuous_weightedGaussianMixtureReal w m S)
  have hL_sub : L ⊆ K := by
    intro x hx
    by_contra hxK
    have hlt : f x < f 0 := hK_sub hxK
    exact not_le_of_gt hlt hx
  have hL_comp : IsCompact L := hK_comp.of_isClosed_subset hL_closed hL_sub
  have hL_ne : L.Nonempty := ⟨0, by simp [L]⟩
  obtain ⟨x₀, hx₀L, hx₀_max⟩ :=
    hL_comp.exists_isMaxOn hL_ne (continuous_weightedGaussianMixtureReal w m S).continuousOn
  refine ⟨x₀, fun y _ ↦ ?_⟩
  by_cases hy : f 0 ≤ f y
  · exact hx₀_max hy
  · exact (lt_of_not_ge hy).le.trans hx₀L

/-- Every nonempty positive-weight Gaussian mixture with positive-definite covariances has at least
one local mode. -/
theorem gaussianMixtureModeSet_nonempty [Nonempty κ] {w : κ → ℝ} (hw : ∀ k, 0 < w k)
    (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) :
    (gaussianMixtureModeSet w m S).Nonempty :=
  (gaussianMixtureGlobalMaxSet_nonempty hw m hS).mono
    (gaussianMixtureGlobalMaxSet_subset_modeSet w m S)

/-- Every nonempty positive-weight Gaussian mixture with positive-definite covariances has at least
one critical point. -/
theorem gaussianMixtureCriticalSet_nonempty [Nonempty κ] {w : κ → ℝ} (hw : ∀ k, 0 < w k)
    (m : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosDef) :
    (gaussianMixtureCriticalSet w m S).Nonempty :=
  (gaussianMixtureGlobalMaxSet_nonempty hw m hS).mono
    (gaussianMixtureGlobalMaxSet_subset_criticalSet w m S)

/-! ### Elementary base cases and isotropic convex-hull confinement -/

/-- Zero-dimensional base case: when `ι` is empty, `EuclideanSpace ℝ ι` is finite, so
`gaussianMixtureCriticalSet w m S` is unconditionally finite. -/
theorem finite_gaussianMixtureCriticalSet_of_isEmpty [IsEmpty ι] (w : κ → ℝ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    (gaussianMixtureCriticalSet w m S).Finite :=
  Set.toFinite _

/-- Single-component uniqueness: on `[Unique κ]` with nonzero weight `w default ≠ 0` and
positive-definite covariance `(S default).PosDef`, the unique critical point of the mixture is
`m default`. -/
theorem gaussianMixtureCriticalSet_unique [Unique κ] {w : κ → ℝ} (hw : w default ≠ 0)
    {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ} (hS : (S default).PosDef) :
    gaussianMixtureCriticalSet w m S = {m default} := by
  ext x
  have hfun : weightedGaussianMixtureReal w m S =
      fun y ↦ w default * multivariateGaussianPDFReal (m default) (S default) y := by
    ext y
    simp [weightedGaussianMixtureReal_apply]
  rw [mem_gaussianMixtureCriticalSet_iff, hfun, Set.mem_singleton_iff,
    fderiv_const_mul (differentiable_multivariateGaussianPDFReal (m default) (S default) x),
    smul_eq_zero, or_iff_right hw, fderiv_multivariateGaussianPDFReal_eq_zero_iff hS]

/-- Single-component finiteness on any nonempty subsingleton index type with positive weight and
positive-definite covariance. -/
theorem finite_gaussianMixtureCriticalSet_of_subsingleton [Subsingleton κ] {w : κ → ℝ}
    (hw : ∀ k, 0 < w k) {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosDef) (hne : Nonempty κ) :
    (gaussianMixtureCriticalSet w m S).Finite := by
  obtain ⟨k₀⟩ := hne
  let u : Unique κ := uniqueOfSubsingleton k₀
  rw [gaussianMixtureCriticalSet_unique (hw default).ne' (hS default)]
  exact Set.finite_singleton _

/-- Fixed-point barycenter representation for critical points of an isotropic (scalar covariance
`σ k ^ 2 • 1`) positive-weight Gaussian mixture (Carreira-Perpiñán and Williams, 2003). -/
theorem eq_centerMass_of_mem_gaussianMixtureCriticalSet_scalar [Nonempty κ] {w σ : κ → ℝ}
    (hw : ∀ k, 0 < w k) (hσ : ∀ k, 0 < σ k) {m : κ → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι}
    (hx : x ∈ gaussianMixtureCriticalSet w m (fun k ↦ (σ k ^ 2) • (1 : Matrix ι ι ℝ))) :
    x = Finset.univ.centerMass
      (fun k ↦ w k * (σ k ^ 2)⁻¹ *
        multivariateGaussianPDFReal (m k) ((σ k ^ 2) • (1 : Matrix ι ι ℝ)) x) m := by
  let S : κ → Matrix ι ι ℝ := fun k ↦ (σ k ^ 2) • (1 : Matrix ι ι ℝ)
  have hS : ∀ k, (S k).PosDef := fun k ↦ Matrix.PosDef.one.smul (sq_pos_of_pos (hσ k))
  have hS_inv : ∀ k, (S k)⁻¹ = (σ k ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := fun k ↦ by
    apply Matrix.inv_eq_right_inv
    have hnz : σ k ^ 2 ≠ 0 := pow_ne_zero 2 (hσ k).ne'
    simp [S, smul_smul, inv_mul_cancel₀ hnz]
  let α : κ → ℝ := fun k ↦ w k * (σ k ^ 2)⁻¹ * multivariateGaussianPDFReal (m k) (S k) x
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by
    have hpdf : 0 < multivariateGaussianPDFReal (m k) (S k) x :=
      multivariateGaussianPDFReal_pos (hS k).det_pos (m k) x
    have hσ2 : 0 < (σ k ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hσ k))
    exact mul_pos (mul_pos (hw k) hσ2) hpdf
  have hsum_zero : ∑ k, (w k * multivariateGaussianPDFReal (m k) (S k) x) •
      (S k)⁻¹.toEuclideanLin (x - m k) = 0 :=
    (mem_gaussianMixtureCriticalSet_iff_sum_eq_zero hS).mp hx
  have hterm : ∀ k, (w k * multivariateGaussianPDFReal (m k) (S k) x) •
      (S k)⁻¹.toEuclideanLin (x - m k) = α k • x - α k • m k := fun k ↦ by
    rw [hS_inv k, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      smul_smul, smul_sub]
    have hmul : w k * multivariateGaussianPDFReal (m k) (S k) x * (σ k ^ 2)⁻¹ = α k := by
      dsimp only [α]
      ring
    rw [hmul]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul] at hsum_zero
  have hsum_eq : (∑ k, α k) • x = ∑ k, α k • m k := sub_eq_zero.mp hsum_zero
  have hsum_pos : 0 < ∑ k, α k := Finset.sum_pos (fun k _ ↦ hα_pos k) Finset.univ_nonempty
  rw [Finset.centerMass, ← hsum_eq, inv_smul_smul₀ hsum_pos.ne']

/-- Isotropic convex-hull confinement (Carreira-Perpiñán and Williams, 2003): every critical point
of a nonempty positive-weight Gaussian mixture with scalar covariances `(σ k ^ 2) • 1` (`σ k > 0`)
lies in the convex hull of the component means `Set.range m`. -/
theorem gaussianMixtureCriticalSet_subset_convexHull_of_scalar [Nonempty κ] {w σ : κ → ℝ}
    (hw : ∀ k, 0 < w k) (hσ : ∀ k, 0 < σ k) (m : κ → EuclideanSpace ℝ ι) :
    gaussianMixtureCriticalSet w m (fun k ↦ (σ k ^ 2) • (1 : Matrix ι ι ℝ)) ⊆
      convexHull ℝ (Set.range m) := by
  intro x hx
  let S : κ → Matrix ι ι ℝ := fun k ↦ (σ k ^ 2) • (1 : Matrix ι ι ℝ)
  have hS : ∀ k, (S k).PosDef := fun k ↦ Matrix.PosDef.one.smul (sq_pos_of_pos (hσ k))
  let α : κ → ℝ := fun k ↦ w k * (σ k ^ 2)⁻¹ * multivariateGaussianPDFReal (m k) (S k) x
  have hα_pos : ∀ k, 0 < α k := fun k ↦
    mul_pos (mul_pos (hw k) (inv_pos.mpr (sq_pos_of_pos (hσ k))))
      (multivariateGaussianPDFReal_pos (hS k).det_pos (m k) x)
  have hsum_pos : 0 < ∑ k, α k := Finset.sum_pos (fun k _ ↦ hα_pos k) Finset.univ_nonempty
  rw [eq_centerMass_of_mem_gaussianMixtureCriticalSet_scalar hw hσ hx]
  exact Finset.univ.centerMass_mem_convexHull (fun k _ ↦ (hα_pos k).le) hsum_pos
    (fun k _ ↦ Set.mem_range_self k)

/-! ### Sharpness of nonemptiness, weight positivity, nondegeneracy, and distinctness -/

/-- Whenever `weightedGaussianMixtureReal w m S = 0`, every point of `EuclideanSpace ℝ ι` is a
critical point. -/
theorem gaussianMixtureCriticalSet_eq_univ_of_eq_zero {w : κ → ℝ}
    {m : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (h : weightedGaussianMixtureReal w m S = 0) :
    gaussianMixtureCriticalSet w m S = Set.univ := by
  ext x
  simp [h]

omit [Fintype ι] [DecidableEq ι] in
private lemma infinite_univ_euclideanSpace [Nonempty ι] :
    (Set.univ : Set (EuclideanSpace ℝ ι)).Infinite := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hinj : Function.Injective (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : ι ↦ t)) := fun a b hab ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i₀) hab
  have : Infinite (EuclideanSpace ℝ ι) := Infinite.of_injective _ hinj
  exact Set.infinite_univ

/-- Sharpness of `[Nonempty κ]`: in dimension `|ι| ≥ 1`, an empty mixture has infinitely many
critical points. -/
theorem infinite_gaussianMixtureCriticalSet_of_isEmpty [IsEmpty κ] [Nonempty ι] (w : κ → ℝ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    (gaussianMixtureCriticalSet w m S).Infinite := by
  rw [gaussianMixtureCriticalSet_eq_univ_of_eq_zero (weightedGaussianMixtureReal_of_isEmpty w m S)]
  exact infinite_univ_euclideanSpace

/-- Sharpness of positive weights: in dimension `|ι| ≥ 1`, identically zero weights produce
`gaussianMixtureCriticalSet = Set.univ`, which is infinite. -/
theorem infinite_gaussianMixtureCriticalSet_zero_weights [Nonempty ι]
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) :
    (gaussianMixtureCriticalSet (0 : κ → ℝ) m S).Infinite := by
  rw [gaussianMixtureCriticalSet_eq_univ_of_eq_zero (weightedGaussianMixtureReal_zero_weights m S)]
  exact infinite_univ_euclideanSpace

/-- Sharpness of covariance positive definiteness: in dimension `|ι| ≥ 1`, singular zero covariance
matrices make `weightedGaussianMixtureReal` vanish identically, giving infinitely many critical
points even for strictly positive weights. -/
theorem infinite_gaussianMixtureCriticalSet_zero_cov [Nonempty ι] (w : κ → ℝ)
    (m : κ → EuclideanSpace ℝ ι) :
    (gaussianMixtureCriticalSet w m (fun _ ↦ (0 : Matrix ι ι ℝ))).Infinite := by
  have hzero : weightedGaussianMixtureReal w m (fun _ ↦ (0 : Matrix ι ι ℝ)) = 0 := by
    ext x
    have hpdf : ∀ k, multivariateGaussianPDFReal (m k) (0 : Matrix ι ι ℝ) x = 0 := fun k ↦ by
      rw [congrFun (multivariateGaussianPDFReal_def (m k) (0 : Matrix ι ι ℝ)) x]
      have hdet : (0 : Matrix ι ι ℝ).det = 0 := Matrix.det_zero
      have hrpow : (0 : ℝ) ^ (-(1 : ℝ) / 2) = 0 := Real.zero_rpow (by norm_num)
      rw [hdet, hrpow]
      ring
    simp [weightedGaussianMixtureReal_apply, hpdf]
  rw [gaussianMixtureCriticalSet_eq_univ_of_eq_zero hzero]
  exact infinite_univ_euclideanSpace

/-- Sharpness of component distinctness / weight positivity for signed mixtures: in dimension
`|ι| ≥ 1`, a two-component mixture on `Bool` with weights `1` and `-1` and identical parameters
`(μ, C)` cancels identically and has infinitely many critical points even when `C.PosDef`. -/
theorem infinite_gaussianMixtureCriticalSet_signed_cancel [Nonempty ι]
    (μ : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    (gaussianMixtureCriticalSet (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      (fun _ ↦ μ) (fun _ ↦ C)).Infinite := by
  have hzero : weightedGaussianMixtureReal (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      (fun _ ↦ μ) (fun _ ↦ C) = 0 := by
    ext x
    simp [weightedGaussianMixtureReal_apply]
  rw [gaussianMixtureCriticalSet_eq_univ_of_eq_zero hzero]
  exact infinite_univ_euclideanSpace

end PaperLib.Statistics.Multivariate
