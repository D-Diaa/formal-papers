module

public import PaperLib.Geometry.Euclidean.LineEnvelope.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Classification of Envelopes: Representation, Existence, Uniqueness, and Non-Singular Families

This module develops the full classification theory for envelopes of smooth planar affine line
families $\{L_{(\theta(t), a(t))}\}_{t \in \mathbb{R}}$ in
`EuclideanSpace ℝ (Fin 2)` on top of `PaperLib.Geometry.Euclidean.LineEnvelope.Basic`,
formalized under standard Lean axioms:

- **Canonical creator extraction and Representation Theorem**: for any curve
  $f \colon \mathbb{R} \to \mathbb{R}^2$, `PaperLib.EuclideanGeometry.canonicalCreator` extracts
  its tangential frame coefficient $b(t) = \langle f(t), e'(\theta(t)) \rangle$. When `f` is an
  envelope of $(\theta, a)$, substituting `canonicalCreator θ f` into `envelopeParam` recovers `f`
  (`PaperLib.EuclideanGeometry.envelopeParam_canonicalCreator`) and yields a creator
  (`PaperLib.EuclideanGeometry.isLineFamilyCreator_canonicalCreator`), giving the representation
  equivalence
  `PaperLib.EuclideanGeometry.isLineFamilyEnvelope_iff_exists_isLineFamilyCreator`, its
  creative-family and unique-creator forms, and the explicit bijection
  `PaperLib.EuclideanGeometry.creatorEnvelopeEquiv`.
- **Existence Theorem**: a smooth planar line family $(\theta, a)$ admits a smooth envelope if and
  only if it is creative
  (`PaperLib.EuclideanGeometry.exists_isLineFamilyEnvelope_iff_isCreative`).
- **Uniqueness Theorem**: for a creative smooth planar line family $(\theta, a)$, uniqueness of
  the smooth envelope holds if and only if the regular locus
  $\{t \in \mathbb{R} \mid \theta'(t) \ne 0\}$ (equivalently
  $\{t \in \mathbb{R} \mid \mathrm{IsRegularGaussPoint}\,(\nu)\,t\}$) is dense in $\mathbb{R}$
  (`PaperLib.EuclideanGeometry.existsUnique_isLineFamilyEnvelope_iff_dense_deriv_ne_zero`,
  `PaperLib.EuclideanGeometry.existsUnique_isLineFamilyEnvelope_iff_dense_regular`).
- **Non-singular Gauss map corollaries**: when `lineGaussMap θ` is non-singular ($\theta'(t) \ne 0$
  everywhere), `fun t ↦ deriv a t / deriv θ t` is a smooth creator
  (`PaperLib.EuclideanGeometry.contDiff_div_of_ne_zero`,
  `PaperLib.EuclideanGeometry.isLineFamilyCreator_div_of_nonSingular`), so $(\theta, a)$ is
  creative and admits a unique smooth envelope
  (`PaperLib.EuclideanGeometry.existsUnique_isLineFamilyEnvelope_of_nonSingular`,
  `PaperLib.EuclideanGeometry.eq_envelopeParam_div_of_nonSingular`).
- **Hedgehog / PlanarSupport bridge**: specializing to $\theta = \mathrm{id}$ bridges
  `PaperLib.EuclideanGeometry.envelopeParam` to `ConvexBody.planarSupportCurve` from
  `PaperLib.Geometry.Convex.PlanarSupport`
  (`PaperLib.EuclideanGeometry.isLineFamilyEnvelope_id_planarSupportCurve`,
  `PaperLib.EuclideanGeometry.existsUnique_isLineFamilyEnvelope_id`).
- **Classification non-vacuity and sharpness witnesses**: the constant line family
  $(\theta, a) = (0, 0)$ is creative with non-unique envelopes
  (`PaperLib.EuclideanGeometry.not_existsUnique_isLineFamilyEnvelope_zero_zero`), while the
  parabolic-angle family $(\theta(t), a(t)) = (t^2, 0)$ has a singular Gauss point at $t = 0$ yet
  a unique smooth envelope `0`
  (`PaperLib.EuclideanGeometry.existsUnique_isLineFamilyEnvelope_sq_zero`).

## Main definitions

* `PaperLib.EuclideanGeometry.canonicalCreator`: tangential frame coefficient
  $b(t) = \langle f(t), e'(\theta(t)) \rangle$ extracted from a planar curve $f$.
* `PaperLib.EuclideanGeometry.creatorEnvelopeEquiv`: explicit bijection between smooth creators of
  $(\theta, a)$ and smooth envelopes created by $(\theta, a)$.

## Main results

* `PaperLib.EuclideanGeometry.canonicalCreator_def`,
  `PaperLib.EuclideanGeometry.canonicalCreator_apply`,
  `PaperLib.EuclideanGeometry.canonicalCreator_envelopeParam`,
  `PaperLib.EuclideanGeometry.envelopeParam_injective`,
  `PaperLib.EuclideanGeometry.contDiff_canonicalCreator`,
  `PaperLib.EuclideanGeometry.envelopeParam_canonicalCreator`,
  `PaperLib.EuclideanGeometry.isLineFamilyCreator_canonicalCreator`,
  `PaperLib.EuclideanGeometry.isLineFamilyEnvelope_iff_exists_isLineFamilyCreator`,
  `PaperLib.EuclideanGeometry.isLineFamilyEnvelope_iff_existsUnique_isLineFamilyCreator`,
  `PaperLib.EuclideanGeometry.isLineFamilyEnvelope_iff_exists_isLineFamilyCreator_of_creative`,
  `PaperLib.EuclideanGeometry.creatorEnvelopeEquiv_apply`,
  `PaperLib.EuclideanGeometry.creatorEnvelopeEquiv_symm_apply`.
* `PaperLib.EuclideanGeometry.exists_isLineFamilyEnvelope_iff_isCreative`.
* `PaperLib.EuclideanGeometry.existsUnique_isLineFamilyEnvelope_iff_dense_deriv_ne_zero`,
  `PaperLib.EuclideanGeometry.existsUnique_isLineFamilyEnvelope_iff_dense_regular`.
* `PaperLib.EuclideanGeometry.contDiff_div_of_ne_zero`,
  `PaperLib.EuclideanGeometry.isLineFamilyCreator_div_of_nonSingular`,
  `PaperLib.EuclideanGeometry.isCreativeLineFamily_of_nonSingular`,
  `PaperLib.EuclideanGeometry.existsUnique_isLineFamilyEnvelope_of_nonSingular`,
  `PaperLib.EuclideanGeometry.eq_envelopeParam_div_of_nonSingular`.
* `PaperLib.EuclideanGeometry.envelopeParam_id_deriv_eq_planarSupportCurve`,
  `PaperLib.EuclideanGeometry.isLineFamilyEnvelope_id_planarSupportCurve`,
  `PaperLib.EuclideanGeometry.existsUnique_isLineFamilyEnvelope_id`,
  `PaperLib.EuclideanGeometry.periodic_planarSupportCurve_of_periodic`,
  `PaperLib.EuclideanGeometry.isPlanarSupportFun_of_contDiff_infty`.
* `PaperLib.EuclideanGeometry.isCreativeLineFamily_zero_zero`,
  `PaperLib.EuclideanGeometry.not_existsUnique_isLineFamilyEnvelope_zero_zero`,
  `PaperLib.EuclideanGeometry.isSingularGaussPoint_lineGaussMap_sq_zero`,
  `PaperLib.EuclideanGeometry.isCreativeLineFamily_sq_zero`,
  `PaperLib.EuclideanGeometry.existsUnique_isLineFamilyEnvelope_sq_zero`,
  `PaperLib.EuclideanGeometry.eq_zero_of_isLineFamilyEnvelope_sq_zero`.

## References

* V. I. Arnold, *Singularities of Caustics and Wave Fronts*, Springer Netherlands, 1990,
  `doi:10.1007/978-94-011-3330-2`.
* J. W. Bruce and P. J. Giblin, *Curves and Singularities*, Cambridge University Press, 1992,
  `doi:10.1017/cbo9781139172615`.
* T. Fukunaga and M. Takahashi, *Existence and uniqueness for Legendre curves*, Journal of
  Geometry 104 (2013), 297–307, `doi:10.1007/s00022-013-0162-6`.
* G. Ishikawa, *Singularities of frontals*, Advanced Studies in Pure Mathematics, Mathematical
  Society of Japan, 2018, 55–106, `doi:10.2969/aspm/07810055`.
* D. Pei, M. Takahashi, and H. Yu, *Envelopes of one-parameter families of framed curves in the
  Euclidean space*, Journal of Geometry 110 (2019), `doi:10.1007/s00022-019-0503-1`.
* R. Schneider, *Convex Bodies: The Brunn-Minkowski Theory*, Cambridge University Press, 2014,
  `doi:10.1017/cbo9781139003858`.
-/

public section

open Filter Set Topology
open scoped ContDiff InnerProductSpace

namespace PaperLib.EuclideanGeometry

/-! ### 1. Canonical creator extraction and Representation Theorem -/

/-- Canonical creator function extracted from a curve $f \colon \mathbb{R} \to \mathbb{R}^2$
relative to the direction angle $\theta \colon \mathbb{R} \to \mathbb{R}$:
$b(t) = \langle f(t), e'(\theta(t)) \rangle$. -/
noncomputable def canonicalCreator (θ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ⟪f t, ConvexBody.planarTangentVec (θ t)⟫_ℝ

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.canonicalCreator`. -/
theorem canonicalCreator_def (θ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) :
    canonicalCreator θ f = fun t ↦ ⟪f t, ConvexBody.planarTangentVec (θ t)⟫_ℝ := by rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.canonicalCreator`. -/
@[simp, grind =]
theorem canonicalCreator_apply (θ : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    canonicalCreator θ f t = ⟪f t, ConvexBody.planarTangentVec (θ t)⟫_ℝ := by rfl

/-- Extracting the canonical creator from `envelopeParam θ a b` recovers `b`. -/
@[simp, grind =]
theorem canonicalCreator_envelopeParam (θ a b : ℝ → ℝ) :
    canonicalCreator θ (envelopeParam θ a b) = b := by
  funext t
  rw [canonicalCreator_apply, inner_envelopeParam_planarTangentVec]

/-- The canonical parametrization `envelopeParam θ a` is injective in the creator argument. -/
theorem envelopeParam_injective (θ a : ℝ → ℝ) : Function.Injective (envelopeParam θ a) := by
  intro b₁ b₂ h
  simpa only [canonicalCreator_envelopeParam] using congrArg (canonicalCreator θ) h

/-- If `θ` and `f` are $C^n$, then `canonicalCreator θ f` is $C^n$. -/
theorem contDiff_canonicalCreator {n : WithTop ℕ∞} {θ : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : ContDiff ℝ n θ) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (canonicalCreator θ f) := by
  rw [canonicalCreator_def]
  exact hf.inner ℝ ((contDiff_planarTangentVec n).comp hθ)

/-- For any envelope `f` of `(θ, a)`, substituting `canonicalCreator θ f` into `envelopeParam`
recovers `f` identically. -/
theorem envelopeParam_canonicalCreator {θ a : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IsLineFamilyEnvelope θ a f) :
    envelopeParam θ a (canonicalCreator θ f) = f := by
  funext t
  rw [envelopeParam_apply, canonicalCreator_apply, ← hf.inner_lineGaussMap t, lineGaussMap_apply]
  exact (eq_inner_planarUnitVec_smul_add_planarTangentVec (θ t) (f t)).symm

/-- For a smooth line family `(θ, a)` and an envelope `f` of `(θ, a)`, `canonicalCreator θ f` is
a creator of `(θ, a)`. -/
theorem isLineFamilyCreator_canonicalCreator {θ a : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) (hf : IsLineFamilyEnvelope θ a f) :
    IsLineFamilyCreator θ a (canonicalCreator θ f) := by
  have hb_cd : ContDiff ℝ ∞ (canonicalCreator θ f) := contDiff_canonicalCreator hθ hf.contDiff
  have henv : IsLineFamilyEnvelope θ a (envelopeParam θ a (canonicalCreator θ f)) := by
    rw [envelopeParam_canonicalCreator hf]
    exact hf
  exact (isLineFamilyEnvelope_envelopeParam_iff hθ ha hb_cd).mp henv

/-- Representation Theorem for smooth envelopes: under $C^\infty$ hypotheses on `θ` and `a`,
`f` is an envelope of `(θ, a)` if and only if `f = envelopeParam θ a b` for some creator `b` of
`(θ, a)`. -/
theorem isLineFamilyEnvelope_iff_exists_isLineFamilyCreator {θ a : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) :
    IsLineFamilyEnvelope θ a f ↔ ∃ b, IsLineFamilyCreator θ a b ∧ f = envelopeParam θ a b := by
  constructor
  · intro hf
    exact ⟨canonicalCreator θ f, isLineFamilyCreator_canonicalCreator hθ ha hf,
      (envelopeParam_canonicalCreator hf).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact isLineFamilyEnvelope_envelopeParam hθ ha hb

/-- Unique-creator Representation Theorem: under $C^\infty$ hypotheses on `θ` and `a`, `f` is an
envelope of `(θ, a)` if and only if there exists a unique creator `b` of `(θ, a)` with
`f = envelopeParam θ a b`. -/
theorem isLineFamilyEnvelope_iff_existsUnique_isLineFamilyCreator {θ a : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) :
    IsLineFamilyEnvelope θ a f ↔
      ∃! b, IsLineFamilyCreator θ a b ∧ f = envelopeParam θ a b := by
  constructor
  · intro hf
    refine ⟨canonicalCreator θ f,
      ⟨isLineFamilyCreator_canonicalCreator hθ ha hf, (envelopeParam_canonicalCreator hf).symm⟩,
      fun b ⟨_, hfb⟩ ↦ ?_⟩
    rw [hfb, canonicalCreator_envelopeParam]
  · rintro ⟨b, ⟨hb, rfl⟩, -⟩
    exact isLineFamilyEnvelope_envelopeParam hθ ha hb

/-- Representation Theorem for a creative smooth planar line family `(θ, a)`: there exists at least
one envelope, and every curve `f` is an envelope of `(θ, a)` if and only if it is parametrized as
`envelopeParam θ a b` by a creator `b`. -/
theorem isLineFamilyEnvelope_iff_exists_isLineFamilyCreator_of_creative {θ a : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) (hc : IsCreativeLineFamily θ a) :
    (∃ f, IsLineFamilyEnvelope θ a f) ∧
      ∀ f, IsLineFamilyEnvelope θ a f ↔
        ∃ b, IsLineFamilyCreator θ a b ∧ f = envelopeParam θ a b := by
  refine ⟨?_, fun _ ↦ isLineFamilyEnvelope_iff_exists_isLineFamilyCreator hθ ha⟩
  rw [isCreativeLineFamily_def] at hc
  obtain ⟨b, hb⟩ := hc
  exact ⟨envelopeParam θ a b, isLineFamilyEnvelope_envelopeParam hθ ha hb⟩

/-- Explicit bijection between smooth creators of `(θ, a)` and smooth envelopes created by
`(θ, a)`, given forward by `envelopeParam θ a` and backward by `canonicalCreator θ`. -/
@[expose]
noncomputable def creatorEnvelopeEquiv {θ a : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) :
    {b : ℝ → ℝ // IsLineFamilyCreator θ a b} ≃
      {f : ℝ → EuclideanSpace ℝ (Fin 2) // IsLineFamilyEnvelope θ a f} where
  toFun b := ⟨envelopeParam θ a b.1, isLineFamilyEnvelope_envelopeParam hθ ha b.2⟩
  invFun f := ⟨canonicalCreator θ f.1, isLineFamilyCreator_canonicalCreator hθ ha f.2⟩
  left_inv b := Subtype.ext (canonicalCreator_envelopeParam θ a b.1)
  right_inv f := Subtype.ext (envelopeParam_canonicalCreator f.2)

/-- Forward evaluation of `PaperLib.EuclideanGeometry.creatorEnvelopeEquiv`. -/
@[simp]
theorem creatorEnvelopeEquiv_apply {θ a : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a)
    (b : {b : ℝ → ℝ // IsLineFamilyCreator θ a b}) :
    (creatorEnvelopeEquiv hθ ha b : ℝ → EuclideanSpace ℝ (Fin 2)) = envelopeParam θ a b.1 :=
  rfl

/-- Inverse evaluation of `PaperLib.EuclideanGeometry.creatorEnvelopeEquiv`. -/
@[simp]
theorem creatorEnvelopeEquiv_symm_apply {θ a : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a)
    (f : {f : ℝ → EuclideanSpace ℝ (Fin 2) // IsLineFamilyEnvelope θ a f}) :
    ((creatorEnvelopeEquiv hθ ha).symm f : ℝ → ℝ) = canonicalCreator θ f.1 :=
  rfl

/-! ### 2. Existence Theorem -/

/-- Existence Theorem for smooth envelopes: a smooth planar line family `(θ, a)` admits a smooth
envelope if and only if `(θ, a)` is creative. -/
theorem exists_isLineFamilyEnvelope_iff_isCreative {θ a : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) :
    (∃ f, IsLineFamilyEnvelope θ a f) ↔ IsCreativeLineFamily θ a := by
  constructor
  · rintro ⟨f, hf⟩
    exact (isLineFamilyCreator_canonicalCreator hθ ha hf).isCreativeLineFamily
  · intro hc
    rw [isCreativeLineFamily_def] at hc
    obtain ⟨b, hb⟩ := hc
    exact ⟨envelopeParam θ a b, isLineFamilyEnvelope_envelopeParam hθ ha hb⟩

/-! ### 3. Uniqueness Theorem -/

/-- Uniqueness Theorem for smooth envelopes (angle-derivative form): a creative smooth planar line
family `(θ, a)` creates a unique smooth envelope if and only if `{t : ℝ | deriv θ t ≠ 0}` is
dense in $\mathbb{R}$. -/
theorem existsUnique_isLineFamilyEnvelope_iff_dense_deriv_ne_zero {θ a : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) (hc : IsCreativeLineFamily θ a) :
    (∃! f, IsLineFamilyEnvelope θ a f) ↔ Dense {t : ℝ | deriv θ t ≠ 0} := by
  constructor
  · intro huniq
    by_contra hnot
    let S : Set ℝ := {t : ℝ | deriv θ t ≠ 0}
    have hcl_ne : closure S ≠ univ := fun hcl ↦ hnot (dense_iff_closure_eq.mpr hcl)
    obtain ⟨t₀, ht₀⟩ := nonempty_compl.mpr hcl_ne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl t₀ ht₀
    have hzero_ball : ∀ t ∈ Metric.ball t₀ r, deriv θ t = 0 := by
      intro t ht
      have hnot_cl : t ∉ closure S := hball ht
      have hnot_S : t ∉ S := fun htS ↦ hnot_cl (subset_closure htS)
      simpa only [S, mem_ofPred_eq, not_not] using hnot_S
    let ψ : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hψ_cd : ContDiff ℝ ∞ (ψ : ℝ → ℝ) := ψ.contDiff
    have hψ_at : ψ t₀ = 1 := ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
    have hψ_mul : ∀ t, ψ t * deriv θ t = 0 := by
      intro t
      by_cases ht : t ∈ Metric.ball t₀ r
      · rw [hzero_ball t ht, mul_zero]
      · have hnot_supp : t ∉ Function.support (ψ : ℝ → ℝ) := by
          rw [ψ.support_eq]
          exact ht
        rw [Function.notMem_support.mp hnot_supp, zero_mul]
    rw [isCreativeLineFamily_def] at hc
    obtain ⟨b, hb⟩ := hc
    let b' : ℝ → ℝ := fun t ↦ b t + ψ t
    have hb' : IsLineFamilyCreator θ a b' := by
      rw [isLineFamilyCreator_def]
      refine ⟨hb.contDiff.add hψ_cd, fun t ↦ ?_⟩
      dsimp [b']
      rw [add_mul, hψ_mul t, add_zero, hb.deriv_eq t]
    have hf₁ : IsLineFamilyEnvelope θ a (envelopeParam θ a b) :=
      isLineFamilyEnvelope_envelopeParam hθ ha hb
    have hf₂ : IsLineFamilyEnvelope θ a (envelopeParam θ a b') :=
      isLineFamilyEnvelope_envelopeParam hθ ha hb'
    have heq : envelopeParam θ a b = envelopeParam θ a b' := huniq.unique hf₁ hf₂
    have hb_eq : b t₀ = b' t₀ :=
      congrFun (envelopeParam_injective θ a heq) t₀
    have hcontra : (0 : ℝ) = 1 := by
      have h1 : b t₀ = b t₀ + ψ t₀ := hb_eq
      rw [hψ_at] at h1
      linarith
    exact zero_ne_one hcontra
  · intro hd
    rw [isCreativeLineFamily_def] at hc
    obtain ⟨b₀, hb₀⟩ := hc
    refine ⟨envelopeParam θ a b₀, isLineFamilyEnvelope_envelopeParam hθ ha hb₀, fun f hf ↦ ?_⟩
    have hcf := isLineFamilyCreator_canonicalCreator hθ ha hf
    have hbc_eq : canonicalCreator θ f = b₀ := by
      refine hcf.contDiff.continuous.ext_on hd hb₀.contDiff.continuous fun t ht ↦ ?_
      have hda : canonicalCreator θ f t * deriv θ t = b₀ t * deriv θ t := by
        rw [← hcf.deriv_eq t, ← hb₀.deriv_eq t]
      exact mul_right_cancel₀ ht hda
    rw [← envelopeParam_canonicalCreator hf, hbc_eq]

/-- Uniqueness Theorem for smooth envelopes (Gauss-regularity form): a creative smooth planar line
family `(θ, a)` creates a unique smooth envelope if and only if the regular points of
`lineGaussMap θ` are dense in $\mathbb{R}$. -/
theorem existsUnique_isLineFamilyEnvelope_iff_dense_regular {θ a : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a) (hc : IsCreativeLineFamily θ a) :
    (∃! f, IsLineFamilyEnvelope θ a f) ↔
      Dense {t : ℝ | IsRegularGaussPoint (lineGaussMap θ) t} := by
  have hθ_diff : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hset :
      {t : ℝ | IsRegularGaussPoint (lineGaussMap θ) t} = {t : ℝ | deriv θ t ≠ 0} := by
    ext t
    exact isRegularGaussPoint_lineGaussMap_iff (hθ_diff t)
  rw [hset]
  exact existsUnique_isLineFamilyEnvelope_iff_dense_deriv_ne_zero hθ ha hc

/-! ### 4. Non-singular Gauss map corollaries -/

/-- If `u, v : ℝ → ℝ` are $C^n$ and `v` is nowhere vanishing, then `fun t ↦ u t / v t` is $C^n$. -/
theorem contDiff_div_of_ne_zero {n : WithTop ℕ∞} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) (hv0 : ∀ t, v t ≠ 0) :
    ContDiff ℝ n (fun t ↦ u t / v t) :=
  hu.div hv hv0

/-- When `θ` and `a` are $C^\infty$ and `lineGaussMap θ` is non-singular,
`fun t ↦ deriv a t / deriv θ t` is a creator for `(θ, a)`. -/
theorem isLineFamilyCreator_div_of_nonSingular {θ a : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a)
    (hns : IsNonSingularGaussMap (lineGaussMap θ)) :
    IsLineFamilyCreator θ a (fun t ↦ deriv a t / deriv θ t) := by
  have hdθ_ne : ∀ t, deriv θ t ≠ 0 :=
    (isNonSingularGaussMap_lineGaussMap_iff (hθ.differentiable (by simp))).mp hns
  have hdθ_cd : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.mp hθ).2
  have hda_cd : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.mp ha).2
  rw [isLineFamilyCreator_def]
  refine ⟨contDiff_div_of_ne_zero hda_cd hdθ_cd hdθ_ne, fun t ↦ ?_⟩
  exact (div_mul_cancel₀ (deriv a t) (hdθ_ne t)).symm

/-- Every smooth planar line family with a non-singular Gauss map is creative. -/
theorem isCreativeLineFamily_of_nonSingular {θ a : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a)
    (hns : IsNonSingularGaussMap (lineGaussMap θ)) :
    IsCreativeLineFamily θ a :=
  (isLineFamilyCreator_div_of_nonSingular hθ ha hns).isCreativeLineFamily

/-- Every smooth planar line family with a non-singular Gauss map creates a unique smooth
envelope. -/
theorem existsUnique_isLineFamilyEnvelope_of_nonSingular {θ a : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a)
    (hns : IsNonSingularGaussMap (lineGaussMap θ)) :
    ∃! f, IsLineFamilyEnvelope θ a f := by
  have hc := isCreativeLineFamily_of_nonSingular hθ ha hns
  rw [existsUnique_isLineFamilyEnvelope_iff_dense_regular hθ ha hc]
  have huniv : {t : ℝ | IsRegularGaussPoint (lineGaussMap θ) t} = univ := by
    ext t
    exact iff_of_true ((isNonSingularGaussMap_def _).mp hns t) trivial
  rw [huniv]
  exact dense_univ

/-- For a smooth planar line family with a non-singular Gauss map, every envelope equals
`envelopeParam θ a (fun t ↦ deriv a t / deriv θ t)`. -/
theorem eq_envelopeParam_div_of_nonSingular {θ a : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hθ : ContDiff ℝ ∞ θ) (ha : ContDiff ℝ ∞ a)
    (hns : IsNonSingularGaussMap (lineGaussMap θ)) (hf : IsLineFamilyEnvelope θ a f) :
    f = envelopeParam θ a (fun t ↦ deriv a t / deriv θ t) := by
  have huniq := existsUnique_isLineFamilyEnvelope_of_nonSingular hθ ha hns
  have henv := isLineFamilyEnvelope_envelopeParam hθ ha
    (isLineFamilyCreator_div_of_nonSingular hθ ha hns)
  exact huniq.unique hf henv

/-! ### 5. Hedgehog and PlanarSupport bridge -/

/-- For $\theta = \mathrm{id}$ and creator $b = a'$, the canonical envelope parametrization
`envelopeParam id a (deriv a)` coincides identically with `ConvexBody.planarSupportCurve a`. -/
theorem envelopeParam_id_deriv_eq_planarSupportCurve (a : ℝ → ℝ) :
    envelopeParam id a (deriv a) = ConvexBody.planarSupportCurve a := by
  funext t
  rw [envelopeParam_apply, ConvexBody.planarSupportCurve_def, id_eq]

/-- For any $C^\infty$ function $a \colon \mathbb{R} \to \mathbb{R}$, the planar support curve
`ConvexBody.planarSupportCurve a` is a smooth envelope of the line family `(id, a)`. -/
theorem isLineFamilyEnvelope_id_planarSupportCurve {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    IsLineFamilyEnvelope id a (ConvexBody.planarSupportCurve a) := by
  rw [← envelopeParam_id_deriv_eq_planarSupportCurve a]
  have hb : IsLineFamilyCreator id a (deriv a) := by
    rw [isLineFamilyCreator_def]
    exact ⟨(contDiff_infty_iff_deriv.mp ha).2, fun t ↦ by rw [deriv_id, mul_one]⟩
  exact isLineFamilyEnvelope_envelopeParam contDiff_id ha hb

/-- For any $C^\infty$ function $a \colon \mathbb{R} \to \mathbb{R}$, the line family `(id, a)`
creates a unique smooth envelope, namely `ConvexBody.planarSupportCurve a`. -/
theorem existsUnique_isLineFamilyEnvelope_id {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    (∃! f, IsLineFamilyEnvelope id a f) ∧
      (∀ f, IsLineFamilyEnvelope id a f → f = ConvexBody.planarSupportCurve a) := by
  have huniq := existsUnique_isLineFamilyEnvelope_of_nonSingular contDiff_id ha
    isNonSingularGaussMap_lineGaussMap_id
  exact ⟨huniq, fun f hf ↦ huniq.unique hf (isLineFamilyEnvelope_id_planarSupportCurve ha)⟩

/-- If $a \colon \mathbb{R} \to \mathbb{R}$ is $2\pi$-periodic, then its planar support curve
`ConvexBody.planarSupportCurve a` is $2\pi$-periodic. -/
theorem periodic_planarSupportCurve_of_periodic {a : ℝ → ℝ}
    (hper : Function.Periodic a (2 * Real.pi)) :
    Function.Periodic (ConvexBody.planarSupportCurve a) (2 * Real.pi) := by
  intro θ
  have hda : deriv a (θ + 2 * Real.pi) = deriv a θ := by
    have hfun : (fun t ↦ a (t + 2 * Real.pi)) = a := funext hper
    have hshift : deriv (fun t ↦ a (t + 2 * Real.pi)) θ = deriv a (θ + 2 * Real.pi) := by
      simpa only using deriv_comp_add_const a (2 * Real.pi) θ
    rw [← hshift, hfun]
  rw [ConvexBody.planarSupportCurve_def, ConvexBody.planarSupportCurve_def,
    hper θ, hda, ConvexBody.planarUnitVec_add_two_pi, ConvexBody.planarTangentVec_add_two_pi]

/-- A $C^\infty$, $2\pi$-periodic function `a` satisfying `0 < a θ` and
`0 < deriv (deriv a) θ + a θ` everywhere is a strictly positive $C^2$ planar support function
(`ConvexBody.IsPlanarSupportFun`). -/
theorem isPlanarSupportFun_of_contDiff_infty {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hpos : ∀ θ, 0 < a θ) (hper : Function.Periodic a (2 * Real.pi))
    (hcurv : ∀ θ, 0 < deriv (deriv a) θ + a θ) :
    ConvexBody.IsPlanarSupportFun a := by
  rw [ConvexBody.isPlanarSupportFun_def]
  exact ⟨hpos, hper, ha.of_le (by simp), hcurv⟩

/-! ### 6. Classification non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: the constant line family $(\theta, a) = (0, 0)$ is creative (for instance
with creator $b \equiv 0$). -/
theorem isCreativeLineFamily_zero_zero :
    IsCreativeLineFamily (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [isCreativeLineFamily_def]
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [isLineFamilyCreator_def]
  exact ⟨contDiff_const, fun t ↦ by simp⟩

/-- Sharpness witness: the constant line family $(\theta, a) = (0, 0)$ is creative yet fails to
create a unique smooth envelope because its regular locus is empty. -/
theorem not_existsUnique_isLineFamilyEnvelope_zero_zero :
    ¬ ∃! f, IsLineFamilyEnvelope (fun _ ↦ 0) (fun _ ↦ 0) f := by
  rw [existsUnique_isLineFamilyEnvelope_iff_dense_deriv_ne_zero
    contDiff_const contDiff_const isCreativeLineFamily_zero_zero]
  intro hd
  have hempty : {t : ℝ | deriv (fun _ : ℝ ↦ (0 : ℝ)) t ≠ 0} = ∅ := by
    ext t
    simp
  rw [hempty] at hd
  have huniv : closure (∅ : Set ℝ) = univ := hd.closure_eq
  rw [closure_empty] at huniv
  exact Set.empty_ne_univ huniv

/-- Sharpness witness: $t = 0$ is a singular point of the parabolic-angle Gauss map
`lineGaussMap (fun t ↦ t ^ 2)`. -/
theorem isSingularGaussPoint_lineGaussMap_sq_zero :
    IsSingularGaussPoint (lineGaussMap (fun t : ℝ ↦ t ^ 2)) 0 := by
  rw [isSingularGaussPoint_lineGaussMap_iff ((differentiable_pow 2) 0)]
  have h0 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 0
  simp [h0.deriv]

/-- Non-vacuity witness: the parabolic-angle family $(\theta(t), a(t)) = (t^2, 0)$ is creative. -/
theorem isCreativeLineFamily_sq_zero :
    IsCreativeLineFamily (fun t : ℝ ↦ t ^ 2) (fun _ ↦ 0) := by
  rw [isCreativeLineFamily_def]
  refine ⟨fun _ ↦ 0, ?_⟩
  rw [isLineFamilyCreator_def]
  exact ⟨contDiff_const, fun t ↦ by simp⟩

/-- Sharpness witness: the parabolic-angle family $(\theta(t), a(t)) = (t^2, 0)$ has a singular
point at $t = 0$ yet creates a unique smooth envelope because its regular locus
$\mathbb{R} \setminus \{0\}$ is dense in $\mathbb{R}$. -/
theorem existsUnique_isLineFamilyEnvelope_sq_zero :
    ∃! f, IsLineFamilyEnvelope (fun t : ℝ ↦ t ^ 2) (fun _ ↦ 0) f := by
  have hθ : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 2) := contDiff_id.pow 2
  rw [existsUnique_isLineFamilyEnvelope_iff_dense_deriv_ne_zero
    hθ contDiff_const isCreativeLineFamily_sq_zero]
  have hset : {t : ℝ | deriv (fun s : ℝ ↦ s ^ 2) t ≠ 0} = ({0} : Set ℝ)ᶜ := by
    ext t
    have ht : deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := by
      simp [(hasDerivAt_pow 2 t).deriv]
    rw [mem_ofPred_eq, ht, mem_compl_iff, mem_singleton_iff]
    constructor
    · intro h2t ht0
      apply h2t
      rw [ht0, mul_zero]
    · intro ht0 h2t
      exact ht0 (mul_eq_zero.mp h2t |>.resolve_left (by norm_num))
  rw [hset]
  exact dense_compl_singleton (0 : ℝ)

/-- For the parabolic-angle family $(\theta(t), a(t)) = (t^2, 0)$, the unique smooth envelope is
identically `0`. -/
theorem eq_zero_of_isLineFamilyEnvelope_sq_zero {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hf : IsLineFamilyEnvelope (fun t : ℝ ↦ t ^ 2) (fun _ ↦ 0) f) : f = 0 := by
  have h0 : IsLineFamilyEnvelope (fun t : ℝ ↦ t ^ 2) (fun _ ↦ 0) 0 := by
    have hθ : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 2) := contDiff_id.pow 2
    have hb : IsLineFamilyCreator (fun t : ℝ ↦ t ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) := by
      rw [isLineFamilyCreator_def]
      exact ⟨contDiff_const, fun t ↦ by simp⟩
    have henv := isLineFamilyEnvelope_envelopeParam hθ contDiff_const hb
    have hz : envelopeParam (fun t : ℝ ↦ t ^ 2) (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
      funext t
      rw [envelopeParam_apply, zero_smul, zero_smul, add_zero]
      rfl
    rwa [hz] at henv
  exact existsUnique_isLineFamilyEnvelope_sq_zero.unique hf h0

end PaperLib.EuclideanGeometry
