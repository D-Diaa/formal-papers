module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarHodgeStar

import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Pointwise and Global `L²` Hermitian Inner Products on Twisted Forms

Constructs the pointwise Hermitian pairing `bundlePointwiseInner` and the global `L²` Hermitian
inner product `bundleL2Inner` on smooth `L`-valued `(p, q)`-forms over a Kähler manifold `(M, σ)`
equipped with a Hermitian holomorphic line bundle `(L, h)`. Proves smoothness of the pointwise
inner product, Hermitian sesquilinearity, nonnegativity, and definiteness
(`bundleL2Inner_self_eq_zero_iff`) on compact positive-dimensional Kähler manifolds.

## Main declarations

* `AlgebraicGeometry.Kollar.kahlerPointwiseInner_congr_left`,
  `AlgebraicGeometry.Kollar.kahlerPointwiseInner_congr_right`: pointwise locality of
  `kahlerPointwiseInner`.
* `AlgebraicGeometry.Kollar.kahlerVolumeForm_restrict`: compatibility of the Kähler volume form
  with restriction to open submanifolds.
* `AlgebraicGeometry.Kollar.bundlePointwiseInner`: pointwise Hermitian inner product `⟨α, β⟩_{L, x}`
  (conjugate-linear in `α`, `ℂ`-linear in `β`), with smoothness `contMDiff_bundlePointwiseInner`.
* `AlgebraicGeometry.Kollar.bundleL2Inner`: global `L²` Hermitian inner product
  `∫_M ⟨α, β⟩_L · vol_σ`, with Hermitian symmetry, sesquilinearity, nonnegativity, and
  definiteness `bundleL2Inner_self_eq_zero_iff`.
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexInner (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-- Negation on smooth bundle-valued Dolbeault forms. -/
instance (priority := high) instNegBundleDolbeaultForm {d : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
    {L : HolomorphicLineBundle (Fin d → ℂ) M} {W : Opens M} {p q : ℕ} :
    Neg (BundleDolbeaultForm L W p q) :=
  (bundleDolbeaultForms L W p q).addCommGroup.toNeg

/-- Complex scalar multiplication on smooth bundle-valued Dolbeault forms. -/
instance (priority := high) instSMulComplexBundleDolbeaultForm {d : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
    {L : HolomorphicLineBundle (Fin d → ℂ) M} {W : Opens M} {p q : ℕ} :
    SMul ℂ (BundleDolbeaultForm L W p q) :=
  (bundleDolbeaultForms L W p q).module.toSMul

private lemma finrank_real_fin_complex (d : ℕ) : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
  rw [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-! ### Pointwise locality, smoothness, and volume-form helpers -/

section MetricHelpers

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ N]

private lemma kahler_inner_eq {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N} (hσ : σ.IsKahler (Fin d → ℂ))
    (x : N) (u v : TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)) :
    inner ℝ u v = (σ.1 x ![u, fun a ↦ Complex.I * v a] : ℝ) := by
  have hmf : ∀ w : TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x),
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (WithMetric.ofWithMetric : WithMetric hσ.toContMDiffRiemannianMetric → N)
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) w : Fin d → ℂ) = w :=
    fun w ↦ congrArg (fun L : TangentSpace 𝓘(ℝ, Fin d → ℂ) _ →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) _ ↦
      (L w : Fin d → ℂ)) (WithMetric.mfderiv_ofWithMetric (g := hσ.toContMDiffRiemannianMetric) _)
  rw [WithMetric.inner_def, hσ.toContMDiffRiemannianMetric_inner, SmoothBundleForm.eval₂_apply,
    hmf u, hmf v]
  let u' : TangentSpace 𝓘(ℝ, Fin d → ℂ) x := (u : Fin d → ℂ)
  let v' : TangentSpace 𝓘(ℝ, Fin d → ℂ) x := (v : Fin d → ℂ)
  have hJv : (ofComplexManifold (Fin d → ℂ) N).toEndomorphism x v' =
      ((fun a ↦ Complex.I * v a : Fin d → ℂ) : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) := by
    rw [toEndomorphism_ofComplexManifold]; rfl
  change (σ.1 x ![u', (ofComplexManifold (Fin d → ℂ) N).toEndomorphism x v'] : ℝ) = _
  rw [hJv]

private lemma orientationAt_kahlerOrientation_eq (x : N) :
    (kahlerOrientation (d := d) (M := N)).orientationAt x =
      _root_.Orientation.reindex ℝ (Fin d → ℂ)
        (finCongr (congrArg (2 * ·) (Module.finrank_fin_fun ℂ)))
        (complexOrientation (Fin d → ℂ)) := by
  change ((complexManifoldOrientation (Fin d → ℂ) N).reindex _).orientationAt x = _
  rw [Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]; rfl

private lemma kahlerPointwiseInner_eq_zero_of_apply_left_eq_zero
    {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N} (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ}
    {φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k} {x : N} (hφ : φ.1 x = 0) :
    kahlerPointwiseInner hσ φ ψ x = 0 := by
  have hφ0 := (kahlerPointwiseInner_self_eq_zero_iff hσ φ x).mpr hφ
  set z : ℂ := kahlerPointwiseInner hσ φ ψ x
  by_contra hz
  have hnsq : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  let r : ℝ := -((kahlerPointwiseInner hσ ψ ψ x).re + 1) / (2 * ‖z‖ ^ 2)
  let c : ℂ := (r : ℂ) * z
  have hnn := kahlerPointwiseInner_self_re_nonneg hσ (c • φ + ψ) x
  have hnorm : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hψφ : kahlerPointwiseInner hσ ψ φ x = conj z := by
    rw [← Complex.conj_conj (kahlerPointwiseInner hσ ψ φ x), kahlerPointwiseInner_conj_symm]
  have hexp : kahlerPointwiseInner hσ (c • φ + ψ) (c • φ + ψ) x =
      ((2 * r * ‖z‖ ^ 2 : ℝ) : ℂ) + kahlerPointwiseInner hσ ψ ψ x := by
    rw [kahlerPointwiseInner_add_left, kahlerPointwiseInner_add_right,
      kahlerPointwiseInner_add_right, kahlerPointwiseInner_smul_left,
      kahlerPointwiseInner_smul_left, kahlerPointwiseInner_smul_right,
      kahlerPointwiseInner_smul_right, hφ0, mul_zero, mul_zero, zero_add, hψφ, ← add_assoc]
    congr 1; change conj ((r : ℂ) * z) * z + (r : ℂ) * z * conj z = _
    rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (conj z), hnorm, mul_assoc, hnorm]
    push_cast; ring
  rw [hexp, Complex.add_re, Complex.ofReal_re] at hnn
  have hval : 2 * r * ‖z‖ ^ 2 + (kahlerPointwiseInner hσ ψ ψ x).re = -1 := by
    dsimp only [r]; have h2n : (2 * ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [h2n]; ring
  linarith

/-- Pointwise locality of `kahlerPointwiseInner` in the first argument: if `φ₁` and `φ₂` agree at
`x`, then `⟨φ₁, ψ⟩_x = ⟨φ₂, ψ⟩_x`. -/
theorem kahlerPointwiseInner_congr_left {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} {φ₁ φ₂ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k}
    {x : N} (hφ : φ₁.1 x = φ₂.1 x) :
    kahlerPointwiseInner hσ φ₁ ψ x = kahlerPointwiseInner hσ φ₂ ψ x := by
  have hsub : (φ₁ + (-1 : ℂ) • φ₂).1 x = 0 := by
    change φ₁.1 x + (-1 : ℂ) • φ₂.1 x = 0; rw [hφ, neg_one_smul, add_neg_cancel]
  have h0 := kahlerPointwiseInner_eq_zero_of_apply_left_eq_zero hσ (ψ := ψ) hsub
  rw [kahlerPointwiseInner_add_left, kahlerPointwiseInner_smul_left, map_neg, map_one,
    neg_one_mul] at h0
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h0)

/-- Pointwise locality of `kahlerPointwiseInner` in the second argument: if `ψ₁` and `ψ₂` agree at
`x`, then `⟨φ, ψ₁⟩_x = ⟨φ, ψ₂⟩_x`. -/
theorem kahlerPointwiseInner_congr_right {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k : ℕ} {φ ψ₁ ψ₂ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k}
    {x : N} (hψ : ψ₁.1 x = ψ₂.1 x) :
    kahlerPointwiseInner hσ φ ψ₁ x = kahlerPointwiseInner hσ φ ψ₂ x := by
  rw [← kahlerPointwiseInner_conj_symm hσ φ ψ₁ x, ← kahlerPointwiseInner_conj_symm hσ φ ψ₂ x,
    kahlerPointwiseInner_congr_left hσ hψ]

private lemma contMDiff_kahlerPointwiseInner {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) N}
    (hσ : σ.IsKahler (Fin d → ℂ)) {k l : ℕ} (hkl : k + l = 2 * d)
    (φ ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) N ℂ k) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : N ↦ kahlerPointwiseInner hσ φ ψ y) := by
  intro x₀
  let e := trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) x₀
  let b := Module.finBasisOfFinrankEq ℝ (Fin d → ℂ) (finrank_real_fin_complex d)
  let η := SmoothForm.wedgeWith mulℂ (conjForm φ) (complexHodgeStar hσ hkl ψ)
  let num : N → ℂ := fun y ↦ η.1 y (e.symmL ℝ y ∘ (b ∘ finCongr hkl))
  let den : N → ℝ := fun y ↦ (kahlerVolumeForm hσ).1 y (e.symmL ℝ y ∘ b)
  have hnum := isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp η.isSmoothForm x₀
    (b ∘ finCongr hkl)
  have hden := isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
    (kahlerVolumeForm hσ).isSmoothForm x₀ b
  have hden0 : den x₀ ≠ 0 := by
    have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    let L0 := (e.continuousLinearEquivAt ℝ x₀ hx₀).symm
    have hL0 := Bundle.Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) e hx₀
    let x₀g := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x₀
    let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace x₀g
    let vg : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x₀g := fun r ↦ e.symmL ℝ x₀ (b r)
    have hli : LinearIndependent ℝ vg := by
      have hli0 := b.linearIndependent.map' L0.toLinearEquiv.toLinearMap L0.toLinearEquiv.ker
      have hfun : (fun r ↦ L0.toLinearEquiv.toLinearMap (b r)) =
          fun r ↦ e.symmL ℝ x₀ (b r) := funext fun r ↦ congrFun hL0 (b r)
      have hli1 : LinearIndependent ℝ (fun r ↦ e.symmL ℝ x₀ (b r)) := by
        simpa only [Function.comp_def, hfun] using hli0
      let eg : TangentSpace 𝓘(ℝ, Fin d → ℂ) x₀ ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x₀g :=
        LinearEquiv.refl ℝ (Fin d → ℂ)
      exact hli1.map' eg.toLinearMap eg.ker
    dsimp only [den]; rw [kahlerVolumeForm_apply]
    change riemannianVolumeForm (kahlerWithMetricOrientation hσ) x₀g vg ≠ 0
    rw [riemannianVolumeForm_apply]
    exact _root_.Orientation.volumeForm_apply_ne_zero_iff.mpr hli
  have hev : (fun y : N ↦ kahlerPointwiseInner hσ φ ψ y) =ᶠ[𝓝 x₀] fun y ↦ (den y)⁻¹ • num y := by
    filter_upwards [hden.continuousAt.eventually_ne hden0] with y hy
    have hw := wedgeC_conjForm_complexHodgeStar hσ hkl φ ψ y (e.symmL ℝ y ∘ (b ∘ finCongr hkl))
    have hcomp : (e.symmL ℝ y ∘ (b ∘ finCongr hkl)) ∘ finCongr hkl.symm = e.symmL ℝ y ∘ b := by
      funext r; rfl
    rw [hcomp] at hw
    change kahlerPointwiseInner hσ φ ψ y = (den y)⁻¹ • num y
    rw [Complex.real_smul, Complex.ofReal_inv, show num y = _ from hw]
    change kahlerPointwiseInner hσ φ ψ y =
      (den y : ℂ)⁻¹ * (kahlerPointwiseInner hσ φ ψ y * (den y : ℂ))
    rw [mul_left_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hy), mul_one]
  exact ((hden.inv₀ hden0).smul hnum).congr_of_eventuallyEq hev

end MetricHelpers

section VolumeHelpers

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]

private lemma volumeForm_congr_isometry {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : ℕ} [Fact (Module.finrank ℝ V = n)]
    [Fact (Module.finrank ℝ W = n)] (e : V ≃ₗᵢ[ℝ] W) (oV : _root_.Orientation ℝ V (Fin n))
    (oW : _root_.Orientation ℝ W (Fin n))
    (hor : _root_.Orientation.map (Fin n) e.toLinearEquiv oV = oW)
    (w : Fin n → W) : oV.volumeForm (e.symm ∘ w) = oW.volumeForm w := by
  rw [← hor]; exact (oV.volumeForm_map e w).symm

private lemma kahler_norm_restrict_eq (U : Opens M) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : U) (u : Fin d → ℂ) :
    @norm (TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x.1)) _ u =
    @norm (TangentSpace 𝓘(ℝ, Fin d → ℂ)
      (WithMetric.toWithMetric (isKahler_restrict U hσ).toContMDiffRiemannianMetric x)) _ u := by
  let xU := WithMetric.toWithMetric (isKahler_restrict U hσ).toContMDiffRiemannianMetric x
  let xM := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x.1
  let uU : TangentSpace 𝓘(ℝ, Fin d → ℂ) xU := u
  let uM : TangentSpace 𝓘(ℝ, Fin d → ℂ) xM := u
  change ‖uM‖ = ‖uU‖
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  congr 1
  rw [kahler_inner_eq hσ x.1 uM uM, kahler_inner_eq (isKahler_restrict U hσ) x uU uU]
  change (σ.1 x.1 ![u, fun a ↦ Complex.I * u a] : ℝ) =
    ((SmoothForm.mpullback Subtype.val contMDiff_subtype_val σ).1 x
      ![u, fun a ↦ Complex.I * u a] : ℝ)
  rw [SmoothForm.coe_mpullback, mpullback_apply]
  simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply]
  rfl

/-- The Kähler volume form of the restriction to an open submanifold `U` agrees pointwise with
the ambient Kähler volume form. -/
theorem kahlerVolumeForm_restrict (U : Opens M) {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : U) (v : Fin (2 * d) → Fin d → ℂ) :
    (kahlerVolumeForm (isKahler_restrict U hσ)).1 x v = (kahlerVolumeForm hσ).1 x.1 v := by
  let xU := WithMetric.toWithMetric (isKahler_restrict U hσ).toContMDiffRiemannianMetric x
  let xM := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x.1
  let e : TangentSpace 𝓘(ℝ, Fin d → ℂ) xU ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) xM :=
    { toLinearEquiv := LinearEquiv.refl ℝ (Fin d → ℂ)
      norm_map' := fun u ↦ kahler_norm_restrict_eq U hσ x u }
  have hor : _root_.Orientation.map (Fin (2 * d)) e.toLinearEquiv
      ((kahlerWithMetricOrientation (isKahler_restrict U hσ)).orientationAt xU) =
      (kahlerWithMetricOrientation hσ).orientationAt xM := by
    rw [orientationAt_kahlerWithMetricOrientation, orientationAt_kahlerWithMetricOrientation,
      orientationAt_kahlerOrientation_eq, orientationAt_kahlerOrientation_eq]
    change _root_.Orientation.map (Fin (2 * d)) (LinearEquiv.refl ℝ (Fin d → ℂ)) _ = _
    rw [_root_.Orientation.map_refl, Equiv.refl_apply]
  let _ := (kahlerWithMetricOrientation (isKahler_restrict U hσ)).fact_finrank_tangentSpace xU
  let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xM
  let vU : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := v
  let vM : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x.1 := v
  change (kahlerVolumeForm (isKahler_restrict U hσ)).1 x vU = (kahlerVolumeForm hσ).1 x.1 vM
  rw [kahlerVolumeForm_apply, kahlerVolumeForm_apply]
  let vUg : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) xU := v
  let vMg : Fin (2 * d) → TangentSpace 𝓘(ℝ, Fin d → ℂ) xM := v
  change riemannianVolumeForm (kahlerWithMetricOrientation (isKahler_restrict U hσ)) xU vUg =
    riemannianVolumeForm (kahlerWithMetricOrientation hσ) xM vMg
  rw [riemannianVolumeForm_apply, riemannianVolumeForm_apply]
  exact volumeForm_congr_isometry e
    ((kahlerWithMetricOrientation (isKahler_restrict U hσ)).orientationAt xU)
    ((kahlerWithMetricOrientation hσ).orientationAt xM) hor vMg

private lemma kahlerVolumeForm_apply_pos {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M}
    (hσ : σ.IsKahler (Fin d → ℂ)) (x : M)
    (c : Module.Basis (Fin (2 * d)) ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
    (hc : c.orientation = (kahlerOrientation (d := d) (M := M)).orientationAt x) :
    0 < (kahlerVolumeForm hσ).1 x c := by
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xg
  let cg : Module.Basis (Fin (2 * d)) ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) xg) := c
  have hcg : cg.orientation = (kahlerWithMetricOrientation hσ).orientationAt xg :=
    hc.trans (orientationAt_kahlerWithMetricOrientation hσ xg).symm
  rw [kahlerVolumeForm_apply]
  change 0 < riemannianVolumeForm (kahlerWithMetricOrientation hσ) xg cg
  rw [riemannianVolumeForm_apply]
  exact _root_.Orientation.volumeForm_apply_pos_iff.mpr hcg

end VolumeHelpers

/-! ### 1. Pointwise Hermitian pairing on `BundleDolbeaultForm L ⊤ p q` -/

section PointwiseInner

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
  {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
  {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))

private lemma bundlePointwiseInner_compat {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q)
    {i j : L.ι} {x : M} (hi : x ∈ L.cover i) (hj : x ∈ L.cover j) :
    ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) *
        kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
          (α.localForm i).1 (β.localForm i).1 ⟨x, trivial, hi⟩ =
      ((h.weight j ⟨x, hj⟩ : ℝ) : ℂ) *
        kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover j) hσ)
          (α.localForm j).1 (β.localForm j).1 ⟨x, trivial, hj⟩ := by
  let O : Opens M := ⊤ ⊓ (L.cover i ⊓ L.cover j)
  have hOi : O ≤ ⊤ ⊓ L.cover i := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hOj : O ≤ ⊤ ⊓ L.cover j := fun _ hx ↦ ⟨hx.1, hx.2.2⟩
  let y : O := ⟨x, trivial, hi, hj⟩
  let c : ℂ := L.cocycle i j x
  have hαy : (SmoothForm.mpullback (Opens.inclusion hOi) (contMDiff_inclusion hOi)
      (α.localForm i).1).1 y = (c • SmoothForm.mpullback (Opens.inclusion hOj)
        (contMDiff_inclusion hOj) (α.localForm j).1).1 y := by
    ext v; let v' : Fin (p + q) → Fin d → ℂ := v
    change (restrictTypeForm hOi (α.localForm i)).1.1 y v' =
      c * (restrictTypeForm hOj (α.localForm j)).1.1 y v'
    rw [restrictTypeForm_apply, restrictTypeForm_apply]; exact α.compat i j x trivial hi hj v'
  have hβy : (SmoothForm.mpullback (Opens.inclusion hOi) (contMDiff_inclusion hOi)
      (β.localForm i).1).1 y = (c • SmoothForm.mpullback (Opens.inclusion hOj)
        (contMDiff_inclusion hOj) (β.localForm j).1).1 y := by
    ext v; let v' : Fin (p + q) → Fin d → ℂ := v
    change (restrictTypeForm hOi (β.localForm i)).1.1 y v' =
      c * (restrictTypeForm hOj (β.localForm j)).1.1 y v'
    rw [restrictTypeForm_apply, restrictTypeForm_apply]; exact β.compat i j x trivial hi hj v'
  have hk : kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
      (α.localForm i).1 (β.localForm i).1 ⟨x, trivial, hi⟩ = ((‖c‖ ^ 2 : ℝ) : ℂ) *
        kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover j) hσ)
          (α.localForm j).1 (β.localForm j).1 ⟨x, trivial, hj⟩ := by
    rw [← kahlerPointwiseInner_restrict hOi hσ (α.localForm i).1 (β.localForm i).1 y,
      kahlerPointwiseInner_congr_left _ hαy, kahlerPointwiseInner_congr_right _ hβy,
      kahlerPointwiseInner_smul_left, kahlerPointwiseInner_smul_right,
      kahlerPointwiseInner_restrict hOj hσ (α.localForm j).1 (β.localForm j).1 y, ← mul_assoc,
      mul_comm (conj c), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hk, ← mul_assoc, h.compat i j x hi hj, Complex.ofReal_mul, mul_comm ((‖c‖ ^ 2 : ℝ) : ℂ)]

/-- Pointwise Hermitian inner product `⟨α, β⟩_{L, x}` of smooth `L`-valued `(p, q)`-forms with
respect to a Hermitian line metric `h` and Kähler form `σ` (conjugate-linear in `α`, `ℂ`-linear in
`β`). -/
def bundlePointwiseInner {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q) (x : M) : ℂ :=
  let i := (L.exists_mem_cover x).choose
  let hi := (L.exists_mem_cover x).choose_spec
  ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) *
    kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
      (α.localForm i).1 (β.localForm i).1 ⟨x, trivial, hi⟩

/-- Local formula for `bundlePointwiseInner` in any trivializing open containing `x`. -/
theorem bundlePointwiseInner_eq_of_mem {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q)
    {i : L.ι} {x : M} (hi : x ∈ L.cover i) :
    bundlePointwiseInner h hσ α β x = ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) *
      kahlerPointwiseInner (isKahler_restrict (⊤ ⊓ L.cover i) hσ)
        (α.localForm i).1 (β.localForm i).1 ⟨x, trivial, hi⟩ :=
  bundlePointwiseInner_compat h hσ α β (L.exists_mem_cover x).choose_spec hi

/-- Hermitian symmetry of `bundlePointwiseInner`. -/
theorem bundlePointwiseInner_conj_symm {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q) (x : M) :
    conj (bundlePointwiseInner h hσ β α x) = bundlePointwiseInner h hσ α β x := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  rw [bundlePointwiseInner_eq_of_mem h hσ β α hi, bundlePointwiseInner_eq_of_mem h hσ α β hi,
    map_mul, Complex.conj_ofReal, kahlerPointwiseInner_conj_symm]

/-- Additivity of `bundlePointwiseInner` in the first argument. -/
theorem bundlePointwiseInner_add_left {p q : ℕ} (α₁ α₂ β : BundleDolbeaultForm L ⊤ p q) (x : M) :
    bundlePointwiseInner h hσ (α₁ + α₂) β x =
      bundlePointwiseInner h hσ α₁ β x + bundlePointwiseInner h hσ α₂ β x := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  rw [bundlePointwiseInner_eq_of_mem h hσ (α₁ + α₂) β hi,
    bundlePointwiseInner_eq_of_mem h hσ α₁ β hi, bundlePointwiseInner_eq_of_mem h hσ α₂ β hi]
  change ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) *
      kahlerPointwiseInner _ ((α₁.localForm i).1 + (α₂.localForm i).1) (β.localForm i).1 _ = _
  rw [kahlerPointwiseInner_add_left, mul_add]

/-- Additivity of `bundlePointwiseInner` in the second argument. -/
theorem bundlePointwiseInner_add_right {p q : ℕ} (α β₁ β₂ : BundleDolbeaultForm L ⊤ p q) (x : M) :
    bundlePointwiseInner h hσ α (β₁ + β₂) x =
      bundlePointwiseInner h hσ α β₁ x + bundlePointwiseInner h hσ α β₂ x := by
  rw [← bundlePointwiseInner_conj_symm h hσ α (β₁ + β₂) x, bundlePointwiseInner_add_left,
    map_add, bundlePointwiseInner_conj_symm, bundlePointwiseInner_conj_symm]

/-- Conjugate-linearity of `bundlePointwiseInner` in the first argument. -/
theorem bundlePointwiseInner_smul_left {p q : ℕ} (c : ℂ) (α β : BundleDolbeaultForm L ⊤ p q)
    (x : M) : bundlePointwiseInner h hσ (c • α) β x = conj c * bundlePointwiseInner h hσ α β x := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  rw [bundlePointwiseInner_eq_of_mem h hσ (c • α) β hi,
    bundlePointwiseInner_eq_of_mem h hσ α β hi]
  change ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) *
      kahlerPointwiseInner _ (c • (α.localForm i).1) (β.localForm i).1 _ = _
  rw [kahlerPointwiseInner_smul_left, mul_left_comm]

/-- Complex linearity of `bundlePointwiseInner` in the second argument. -/
theorem bundlePointwiseInner_smul_right {p q : ℕ} (c : ℂ) (α β : BundleDolbeaultForm L ⊤ p q)
    (x : M) : bundlePointwiseInner h hσ α (c • β) x = c * bundlePointwiseInner h hσ α β x := by
  rw [← bundlePointwiseInner_conj_symm h hσ α (c • β) x, bundlePointwiseInner_smul_left,
    map_mul, Complex.conj_conj, bundlePointwiseInner_conj_symm]

/-- `bundlePointwiseInner` vanishes when the first argument is zero. -/
@[simp] theorem bundlePointwiseInner_zero_left {p q : ℕ} (β : BundleDolbeaultForm L ⊤ p q)
    (x : M) : bundlePointwiseInner h hσ 0 β x = 0 := by
  simpa only [zero_smul, map_zero, zero_mul] using
    bundlePointwiseInner_smul_left h hσ 0 (0 : BundleDolbeaultForm L ⊤ p q) β x

/-- `bundlePointwiseInner` vanishes when the second argument is zero. -/
@[simp] theorem bundlePointwiseInner_zero_right {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q)
    (x : M) : bundlePointwiseInner h hσ α 0 x = 0 := by
  rw [← bundlePointwiseInner_conj_symm, bundlePointwiseInner_zero_left, map_zero]

/-- Pointwise nonnegativity of `Re ⟨α, α⟩_{L, x}`. -/
theorem bundlePointwiseInner_self_re_nonneg {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) (x : M) :
    0 ≤ (bundlePointwiseInner h hσ α α x).re := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  rw [bundlePointwiseInner_eq_of_mem h hσ α α hi, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (h.weight_pos i ⟨x, hi⟩).le (kahlerPointwiseInner_self_re_nonneg _ _ _)

/-- `⟨α, α⟩_{L, x}` is real-valued. -/
theorem bundlePointwiseInner_self_im {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) (x : M) :
    (bundlePointwiseInner h hσ α α x).im = 0 := by
  obtain ⟨i, hi⟩ := L.exists_mem_cover x
  rw [bundlePointwiseInner_eq_of_mem h hσ α α hi, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, kahlerPointwiseInner_self_im, mul_zero]

/-- Pointwise definiteness: `⟨α, α⟩_{L, x} = 0` iff every local representative of `α` vanishes at
`x`. -/
theorem bundlePointwiseInner_self_eq_zero_iff {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) (x : M) :
    bundlePointwiseInner h hσ α α x = 0 ↔
      ∀ (i : L.ι) (hi : x ∈ L.cover i), (α.localForm i).1.1 ⟨x, trivial, hi⟩ = 0 := by
  constructor
  · intro h0 i hi
    rw [bundlePointwiseInner_eq_of_mem h hσ α α hi] at h0
    have hw : ((h.weight i ⟨x, hi⟩ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (h.weight_pos i ⟨x, hi⟩).ne'
    exact (kahlerPointwiseInner_self_eq_zero_iff _ _ _).mp ((mul_eq_zero.mp h0).resolve_left hw)
  · intro hall; obtain ⟨i, hi⟩ := L.exists_mem_cover x
    rw [bundlePointwiseInner_eq_of_mem h hσ α α hi,
      (kahlerPointwiseInner_self_eq_zero_iff _ _ _).mpr (hall i hi), mul_zero]

/-- Smoothness of the pointwise Hermitian pairing `bundlePointwiseInner h hσ α β : M → ℂ`. -/
theorem contMDiff_bundlePointwiseInner {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (bundlePointwiseInner h hσ α β) := by
  by_cases hbd : p ≤ d ∧ q ≤ d
  · intro x; obtain ⟨i, hi⟩ := L.exists_mem_cover x
    let U : Opens M := ⊤ ⊓ L.cover i
    let xU : U := ⟨x, trivial, hi⟩
    refine (contMDiffAt_subtype_iff (U := U) (x := xU)).mp ?_
    have heq : (fun y : U ↦ bundlePointwiseInner h hσ α β y.1) =
        fun y : U ↦ h.weight i (Opens.inclusion inf_le_right y) •
          kahlerPointwiseInner (isKahler_restrict U hσ) (α.localForm i).1 (β.localForm i).1 y := by
      funext y; rw [bundlePointwiseInner_eq_of_mem h hσ α β y.2.2, Complex.real_smul]
    rw [heq]
    exact (((h.smooth_weight i).comp (contMDiff_inclusion inf_le_right)) xU).smul
      (contMDiff_kahlerPointwiseInner (isKahler_restrict U hσ)
        (show p + q + (2 * d - (p + q)) = 2 * d by omega) (α.localForm i).1 (β.localForm i).1 xU)
  · have hα : α = 0 := bundleDolbeaultForm_eq_zero_of_lt α (by omega)
    have hfun : bundlePointwiseInner h hσ α β = fun _ ↦ 0 := by
      funext x; rw [hα, bundlePointwiseInner_zero_left]
    rw [hfun]; exact contMDiff_const

/-- Smoothness of the real part of `bundlePointwiseInner h hσ α β`. -/
theorem contMDiff_re_bundlePointwiseInner {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ (fun x ↦ (bundlePointwiseInner h hσ α β x).re) :=
  Complex.reCLM.contMDiff.comp (contMDiff_bundlePointwiseInner h hσ α β)

/-- Smoothness of the imaginary part of `bundlePointwiseInner h hσ α β`. -/
theorem contMDiff_im_bundlePointwiseInner {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ (fun x ↦ (bundlePointwiseInner h hσ α β x).im) :=
  Complex.imCLM.contMDiff.comp (contMDiff_bundlePointwiseInner h hσ α β)

end PointwiseInner

/-! ### 2. Global `L²` Hermitian inner product -/

section GlobalL2Inner

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
  {L : HolomorphicLineBundle (Fin d → ℂ) M} (h : HermitianLineMetric L)
  {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) M} (hσ : σ.IsKahler (Fin d → ℂ))

/-- Global `L²` Hermitian inner product on smooth `L`-valued `(p, q)`-forms:
`⟪α, β⟫_{L²} = ∫_M ⟨α, β⟩_L · vol_σ`. -/
def bundleL2Inner {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q) : ℂ :=
  ⟨integralTopForm (kahlerOrientation (d := d) (M := M))
      (fun x ↦ (bundlePointwiseInner h hσ α β x).re • (kahlerVolumeForm hσ).1 x),
   integralTopForm (kahlerOrientation (d := d) (M := M))
      (fun x ↦ (bundlePointwiseInner h hσ α β x).im • (kahlerVolumeForm hσ).1 x)⟩

/-- Real part of `bundleL2Inner`. -/
@[simp] theorem bundleL2Inner_re {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q) :
    (bundleL2Inner h hσ α β).re = integralTopForm (kahlerOrientation (d := d) (M := M))
      (fun x ↦ (bundlePointwiseInner h hσ α β x).re • (kahlerVolumeForm hσ).1 x) := rfl

/-- Imaginary part of `bundleL2Inner`. -/
@[simp] theorem bundleL2Inner_im {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q) :
    (bundleL2Inner h hσ α β).im = integralTopForm (kahlerOrientation (d := d) (M := M))
      (fun x ↦ (bundlePointwiseInner h hσ α β x).im • (kahlerVolumeForm hσ).1 x) := rfl

/-- Hermitian symmetry of `bundleL2Inner`. -/
theorem bundleL2Inner_conj_symm {p q : ℕ} (α β : BundleDolbeaultForm L ⊤ p q) :
    conj (bundleL2Inner h hσ β α) = bundleL2Inner h hσ α β := by
  apply Complex.ext
  · rw [Complex.conj_re, bundleL2Inner_re, bundleL2Inner_re]
    congr 1; funext x; rw [← bundlePointwiseInner_conj_symm h hσ α β x, Complex.conj_re]
  · rw [Complex.conj_im, bundleL2Inner_im, bundleL2Inner_im]
    have hneg : (fun x ↦ (bundlePointwiseInner h hσ α β x).im • (kahlerVolumeForm hσ).1 x) =
        (-1 : ℝ) • fun x ↦ (bundlePointwiseInner h hσ β α x).im • (kahlerVolumeForm hσ).1 x := by
      funext x
      rw [← bundlePointwiseInner_conj_symm h hσ α β x, Complex.conj_im, Pi.smul_apply, neg_smul,
        neg_smul, one_smul]
    rw [hneg, integralTopForm_smul]; ring

/-- `bundleL2Inner` vanishes when the first argument is zero. -/
@[simp] theorem bundleL2Inner_zero_left {p q : ℕ} (β : BundleDolbeaultForm L ⊤ p q) :
    bundleL2Inner h hσ 0 β = 0 := by
  apply Complex.ext
  · rw [bundleL2Inner_re, Complex.zero_re]
    have h0 : (fun x ↦ (bundlePointwiseInner h hσ 0 β x).re • (kahlerVolumeForm hσ).1 x) =
        (0 : RoughForm 𝓘(ℝ, Fin d → ℂ) M ℝ (2 * d)) := by
      funext x; rw [bundlePointwiseInner_zero_left, Complex.zero_re, zero_smul]; rfl
    rw [h0, integralTopForm_zero]
  · rw [bundleL2Inner_im, Complex.zero_im]
    have h0 : (fun x ↦ (bundlePointwiseInner h hσ 0 β x).im • (kahlerVolumeForm hσ).1 x) =
        (0 : RoughForm 𝓘(ℝ, Fin d → ℂ) M ℝ (2 * d)) := by
      funext x; rw [bundlePointwiseInner_zero_left, Complex.zero_im, zero_smul]; rfl
    rw [h0, integralTopForm_zero]

/-- `bundleL2Inner` vanishes when the second argument is zero. -/
@[simp] theorem bundleL2Inner_zero_right {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) :
    bundleL2Inner h hσ α 0 = 0 := by
  rw [← bundleL2Inner_conj_symm, bundleL2Inner_zero_left, map_zero]

private lemma integral_fun_add_vol [CompactSpace M] {f g : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ g) :
    integralTopForm (kahlerOrientation (d := d) (M := M))
        (fun x ↦ (f x + g x) • (kahlerVolumeForm hσ).1 x) =
      integralTopForm (kahlerOrientation (d := d) (M := M))
        (fun x ↦ f x • (kahlerVolumeForm hσ).1 x) +
      integralTopForm (kahlerOrientation (d := d) (M := M))
        (fun x ↦ g x • (kahlerVolumeForm hσ).1 x) := by
  have heq : (fun x ↦ (f x + g x) • (kahlerVolumeForm hσ).1 x) =
      (fun x ↦ f x • (kahlerVolumeForm hσ).1 x) + (fun x ↦ g x • (kahlerVolumeForm hσ).1 x) := by
    funext x; rw [add_smul]; rfl
  rw [heq]
  exact integralTopForm_add_of_compactSpace _
    (((kahlerVolumeForm hσ).isSmoothForm.fun_smul hf).of_le bot_le)
    (((kahlerVolumeForm hσ).isSmoothForm.fun_smul hg).of_le bot_le)

private lemma integral_fun_mul_vol (a : ℝ) (f : M → ℝ) :
    integralTopForm (kahlerOrientation (d := d) (M := M))
        (fun x ↦ (a * f x) • (kahlerVolumeForm hσ).1 x) =
      a * integralTopForm (kahlerOrientation (d := d) (M := M))
        (fun x ↦ f x • (kahlerVolumeForm hσ).1 x) := by
  have heq : (fun x ↦ (a * f x) • (kahlerVolumeForm hσ).1 x) =
      a • fun x ↦ f x • (kahlerVolumeForm hσ).1 x := by funext x; rw [mul_smul]; rfl
  rw [heq, integralTopForm_smul]

/-- Additivity of `bundleL2Inner` in the first argument. -/
theorem bundleL2Inner_add_left [CompactSpace M] {p q : ℕ}
    (α₁ α₂ β : BundleDolbeaultForm L ⊤ p q) :
    bundleL2Inner h hσ (α₁ + α₂) β = bundleL2Inner h hσ α₁ β + bundleL2Inner h hσ α₂ β := by
  apply Complex.ext
  · rw [bundleL2Inner_re, Complex.add_re, bundleL2Inner_re, bundleL2Inner_re,
      ← integral_fun_add_vol hσ (contMDiff_re_bundlePointwiseInner h hσ α₁ β)
        (contMDiff_re_bundlePointwiseInner h hσ α₂ β)]
    congr 1; funext x; rw [bundlePointwiseInner_add_left, Complex.add_re]
  · rw [bundleL2Inner_im, Complex.add_im, bundleL2Inner_im, bundleL2Inner_im,
      ← integral_fun_add_vol hσ (contMDiff_im_bundlePointwiseInner h hσ α₁ β)
        (contMDiff_im_bundlePointwiseInner h hσ α₂ β)]
    congr 1; funext x; rw [bundlePointwiseInner_add_left, Complex.add_im]

/-- Additivity of `bundleL2Inner` in the second argument. -/
theorem bundleL2Inner_add_right [CompactSpace M] {p q : ℕ}
    (α β₁ β₂ : BundleDolbeaultForm L ⊤ p q) :
    bundleL2Inner h hσ α (β₁ + β₂) = bundleL2Inner h hσ α β₁ + bundleL2Inner h hσ α β₂ := by
  rw [← bundleL2Inner_conj_symm h hσ α (β₁ + β₂), bundleL2Inner_add_left, map_add,
    bundleL2Inner_conj_symm, bundleL2Inner_conj_symm]

/-- Conjugate-linearity of `bundleL2Inner` in the first argument. -/
theorem bundleL2Inner_smul_left [CompactSpace M] {p q : ℕ} (c : ℂ)
    (α β : BundleDolbeaultForm L ⊤ p q) :
    bundleL2Inner h hσ (c • α) β = conj c * bundleL2Inner h hσ α β := by
  have hre := contMDiff_re_bundlePointwiseInner h hσ α β
  have him := contMDiff_im_bundlePointwiseInner h hσ α β
  apply Complex.ext
  · rw [bundleL2Inner_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      bundleL2Inner_re, bundleL2Inner_im]
    have hpt : (fun x ↦ (bundlePointwiseInner h hσ (c • α) β x).re • (kahlerVolumeForm hσ).1 x) =
        fun x ↦ (c.re * (bundlePointwiseInner h hσ α β x).re +
          c.im * (bundlePointwiseInner h hσ α β x).im) • (kahlerVolumeForm hσ).1 x := by
      funext x; rw [bundlePointwiseInner_smul_left, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]; ring_nf
    rw [hpt, integral_fun_add_vol hσ
        (f := fun x ↦ c.re * (bundlePointwiseInner h hσ α β x).re)
        (g := fun x ↦ c.im * (bundlePointwiseInner h hσ α β x).im)
        (contMDiff_const.mul hre) (contMDiff_const.mul him),
      integral_fun_mul_vol hσ, integral_fun_mul_vol hσ]; ring
  · rw [bundleL2Inner_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      bundleL2Inner_re, bundleL2Inner_im]
    have hpt : (fun x ↦ (bundlePointwiseInner h hσ (c • α) β x).im • (kahlerVolumeForm hσ).1 x) =
        fun x ↦ (c.re * (bundlePointwiseInner h hσ α β x).im +
          (-c.im) * (bundlePointwiseInner h hσ α β x).re) • (kahlerVolumeForm hσ).1 x := by
      funext x; rw [bundlePointwiseInner_smul_left, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
    rw [hpt, integral_fun_add_vol hσ
        (f := fun x ↦ c.re * (bundlePointwiseInner h hσ α β x).im)
        (g := fun x ↦ (-c.im) * (bundlePointwiseInner h hσ α β x).re)
        (contMDiff_const.mul him) (contMDiff_const.mul hre),
      integral_fun_mul_vol hσ, integral_fun_mul_vol hσ]

/-- Complex linearity of `bundleL2Inner` in the second argument. -/
theorem bundleL2Inner_smul_right [CompactSpace M] {p q : ℕ} (c : ℂ)
    (α β : BundleDolbeaultForm L ⊤ p q) :
    bundleL2Inner h hσ α (c • β) = c * bundleL2Inner h hσ α β := by
  rw [← bundleL2Inner_conj_symm h hσ α (c • β), bundleL2Inner_smul_left, map_mul,
    Complex.conj_conj, bundleL2Inner_conj_symm]

/-- Nonnegativity of `Re ⟪α, α⟫_{L²}` in positive complex dimension. -/
theorem bundleL2Inner_self_re_nonneg [NeZero d] {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) :
    0 ≤ (bundleL2Inner h hσ α α).re := by
  have : NeZero (2 * d) := ⟨by have := NeZero.ne d; omega⟩
  rw [bundleL2Inner_re]
  refine integralTopForm_nonneg (kahlerOrientation (d := d) (M := M)) fun x c hc ↦ ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (bundlePointwiseInner_self_re_nonneg h hσ α x)
    (kahlerVolumeForm_apply_pos hσ x c hc).le

/-- `⟪α, α⟫_{L²}` is real-valued. -/
theorem bundleL2Inner_self_im {p q : ℕ} (α : BundleDolbeaultForm L ⊤ p q) :
    (bundleL2Inner h hσ α α).im = 0 := by
  rw [bundleL2Inner_im]
  have h0 : (fun x ↦ (bundlePointwiseInner h hσ α α x).im • (kahlerVolumeForm hσ).1 x) =
      (0 : RoughForm 𝓘(ℝ, Fin d → ℂ) M ℝ (2 * d)) := by
    funext x; rw [bundlePointwiseInner_self_im, zero_smul]; rfl
  rw [h0, integralTopForm_zero]

/-- Definiteness of `bundleL2Inner` on a compact positive-dimensional Kähler manifold:
`⟪α, α⟫_{L²} = 0` iff `α = 0`. -/
theorem bundleL2Inner_self_eq_zero_iff [CompactSpace M] [NeZero d] {p q : ℕ}
    (α : BundleDolbeaultForm L ⊤ p q) : bundleL2Inner h hσ α α = 0 ↔ α = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hα ↦ by rw [hα, bundleL2Inner_zero_left]⟩
  have : NeZero (2 * d) := ⟨by have := NeZero.ne d; omega⟩
  by_contra hne
  obtain ⟨i, x, hxv⟩ : ∃ (i : L.ι) (x : (⊤ ⊓ L.cover i : Opens M)), (α.localForm i).1.1 x ≠ 0 := by
    by_contra! hall; exact hne (BundleDolbeaultForm.ext fun i x v ↦ by rw [hall i x]; rfl)
  have hptne : bundlePointwiseInner h hσ α α x.1 ≠ 0 :=
    mt (bundlePointwiseInner_self_eq_zero_iff h hσ α x.1).mp fun hall ↦ hxv (hall i x.2.2)
  have hpt_pos : 0 < (bundlePointwiseInner h hσ α α x.1).re :=
    (bundlePointwiseInner_self_re_nonneg h hσ α x.1).lt_of_ne' fun hre ↦
      hptne (Complex.ext hre (bundlePointwiseInner_self_im h hσ α x.1))
  let xg := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x.1
  let _ := (kahlerWithMetricOrientation hσ).fact_finrank_tangentSpace xg
  let o := (kahlerWithMetricOrientation hσ).orientationAt xg
  let b₀ := o.finOrthonormalBasis (NeZero.pos (2 * d)) Fact.out
  have hb₀ : b₀.toBasis.orientation = o :=
    _root_.Orientation.finOrthonormalBasis_orientation (NeZero.pos (2 * d)) Fact.out o
  let c₀ : Module.Basis (Fin (2 * d)) ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) x.1) := b₀.toBasis
  have hc₀ : c₀.orientation = (kahlerOrientation (d := d) (M := M)).orientationAt x.1 :=
    hb₀.trans (orientationAt_kahlerWithMetricOrientation hσ xg)
  have hpos := integralTopForm_pos (kahlerOrientation (d := d) (M := M))
    (((kahlerVolumeForm hσ).isSmoothForm.fun_smul
      (contMDiff_re_bundlePointwiseInner h hσ α α)).of_le bot_le)
    (isClosed_tsupport _).isCompact
    (fun y c hc ↦ by
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (bundlePointwiseInner_self_re_nonneg h hσ α y)
        (kahlerVolumeForm_apply_pos hσ y c hc).le)
    ⟨x.1, c₀, hc₀, by
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      exact mul_pos hpt_pos (kahlerVolumeForm_apply_pos hσ x.1 c₀ hc₀)⟩
  have hre0 : (bundleL2Inner h hσ α α).re = 0 := congrArg Complex.re h0
  rw [bundleL2Inner_re] at hre0; exact hpos.ne' hre0

end GlobalL2Inner

end AlgebraicGeometry.Kollar
