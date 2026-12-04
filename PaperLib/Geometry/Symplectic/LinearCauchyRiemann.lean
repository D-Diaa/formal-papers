module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Prod.Skew

/-!
# Linear Cauchy--Riemann Operators and Vertical Almost Complex Structures

This module develops the canonical correspondence between real-linear Cauchy--Riemann operators
$D = \bar{\partial} + \hat{A}[\cdot]\,d\bar{z}$ on a trivial complex vector bundle
$U \times W \to U$ ($U \subseteq \mathbb{C}$ open, $W$ a complex normed space) and vertical almost
complex structures on $U \times W$:
$$J_{\hat{A}}(z, w)(\dot{z}, \dot{w})
  = \bigl(i\,\dot{z},\; i\,\dot{w} + 2\,i\,\overline{\dot{z}} \cdot \hat{A}(z)[w]\bigr).$$
We establish: (1) pointwise $J_{\hat{A}}^2 = -\mathrm{id}$, skew-product form, and $C^n$/$C^\infty$
smooth bundle structure; (2) the vertical linear axioms (`IsVerticalLinearACSOn`); (3) Euler
homogeneity at $0$ and the exact classification bijection (`linearCRSmoothEquiv`); (4) real
Cauchy--Riemann operator exhaustion and holomorphicity equivalence; (5) complex gauge equivariance;
and (6) non-standard holomorphic section and axiom-sharpness witnesses.

## Main declarations

- `TauCeti.linearCRLinearMap`, `TauCeti.linearCRAlmostComplex`, `TauCeti.linearCRCLM`,
  `TauCeti.linearCRAlmostComplexField`, `TauCeti.linearCRSmoothAlmostComplex`.
- `TauCeti.IsVerticalLinearACSOn`, `TauCeti.IsVerticalLinearACS`,
  `TauCeti.isVerticalLinearACSOn_linearCRCLM`.
- `TauCeti.eq_fderiv_of_smul_hom`, `TauCeti.extractLinearCROp`,
  `TauCeti.linearCRCLM_extractLinearCROp_eq`, `TauCeti.linearCRSmoothEquiv`.
- `TauCeti.dbarAt`, `TauCeti.linearCROperator`,
  `TauCeti.isRealCauchyRiemannOperator_linearCROperator`,
  `TauCeti.isRealCauchyRiemannOperator_eq_linearCROperator`,
  `TauCeti.isJHolomorphicAt_linearCRAlmostComplexField_iff_one`,
  `TauCeti.isPseudoholomorphicAt_linearCRSmoothAlmostComplex_iff`.
- `TauCeti.linearCRGaugeMap`, `TauCeti.linearCRGaugeTransform`,
  `TauCeti.isJHolomorphicAt_linearCRGaugeMap_iff`, `TauCeti.linearCROperator_gauge_equiv`,
  `TauCeti.linearCRGaugeTransform_trans`.
- `TauCeti.conjLinearCROp`, `TauCeti.expNegTwoRe`, `TauCeti.isJHolomorphic_graph_expNegTwoRe`,
  `TauCeti.quadSkewCLM`, `TauCeti.not_isVerticalLinearACSOn_quadSkew`.
-/

@[expose] public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

/-! ### 1. Pointwise linear algebra on `ℂ × W` -/

section PointwiseAlgebra

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℂ W]

private lemma complex_ofReal_smul [IsScalarTower ℝ ℂ W] (r : ℝ) (u : W) : (r : ℂ) • u = r • u :=
  algebraMap_smul ℂ r u

/-- The pointwise real-linear endomorphism of `ℂ × W` attached to `L : W →ₗ[ℝ] W` at `w : W`:
`(ż, ẇ) ↦ (i ż, i ẇ + 2 i conj(ż) • L w)`. -/
def linearCRLinearMap [IsScalarTower ℝ ℂ W] (L : W →ₗ[ℝ] W) (w : W) : (ℂ × W) →ₗ[ℝ] (ℂ × W) where
  toFun v := (Complex.I * v.1, Complex.I • v.2 + (2 * Complex.I * starRingEnd ℂ v.1) • L w)
  map_add' _ _ := Prod.ext (by simp [mul_add])
    (by simp only [Prod.snd_add, Prod.fst_add, map_add, smul_add, mul_add, add_smul]; abel)
  map_smul' r v := Prod.ext
    (by simp only [Prod.smul_fst, Complex.real_smul, RingHom.id_apply]; ring)
    (by
      simp only [Prod.smul_snd, Prod.smul_fst, RingHom.id_apply, smul_add,
        smul_comm Complex.I r v.2, Complex.real_smul, map_mul, Complex.conj_ofReal]
      congr 1
      rw [show 2 * Complex.I * ((r : ℂ) * starRingEnd ℂ v.1) =
          (r : ℂ) * (2 * Complex.I * starRingEnd ℂ v.1) by ring, mul_smul]
      exact complex_ofReal_smul r _)

/-- Defining formula of `linearCRLinearMap`. -/
theorem linearCRLinearMap_def [IsScalarTower ℝ ℂ W] (L : W →ₗ[ℝ] W) (w : W) (v : ℂ × W) :
    linearCRLinearMap L w v =
      (Complex.I * v.1, Complex.I • v.2 + (2 * Complex.I * starRingEnd ℂ v.1) • L w) :=
  rfl

@[simp, grind =]
theorem linearCRLinearMap_apply [IsScalarTower ℝ ℂ W] (L : W →ₗ[ℝ] W) (w : W) (v : ℂ × W) :
    linearCRLinearMap L w v =
      (Complex.I * v.1, Complex.I • v.2 + (2 * Complex.I * starRingEnd ℂ v.1) • L w) :=
  rfl

/-- `linearCRLinearMap L w` squares to `-id`. -/
theorem linearCRLinearMap_apply_apply [IsScalarTower ℝ ℂ W] (L : W →ₗ[ℝ] W) (w : W) (v : ℂ × W) :
    linearCRLinearMap L w (linearCRLinearMap L w v) = -v := by
  refine Prod.ext (by simp [linearCRLinearMap_apply, ← mul_assoc]) ?_
  simp only [linearCRLinearMap_apply, Prod.snd_neg, smul_add, smul_smul, Complex.I_mul_I,
    neg_one_smul, map_mul, Complex.conj_I]
  have hc : Complex.I * (2 * Complex.I * starRingEnd ℂ v.1) +
      2 * Complex.I * (-Complex.I * starRingEnd ℂ v.1) = 0 := by ring
  rw [add_assoc, ← add_smul, hc, zero_smul, add_zero]

section Tower

variable [IsScalarTower ℝ ℂ W]

/-- Any real-linear map `B : ℂ →ₗ[ℝ] W` anticommuting with multiplication by `i` is given by
`B z = conj z • B 1`. -/
theorem antilinear_complex_apply_eq_conj_smul (B : ℂ →ₗ[ℝ] W)
    (hB : ∀ z : ℂ, B (Complex.I * z) = -(Complex.I • B z)) (z : ℂ) :
    B z = (starRingEnd ℂ z) • B 1 := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
  have hI : B Complex.I = -(Complex.I • B 1) := by simpa using hB 1
  have hcz : starRingEnd ℂ z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hconj : (starRingEnd ℂ z) • B 1 = z.re • B 1 - z.im • (Complex.I • B 1) := by
    rw [hcz, sub_smul, mul_smul, complex_ofReal_smul, complex_ofReal_smul]
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, hI, smul_neg, ← sub_eq_add_neg, hconj]

/-- The pointwise almost complex structure on `ℂ × W` attached to `L : W →ₗ[ℝ] W` at `w : W`. -/
def linearCRAlmostComplex (L : W →ₗ[ℝ] W) (w : W) : AlmostComplexStructure (ℂ × W) where
  toLinearMap := linearCRLinearMap L w
  square_neg := LinearMap.ext fun v ↦ linearCRLinearMap_apply_apply L w v

@[simp, grind =]
theorem linearCRAlmostComplex_apply (L : W →ₗ[ℝ] W) (w : W) (v : ℂ × W) :
    linearCRAlmostComplex L w v =
      (Complex.I * v.1, Complex.I • v.2 + (2 * Complex.I * starRingEnd ℂ v.1) • L w) :=
  rfl

/-- At `w = 0`, `linearCRAlmostComplex` is the standard product complex structure. -/
@[simp]
theorem linearCRAlmostComplex_zero (L : W →ₗ[ℝ] W) :
    linearCRAlmostComplex L 0 =
      (AlmostComplexStructure.ofComplexModule ℂ).prod
        (AlmostComplexStructure.ofComplexModule W) := by
  ext v <;> simp

/-- `linearCRAlmostComplex L w` is the skew product of the standard complex structures on `ℂ` and
`W` along `ż ↦ -(conj ż) • L w`. -/
theorem linearCRAlmostComplex_eq_skewProd (L : W →ₗ[ℝ] W) (w : W) :
    linearCRAlmostComplex L w =
      (AlmostComplexStructure.ofComplexModule ℂ).skewProd
        (AlmostComplexStructure.ofComplexModule W)
        { toFun := fun z ↦ -(starRingEnd ℂ z • L w)
          map_add' := fun _ _ ↦ by rw [map_add, add_smul, neg_add]
          map_smul' := fun r z ↦ by
            rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_smul, RingHom.id_apply,
              smul_neg, complex_ofReal_smul] } := by
  ext v
  · simp
  · simp only [linearCRAlmostComplex_apply, AlmostComplexStructure.skewProd_apply,
      AlmostComplexStructure.ofComplexModule_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, map_mul, Complex.conj_I, sub_neg_eq_add, smul_add, neg_mul, neg_smul,
      neg_neg, smul_smul]
    rw [add_assoc, ← add_smul]; congr 2; ring

end Tower

end PointwiseAlgebra

/-! ### 2. Continuous endomorphism fields, smoothness, and `SmoothAlmostComplexStructure` -/

section ContinuousAndSmooth

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Fiberwise skew continuous linear map `(ż, ẇ) ↦ (0, 2 i conj(ż) • u)` on `ℂ × W`. -/
def linearCRSkewFib (u : W) : (ℂ × W) →L[ℝ] (ℂ × W) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (0, (2 * Complex.I * starRingEnd ℂ v.1) • u)
      map_add' := fun _ _ ↦ Prod.ext (by simp) (by simp [map_add, mul_add, add_smul])
      map_smul' := fun r v ↦ Prod.ext (by simp) (by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Complex.real_smul, map_mul,
          Complex.conj_ofReal]
        rw [show 2 * Complex.I * ((r : ℂ) * starRingEnd ℂ v.1) =
            (r : ℂ) * (2 * Complex.I * starRingEnd ℂ v.1) by ring, mul_smul]
        exact complex_ofReal_smul r _) }
    (2 * ‖u‖) fun v ↦ by
      change ‖((0 : ℂ), (2 * Complex.I * starRingEnd ℂ v.1) • u)‖ ≤ 2 * ‖u‖ * ‖v‖
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_conj]
      calc 2 * ‖v.1‖ * ‖u‖ = 2 * ‖u‖ * ‖v.1‖ := by ring
        _ ≤ 2 * ‖u‖ * ‖v‖ := by gcongr; exact norm_fst_le v

@[simp, grind =]
theorem linearCRSkewFib_apply (u : W) (v : ℂ × W) :
    linearCRSkewFib u v = (0, (2 * Complex.I * starRingEnd ℂ v.1) • u) :=
  rfl

variable (W) in
/-- The continuous real-linear operator embedding `u : W` into the off-diagonal skew endomorphism
`(ż, ẇ) ↦ (0, 2 i conj(ż) • u)` of `ℂ × W`. -/
def linearCRSkewOperator : W →L[ℝ] ((ℂ × W) →L[ℝ] (ℂ × W)) :=
  LinearMap.mkContinuous
    { toFun := linearCRSkewFib
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [smul_add]
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [smul_comm (2 * Complex.I * starRingEnd ℂ v.1) r u] }
    2 fun u ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change ‖((0 : ℂ), (2 * Complex.I * starRingEnd ℂ v.1) • u)‖ ≤ 2 * ‖u‖ * ‖v‖
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_conj]
      calc 2 * ‖v.1‖ * ‖u‖ = 2 * ‖u‖ * ‖v.1‖ := by ring
        _ ≤ 2 * ‖u‖ * ‖v‖ := by gcongr; exact norm_fst_le v

@[simp, grind =]
theorem linearCRSkewOperator_apply (u : W) (v : ℂ × W) :
    linearCRSkewOperator W u v = (0, (2 * Complex.I * starRingEnd ℂ v.1) • u) :=
  rfl

variable (W) in
/-- The standard constant multiplication-by-`i` continuous real-linear endomorphism on `ℂ × W`. -/
def stdProdComplexCLM : (ℂ × W) →L[ℝ] (ℂ × W) :=
  (Complex.I • ContinuousLinearMap.id ℝ ℂ).prodMap (Complex.I • ContinuousLinearMap.id ℝ W)

@[simp, grind =]
theorem stdProdComplexCLM_apply (v : ℂ × W) :
    stdProdComplexCLM W v = (Complex.I * v.1, Complex.I • v.2) :=
  rfl

/-- The continuous real-linear endomorphism `J_A(z, w)` on `ℂ × W` attached to a family
`A : ℂ → W →L[ℝ] W`. -/
def linearCRCLM (A : ℂ → W →L[ℝ] W) (p : ℂ × W) : (ℂ × W) →L[ℝ] (ℂ × W) :=
  stdProdComplexCLM W + linearCRSkewOperator W (A p.1 p.2)

/-- Defining formula of `linearCRCLM`. -/
theorem linearCRCLM_def (A : ℂ → W →L[ℝ] W) (p : ℂ × W) :
    linearCRCLM A p = stdProdComplexCLM W + linearCRSkewOperator W (A p.1 p.2) :=
  rfl

@[simp, grind =]
theorem linearCRCLM_apply (A : ℂ → W →L[ℝ] W) (p v : ℂ × W) :
    linearCRCLM A p v =
      (Complex.I * v.1, Complex.I • v.2 + (2 * Complex.I * starRingEnd ℂ v.1) • A p.1 p.2) := by
  simp [linearCRCLM_def]

/-- The underlying linear map of `linearCRCLM A p` is
`linearCRLinearMap (A p.1).toLinearMap p.2`. -/
theorem linearCRCLM_toLinearMap (A : ℂ → W →L[ℝ] W) (p : ℂ × W) :
    (linearCRCLM A p).toLinearMap = linearCRLinearMap (A p.1).toLinearMap p.2 := by
  ext v <;> simp

/-- `linearCRCLM A p` squares to `-id` pointwise. -/
theorem linearCRCLM_apply_apply (A : ℂ → W →L[ℝ] W) (p v : ℂ × W) :
    linearCRCLM A p (linearCRCLM A p v) = -v := by
  simpa only [← linearCRCLM_toLinearMap, ContinuousLinearMap.coe_coe] using
    linearCRLinearMap_apply_apply (A p.1).toLinearMap p.2 v

/-- `linearCRCLM A p` squares to `-id` as a continuous linear endomorphism. -/
theorem linearCRCLM_comp_self (A : ℂ → W →L[ℝ] W) (p : ℂ × W) :
    (linearCRCLM A p).comp (linearCRCLM A p) = -ContinuousLinearMap.id ℝ (ℂ × W) :=
  ContinuousLinearMap.ext fun v ↦ linearCRCLM_apply_apply A p v

/-- The point-dependent `TauCeti.AlmostComplexStructure` on `ℂ × W` attached to
`A : ℂ → W →L[ℝ] W`. -/
def linearCRAlmostComplexField (A : ℂ → W →L[ℝ] W) (p : ℂ × W) :
    AlmostComplexStructure (ℂ × W) where
  toLinearMap := (linearCRCLM A p).toLinearMap
  square_neg := LinearMap.ext fun v ↦ linearCRCLM_apply_apply A p v

@[simp, grind =]
theorem linearCRAlmostComplexField_apply (A : ℂ → W →L[ℝ] W) (p v : ℂ × W) :
    linearCRAlmostComplexField A p v =
      (Complex.I * v.1, Complex.I • v.2 + (2 * Complex.I * starRingEnd ℂ v.1) • A p.1 p.2) :=
  linearCRCLM_apply A p v

/-- Regularity transfer on arbitrary sets: if `A` is `C^n` on `U ⊆ ℂ`, then `linearCRCLM A` is
`C^n` on `U × W`. -/
theorem contDiffOn_linearCRCLM {A : ℂ → W →L[ℝ] W} {n : WithTop ℕ∞} {U : Set ℂ}
    (hA : ContDiffOn ℝ n A U) :
    ContDiffOn ℝ n (linearCRCLM A) (U ×ˢ (univ : Set W)) :=
  contDiffOn_const.add
    ((linearCRSkewOperator W).contDiff.comp_contDiffOn
      ((hA.comp contDiffOn_fst fun _ (hp : _ ∈ U ×ˢ univ) ↦ hp.1).clm_apply contDiffOn_snd))

/-- Global regularity transfer: if `A` is `C^n` on `ℂ`, then `linearCRCLM A` is `C^n` on `ℂ × W`. -/
theorem contDiff_linearCRCLM {A : ℂ → W →L[ℝ] W} {n : WithTop ℕ∞} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (linearCRCLM A) :=
  contDiff_const.add
    ((linearCRSkewOperator W).contDiff.comp ((hA.comp contDiff_fst).clm_apply contDiff_snd))

/-- The canonical smooth almost complex structure on `ℂ × W` induced by a smooth family
`A : ℂ → W →L[ℝ] W`. -/
def linearCRSmoothAlmostComplex (A : ℂ → W →L[ℝ] W) (hA : ContDiff ℝ ∞ A) :
    SmoothAlmostComplexStructure 𝓘(ℝ, ℂ × W) (ℂ × W) where
  toEndomorphism :=
    ⟨linearCRCLM A, fun p ↦ by
      rw [contMDiffAt_hom_bundle]
      exact ⟨contMDiffAt_id, ((contDiff_linearCRCLM hA).contMDiff p).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦
          inCoordinates_tangent_bundle_core_model_space (I := 𝓘(ℝ, ℂ × W)) (I' := 𝓘(ℝ, ℂ × W))
            p q p q (linearCRCLM A q))⟩⟩
  square_neg p := linearCRCLM_comp_self A p

@[simp, grind =]
theorem linearCRSmoothAlmostComplex_toEndomorphism (A : ℂ → W →L[ℝ] W) (hA : ContDiff ℝ ∞ A)
    (p : ℂ × W) :
    (linearCRSmoothAlmostComplex A hA).toEndomorphism p = linearCRCLM A p :=
  rfl

/-- Evaluating `linearCRSmoothAlmostComplex` on a tangent vector. -/
theorem linearCRSmoothAlmostComplex_apply (A : ℂ → W →L[ℝ] W) (hA : ContDiff ℝ ∞ A)
    (p v : ℂ × W) :
    linearCRSmoothAlmostComplex A hA p v =
      (Complex.I * v.1, Complex.I • v.2 + (2 * Complex.I * starRingEnd ℂ v.1) • A p.1 p.2) :=
  linearCRCLM_apply A p v

@[simp]
theorem linearCRSmoothAlmostComplex_almostComplexStructureAt (A : ℂ → W →L[ℝ] W)
    (hA : ContDiff ℝ ∞ A) (p : ℂ × W) :
    (linearCRSmoothAlmostComplex A hA).almostComplexStructureAt p =
      linearCRAlmostComplexField A p := by
  let K : AlmostComplexStructure (ℂ × W) :=
    (linearCRSmoothAlmostComplex A hA).almostComplexStructureAt p
  have hK : K.toLinearMap = (linearCRCLM A p).toLinearMap :=
    (linearCRSmoothAlmostComplex A hA).almostComplexStructureAt_toLinearMap p
  exact AlmostComplexStructure.ext fun v ↦ congrArg (· v) hK

/-- The standard constant smooth almost complex structure `v ↦ i * v` on `ℂ`. -/
def complexLineSmoothAlmostComplex : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) ℂ :=
  SmoothAlmostComplexStructure.const (Complex.I • ContinuousLinearMap.id ℝ ℂ) fun v ↦ by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc,
      Complex.I_mul_I, neg_one_mul]

@[simp]
theorem complexLineSmoothAlmostComplex_apply (z v : ℂ) :
    complexLineSmoothAlmostComplex z v = Complex.I * v :=
  (SmoothAlmostComplexStructure.const_apply (Complex.I • ContinuousLinearMap.id ℝ ℂ) _ z v).trans
    (by rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul])

@[simp]
theorem complexLineSmoothAlmostComplex_almostComplexStructureAt (z : ℂ) :
    complexLineSmoothAlmostComplex.almostComplexStructureAt z =
      AlmostComplexStructure.ofComplexModule ℂ := by
  let K : AlmostComplexStructure ℂ := complexLineSmoothAlmostComplex.almostComplexStructureAt z
  have hK : K.toLinearMap =
      (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ).toLinearMap := by
    refine (complexLineSmoothAlmostComplex.almostComplexStructureAt_toLinearMap z).trans ?_
    exact congrArg ContinuousLinearMap.toLinearMap
      (SmoothAlmostComplexStructure.const_toEndomorphism_apply _ _ z)
  change K = AlmostComplexStructure.ofComplexModule ℂ
  refine AlmostComplexStructure.ext fun v : ℂ ↦ (congrArg (· v) hK).trans ?_
  rw [AlmostComplexStructure.ofComplexModule_apply]
  rfl

end ContinuousAndSmooth

/-! ### 3. The four structural properties of vertical linear almost complex structures -/

section VerticalLinearACS

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A field of continuous real-linear endomorphisms `J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)` is a
*vertical linear almost complex structure* over `U ⊆ ℂ` if for every `z ∈ U` and `w ∈ W`:
1. `J(z, w)² = -id`;
2. the bundle projection `(z, w) ↦ z` is `(J, i)`-holomorphic;
3. each vertical fiber `{0} × W` carries multiplication by `i`;
4. along the zero section `w = 0`, `J` restricts to multiplication by `i` on `ℂ × {0}`;
5. `J` is invariant under fiberwise `ℝˣ`-scaling `(z, w) ↦ (z, t • w)`. -/
structure IsVerticalLinearACSOn (J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)) (U : Set ℂ) : Prop where
  /-- Fiberwise almost complex condition `J(z, w)² = -id` over `U × W`. -/
  square_neg : ∀ z ∈ U, ∀ w v, J (z, w) (J (z, w) v) = -v
  /-- The projection `π(z, w) = z` is `(J, i)`-holomorphic. -/
  proj_holomorphic : ∀ z ∈ U, ∀ w v, (J (z, w) v).1 = Complex.I * v.1
  /-- Each vertical fiber `{0} × W` carries the standard complex structure `i`. -/
  vertical_apply : ∀ z ∈ U, ∀ w w', J (z, w) (0, w') = (0, Complex.I • w')
  /-- Along the zero section `w = 0`, `J` acts as `i` on the horizontal summand `ℂ × {0}`. -/
  zeroSection_apply : ∀ z ∈ U, ∀ v₁, J (z, 0) (v₁, 0) = (Complex.I * v₁, 0)
  /-- Invariance under fiberwise `ℝˣ`-scaling `(z, w) ↦ (z, t • w)`. -/
  scale_invariant : ∀ z ∈ U, ∀ w (t : ℝ), t ≠ 0 → ∀ v : ℂ × W,
    J (z, t • w) (v.1, t • v.2) = ((J (z, w) v).1, t • (J (z, w) v).2)

/-- A global vertical linear almost complex structure on `ℂ × W`. -/
def IsVerticalLinearACS (J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)) : Prop :=
  IsVerticalLinearACSOn J univ

@[simp, grind =]
theorem isVerticalLinearACS_iff {J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)} :
    IsVerticalLinearACS J ↔ IsVerticalLinearACSOn J univ :=
  Iff.rfl

/-- Unfolded characterization of `IsVerticalLinearACSOn`. -/
theorem isVerticalLinearACSOn_iff {J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)} {U : Set ℂ} :
    IsVerticalLinearACSOn J U ↔
      (∀ z ∈ U, ∀ w v, J (z, w) (J (z, w) v) = -v) ∧
      (∀ z ∈ U, ∀ w v, (J (z, w) v).1 = Complex.I * v.1) ∧
      (∀ z ∈ U, ∀ w w', J (z, w) (0, w') = (0, Complex.I • w')) ∧
      (∀ z ∈ U, ∀ v₁, J (z, 0) (v₁, 0) = (Complex.I * v₁, 0)) ∧
      (∀ z ∈ U, ∀ w (t : ℝ), t ≠ 0 → ∀ v : ℂ × W,
        J (z, t • w) (v.1, t • v.2) = ((J (z, w) v).1, t • (J (z, w) v).2)) :=
  ⟨fun h ↦ ⟨h.square_neg, h.proj_holomorphic, h.vertical_apply, h.zeroSection_apply,
      h.scale_invariant⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Restricting the base domain preserves `IsVerticalLinearACSOn`. -/
theorem IsVerticalLinearACSOn.mono {J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)} {U V : Set ℂ}
    (hJ : IsVerticalLinearACSOn J U) (hVU : V ⊆ U) : IsVerticalLinearACSOn J V where
  square_neg z hz := hJ.square_neg z (hVU hz)
  proj_holomorphic z hz := hJ.proj_holomorphic z (hVU hz)
  vertical_apply z hz := hJ.vertical_apply z (hVU hz)
  zeroSection_apply z hz := hJ.zeroSection_apply z (hVU hz)
  scale_invariant z hz := hJ.scale_invariant z (hVU hz)

/-- Along the zero section `w = 0`, any vertical linear almost complex structure coincides with the
standard product complex structure on all of `ℂ × W`. -/
theorem IsVerticalLinearACSOn.zeroSection_full {J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)} {U : Set ℂ}
    (hJ : IsVerticalLinearACSOn J U) {z : ℂ} (hz : z ∈ U) (v : ℂ × W) :
    J (z, 0) v = (Complex.I * v.1, Complex.I • v.2) := by
  have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, hJ.zeroSection_apply z hz v.1, hJ.vertical_apply z hz 0 v.2]
  ext <;> simp

/-- Every `linearCRCLM A` satisfies all vertical linear almost complex axioms on `U ⊆ ℂ`. -/
theorem isVerticalLinearACSOn_linearCRCLM (A : ℂ → W →L[ℝ] W) (U : Set ℂ) :
    IsVerticalLinearACSOn (linearCRCLM A) U where
  square_neg _ _ w v := linearCRCLM_apply_apply A (_, w) v
  proj_holomorphic _ _ _ _ := by simp [linearCRCLM_apply]
  vertical_apply _ _ _ _ := by simp
  zeroSection_apply _ _ _ := by simp
  scale_invariant z _ w t _ v := Prod.ext (by simp) <| by
    simp only [linearCRCLM_apply, map_smul, smul_add]
    rw [smul_comm Complex.I t v.2, smul_comm (2 * Complex.I * starRingEnd ℂ v.1) t (A z w)]

/-- Global form of `isVerticalLinearACSOn_linearCRCLM`. -/
theorem isVerticalLinearACS_linearCRCLM (A : ℂ → W →L[ℝ] W) :
    IsVerticalLinearACS (linearCRCLM A) :=
  isVerticalLinearACSOn_linearCRCLM A univ

/-- The bundle projection `π(z, w) = z` is `(J_A, i)`-holomorphic everywhere on `ℂ × W`. -/
theorem isJHolomorphicAt_fst_linearCRAlmostComplexField (A : ℂ → W →L[ℝ] W) (p : ℂ × W) :
    IsJHolomorphicAt (linearCRAlmostComplexField A)
      (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ) Prod.fst p :=
  isJHolomorphicAt_of_hasFDerivAt (ContinuousLinearMap.fst ℝ ℂ W).hasFDerivAt
    ((isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ by simp)

/-- Vertical scaling `(z, w) ↦ (z, t • w)` is `(J_A, J_A)`-holomorphic everywhere on `ℂ × W` for
every real scalar `t : ℝ`. -/
theorem isJHolomorphicAt_verticalScale_linearCRAlmostComplexField (A : ℂ → W →L[ℝ] W) (t : ℝ)
    (p : ℂ × W) :
    IsJHolomorphicAt (linearCRAlmostComplexField A) (linearCRAlmostComplexField A)
      (fun q : ℂ × W ↦ (q.1, t • q.2)) p := by
  let S : (ℂ × W) →L[ℝ] (ℂ × W) :=
    (ContinuousLinearMap.id ℝ ℂ).prodMap (t • ContinuousLinearMap.id ℝ W)
  refine isJHolomorphicAt_of_hasFDerivAt S.hasFDerivAt
    ((isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ ?_)
  have hS : ∀ q : ℂ × W, S q = (q.1, t • q.2) := fun _ ↦ rfl
  change S (linearCRAlmostComplexField A p v) = linearCRAlmostComplexField A (p.1, t • p.2) (S v)
  rw [hS, hS]
  exact Prod.ext (by simp) <| by
    simp only [linearCRAlmostComplexField_apply, map_smul, smul_add,
      smul_comm Complex.I t v.2, smul_comm (2 * Complex.I * starRingEnd ℂ v.1) t (A p.1 p.2)]

end VerticalLinearACS

/-! ### 4. Euler homogeneity, extraction, and exact classification bijection -/

section Classification

/-- **Euler's homogeneity lemma at the origin**: any map `f : E → F` between real normed spaces
that vanishes at `0`, is `ℝˣ`-homogeneous (`f (t • x) = t • f x` for all `t ≠ 0`), and has
Fréchet derivative `L` at `0` coincides everywhere with `L`. -/
theorem eq_fderiv_of_smul_hom {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F}
    (hf0 : f 0 = 0) (hhom : ∀ (t : ℝ), t ≠ 0 → ∀ x : E, f (t • x) = t • f x)
    (hdiff : HasFDerivAt f L 0) (x : E) :
    f x = L x := by
  have hhom_all : ∀ t : ℝ, f (t • x) = t • f x := fun t ↦
    if ht : t = 0 then by simp [ht, hf0] else hhom t ht x
  have hpath : HasDerivAt (fun t : ℝ ↦ t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have hdiff0 : HasFDerivAt f L ((0 : ℝ) • x) := by simpa only [zero_smul] using hdiff
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (t • x)) (L x) 0 := hdiff0.comp_hasDerivAt 0 hpath
  rw [funext hhom_all] at hcomp
  exact (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (f x) :
    HasDerivAt (fun t : ℝ ↦ t • f x) (f x) 0).unique hcomp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The raw fiberwise skew component `w ↦ (-i/2) • (J(z, w)(1, 0)).2` extracted from `J`. -/
def extractSkewComponent (J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)) (z : ℂ) (w : W) : W :=
  (-(2⁻¹ : ℂ) * Complex.I) • (J (z, w) (1, 0)).2

@[simp, grind =]
theorem extractSkewComponent_apply (J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)) (z : ℂ) (w : W) :
    extractSkewComponent J z w = (-(2⁻¹ : ℂ) * Complex.I) • (J (z, w) (1, 0)).2 :=
  rfl

/-- Extract the continuous real-linear endomorphism `Â(z) : W →L[ℝ] W` from `J` by differentiating
`w ↦ (-i/2) • (J(z, w)(1, 0)).2` at `w = 0`. -/
def extractLinearCROp (J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)) (z : ℂ) : W →L[ℝ] W :=
  fderiv ℝ (extractSkewComponent J z) 0

/-- Defining formula of `extractLinearCROp`. -/
theorem extractLinearCROp_def (J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)) (z : ℂ) :
    extractLinearCROp J z =
      fderiv ℝ (fun w : W ↦ (-(2⁻¹ : ℂ) * Complex.I) • (J (z, w) (1, 0)).2) 0 :=
  rfl

private lemma inv_two_mul_I_mul_two_mul_I : -(2⁻¹ : ℂ) * Complex.I * (2 * Complex.I) = 1 := by
  calc -(2⁻¹ : ℂ) * Complex.I * (2 * Complex.I)
      = -(2⁻¹ * 2 : ℂ) * (Complex.I * Complex.I) := by ring
    _ = -1 * (-1) := by rw [inv_mul_cancel₀ two_ne_zero, Complex.I_mul_I]
    _ = 1 := by ring

/-- Left inverse: `extractLinearCROp (linearCRCLM A) = A` unconditionally for every `A`. -/
@[simp, grind =]
theorem extractLinearCROp_linearCRCLM (A : ℂ → W →L[ℝ] W) :
    extractLinearCROp (linearCRCLM A) = A := by
  ext z w
  have hfun : extractSkewComponent (linearCRCLM A) z = fun u : W ↦ A z u := funext fun u ↦ by
    simp only [extractSkewComponent_apply, linearCRCLM_apply, smul_zero, map_one, mul_one,
      zero_add, smul_smul, inv_two_mul_I_mul_two_mul_I, one_smul]
  rw [extractLinearCROp, hfun, ContinuousLinearMap.fderiv]

/-- Pointwise injectivity of `A ↦ linearCRCLM A` at a fixed base point `z`. -/
theorem linearCRCLM_injective_at {A₁ A₂ : ℂ → W →L[ℝ] W} {z : ℂ}
    (h : ∀ w : W, linearCRCLM A₁ (z, w) = linearCRCLM A₂ (z, w)) : A₁ z = A₂ z := by
  ext w
  have h1 := congrArg (fun T : (ℂ × W) →L[ℝ] (ℂ × W) ↦ (T (1, 0)).2) (h w)
  simp only [linearCRCLM_apply, smul_zero, map_one, mul_one, zero_add] at h1
  simpa only [smul_smul, inv_two_mul_I_mul_two_mul_I, one_smul] using
    congrArg (fun u : W ↦ (-(2⁻¹ : ℂ) * Complex.I) • u) h1

/-- Global injectivity of `linearCRCLM`. -/
theorem linearCRCLM_injective : Function.Injective (linearCRCLM (W := W)) := fun _ _ h ↦
  funext fun z ↦ linearCRCLM_injective_at fun w ↦ congrFun h (z, w)

/-- **Right inverse (classification theorem)**: any endomorphism field `J` satisfying the vertical
linear almost complex axioms over `U` and fiberwise differentiable at `(z, 0)` equals
`linearCRCLM (extractLinearCROp J)` on the fiber over `z`. -/
theorem linearCRCLM_extractLinearCROp_eq {J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)} {U : Set ℂ}
    (hJ : IsVerticalLinearACSOn J U) {z : ℂ} (hz : z ∈ U)
    (hdiff : DifferentiableAt ℝ (fun w : W ↦ (J (z, w) (1, 0)).2) 0) (w : W) :
    linearCRCLM (extractLinearCROp J) (z, w) = J (z, w) := by
  let B : ℂ →ₗ[ℝ] W :=
    { toFun := fun v₁ ↦ (J (z, w) (v₁, 0)).2
      map_add' := fun u₁ u₂ ↦ by
        rw [show (u₁ + u₂, (0 : W)) = (u₁, 0) + (u₂, 0) from Prod.ext rfl (add_zero 0).symm,
          map_add, Prod.snd_add]
      map_smul' := fun r u₁ ↦ by
        rw [show (r • u₁, (0 : W)) = r • (u₁, 0) from Prod.ext rfl (smul_zero r).symm,
          map_smul, Prod.smul_snd, RingHom.id_apply] }
  have hB_anti : ∀ v₁ : ℂ, B (Complex.I * v₁) = -(Complex.I • B v₁) := fun v₁ ↦ by
    have hsq := congrArg Prod.snd (hJ.square_neg z hz w (v₁, 0))
    have h1 : J (z, w) (v₁, 0) = (Complex.I * v₁, B v₁) :=
      Prod.ext (hJ.proj_holomorphic z hz w (v₁, 0)) rfl
    have hsplit : (Complex.I * v₁, B v₁) = (Complex.I * v₁, 0) + (0, B v₁) := by ext <;> simp
    rw [h1, hsplit, map_add, hJ.vertical_apply z hz w (B v₁), Prod.snd_add, Prod.snd_neg] at hsq
    exact eq_neg_of_add_eq_zero_left (by simpa [B] using hsq)
  have hB_eq : ∀ v₁ : ℂ, B v₁ = (2 * Complex.I * starRingEnd ℂ v₁) • extractSkewComponent J z w :=
    fun v₁ ↦ by
      rw [antilinear_complex_apply_eq_conj_smul B hB_anti v₁, extractSkewComponent_apply, smul_smul]
      have hcoeff : 2 * Complex.I * starRingEnd ℂ v₁ * (-(2⁻¹ : ℂ) * Complex.I) =
          starRingEnd ℂ v₁ := by
        calc 2 * Complex.I * starRingEnd ℂ v₁ * (-(2⁻¹ : ℂ) * Complex.I)
            = -(2 * 2⁻¹ : ℂ) * (Complex.I * Complex.I) * starRingEnd ℂ v₁ := by ring
          _ = -1 * (-1) * starRingEnd ℂ v₁ := by rw [mul_inv_cancel₀ two_ne_zero, Complex.I_mul_I]
          _ = starRingEnd ℂ v₁ := by ring
      rw [hcoeff]; rfl
  have hf0 : extractSkewComponent J z 0 = 0 := by
    simp [extractSkewComponent_apply, hJ.zeroSection_apply z hz 1]
  have hhom : ∀ (t : ℝ), t ≠ 0 → ∀ u : W,
      extractSkewComponent J z (t • u) = t • extractSkewComponent J z u := fun t ht u ↦ by
    have hs := congrArg Prod.snd (hJ.scale_invariant z hz u t ht (1, 0))
    simp only [smul_zero] at hs
    simp only [extractSkewComponent_apply, hs, smul_comm _ t]
  have heuler : extractSkewComponent J z w = extractLinearCROp J z w :=
    eq_fderiv_of_smul_hom hf0 hhom (hdiff.const_smul (-(2⁻¹ : ℂ) * Complex.I)).hasFDerivAt w
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext
    (by simpa [linearCRCLM_apply] using (hJ.proj_holomorphic z hz w v).symm) ?_
  have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
  conv_rhs => rw [hv]
  rw [map_add, hJ.vertical_apply z hz w v.2, Prod.snd_add, add_comm]
  simp only [linearCRCLM_apply, ← heuler, ← hB_eq v.1]; rfl

/-- Pointwise existence and uniqueness of the linear Cauchy--Riemann endomorphism representing `J`
over a fiber `z ∈ U`. -/
theorem existsUnique_linearCRCLM_eq {J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)} {U : Set ℂ}
    (hJ : IsVerticalLinearACSOn J U) {z : ℂ} (hz : z ∈ U)
    (hdiff : DifferentiableAt ℝ (fun w : W ↦ (J (z, w) (1, 0)).2) 0) :
    ∃! L : W →L[ℝ] W, ∀ w : W, linearCRCLM (fun _ ↦ L) (z, w) = J (z, w) :=
  ⟨extractLinearCROp J z,
    fun w ↦ by simpa [linearCRCLM_def] using linearCRCLM_extractLinearCROp_eq hJ hz hdiff w,
    fun L hL ↦ linearCRCLM_injective_at (A₁ := fun _ ↦ L) (A₂ := extractLinearCROp J) (z := z)
      fun w ↦ (hL w).trans (linearCRCLM_extractLinearCROp_eq hJ hz hdiff w).symm⟩

/-- Regularity transfer for extraction: if `U ⊆ ℂ` is open and `J` is `C^{n+1}` on `U × W`, then
`extractLinearCROp J` is `C^n` on `U`. -/
theorem contDiffOn_extractLinearCROp {J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)} {U : Set ℂ}
    (hU : IsOpen U) {n : ℕ∞}
    (hJ : ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) J (U ×ˢ (univ : Set W))) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (extractLinearCROp J) U := by
  let F : ℂ × W → W := fun p ↦ (-(2⁻¹ : ℂ) * Complex.I) • (J p (1, 0)).2
  have hF : ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) F (U ×ˢ (univ : Set W)) :=
    contDiffOn_const.smul
      ((ContinuousLinearMap.snd ℝ ℂ W).contDiff.comp_contDiffOn (hJ.clm_apply contDiffOn_const))
  have hUopen : IsOpen (U ×ˢ (univ : Set W)) := hU.prod isOpen_univ
  have hDF : ContDiffOn ℝ (n : WithTop ℕ∞) (fderivWithin ℝ F (U ×ˢ (univ : Set W)))
      (U ×ˢ (univ : Set W)) := hF.fderivWithin hUopen.uniqueDiffOn (by norm_cast)
  let inrCLM : W →L[ℝ] (ℂ × W) := ContinuousLinearMap.inr ℝ ℂ W
  let postCLM : ((ℂ × W) →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) :=
    ContinuousLinearMap.compL ℝ W (ℂ × W) W |>.flip inrCLM
  refine (postCLM.contDiff.comp_contDiffOn
    (hDF.comp (contDiffOn_id.prodMk contDiffOn_const) fun z hz ↦ ⟨hz, mem_univ 0⟩)).congr
    fun z hz ↦ ?_
  have hFdiff : DifferentiableAt ℝ F (z, 0) :=
    (hF.differentiableOn (by simp)).differentiableAt (hUopen.mem_nhds ⟨hz, mem_univ 0⟩)
  have hinr : HasFDerivAt (fun w : W ↦ (z, w)) inrCLM 0 :=
    (ContinuousLinearMap.ext fun w ↦ by ext <;> simp [inrCLM] :
      (0 : W →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ W) = inrCLM) ▸
        ((hasFDerivAt_const z (0 : W)).prodMk (hasFDerivAt_id (0 : W)))
  have hslice : HasFDerivAt (extractSkewComponent J z) ((fderiv ℝ F (z, 0)).comp inrCLM) 0 :=
    hFdiff.hasFDerivAt.comp 0 hinr
  rw [extractLinearCROp, hslice.fderiv]
  change (fderiv ℝ F (z, 0)).comp inrCLM =
    postCLM (fderivWithin ℝ F (U ×ˢ (univ : Set W)) (z, 0))
  rw [fderivWithin_of_isOpen hUopen ⟨hz, mem_univ 0⟩]; rfl

/-- Smooth (`C^∞`) regularity transfer for extraction on any open set `U ⊆ ℂ`. -/
theorem contDiffOn_extractLinearCROp_infty {J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)} {U : Set ℂ}
    (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ J (U ×ˢ (univ : Set W))) :
    ContDiffOn ℝ ∞ (extractLinearCROp J) U := by
  have h : ((⊤ : ℕ∞) + 1 : ℕ∞) = ⊤ := by simp
  simpa [h] using contDiffOn_extractLinearCROp (n := ⊤) hU (by simpa [h] using hJ)

/-- Global smooth (`C^∞`) regularity transfer for extraction on `ℂ × W`. -/
theorem contDiff_extractLinearCROp {J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)} (hJ : ContDiff ℝ ∞ J) :
    ContDiff ℝ ∞ (extractLinearCROp J) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_extractLinearCROp_infty isOpen_univ (by simpa using hJ.contDiffOn)

/-- Open-domain characterization: on an open set `U ⊆ ℂ`, a smooth endomorphism field `J` on
`U × W` is a vertical linear almost complex structure if and only if it equals `linearCRCLM A` on
`U × W` for some smooth `A : ℂ → W →L[ℝ] W` on `U` (unique on `U`). -/
theorem isVerticalLinearACSOn_iff_exists_contDiffOn {J : ℂ × W → (ℂ × W) →L[ℝ] (ℂ × W)}
    {U : Set ℂ} (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ J (U ×ˢ (univ : Set W))) :
    IsVerticalLinearACSOn J U ↔
      ∃ A : ℂ → W →L[ℝ] W, ContDiffOn ℝ ∞ A U ∧
        ∀ z ∈ U, ∀ w : W, J (z, w) = linearCRCLM A (z, w) := by
  constructor
  · intro hV
    refine ⟨extractLinearCROp J, contDiffOn_extractLinearCROp_infty hU hJ, fun z hz w ↦ ?_⟩
    have hJdiff : DifferentiableAt ℝ J (z, 0) :=
      (hJ.differentiableOn (by simp)).differentiableAt
        ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ 0⟩)
    have hdiff_w : DifferentiableAt ℝ (fun u : W ↦ (J (z, u) (1, 0)).2) 0 :=
      (ContinuousLinearMap.snd ℝ ℂ W).differentiableAt.comp 0
        ((hJdiff.comp 0 ((differentiableAt_const z).prodMk differentiableAt_id)).clm_apply
          (differentiableAt_const (1, 0)))
    exact (linearCRCLM_extractLinearCROp_eq hV hz hdiff_w w).symm
  · rintro ⟨A, _, hEq⟩
    have hb := isVerticalLinearACSOn_linearCRCLM A U
    exact ⟨fun z hz w v ↦ by rw [hEq z hz w]; exact hb.square_neg z hz w v,
      fun z hz w v ↦ by rw [hEq z hz w]; exact hb.proj_holomorphic z hz w v,
      fun z hz w w' ↦ by rw [hEq z hz w]; exact hb.vertical_apply z hz w w',
      fun z hz v₁ ↦ by rw [hEq z hz 0]; exact hb.zeroSection_apply z hz v₁,
      fun z hz w t ht v ↦ by
        rw [hEq z hz (t • w), hEq z hz w]; exact hb.scale_invariant z hz w t ht v⟩

variable (W) in
/-- **Global smooth classification bijection**: smooth families `A : ℂ → W →L[ℝ] W` are in
canonical bijection with smooth almost complex structures on `ℂ × W` satisfying the vertical
linear axioms. -/
def linearCRSmoothEquiv :
    { A : ℂ → W →L[ℝ] W // ContDiff ℝ ∞ A } ≃
      { J : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ × W) (ℂ × W) //
          IsVerticalLinearACS (fun p ↦ J.toEndomorphism p) } where
  toFun A := ⟨linearCRSmoothAlmostComplex A.1 A.2, isVerticalLinearACS_linearCRCLM A.1⟩
  invFun J :=
    ⟨extractLinearCROp (fun p ↦ J.1.toEndomorphism p),
      contDiff_extractLinearCROp (SmoothAlmostComplexStructure.contDiff_toEndomorphism J.1)⟩
  left_inv A := Subtype.ext (extractLinearCROp_linearCRCLM A.1)
  right_inv J := Subtype.ext <| SmoothAlmostComplexStructure.ext fun p v ↦ by
    have hcd := SmoothAlmostComplexStructure.contDiff_toEndomorphism J.1
    have hdiff_w : DifferentiableAt ℝ (fun w : W ↦ (J.1.toEndomorphism (p.1, w) (1, 0)).2) 0 :=
      (ContinuousLinearMap.snd ℝ ℂ W).differentiableAt.comp 0
        (((hcd.differentiable (by simp) (p.1, 0)).comp 0
          ((differentiableAt_const p.1).prodMk differentiableAt_id)).clm_apply
            (differentiableAt_const (1, 0)))
    exact congrArg (fun T : (ℂ × W) →L[ℝ] (ℂ × W) ↦ T v)
      (linearCRCLM_extractLinearCROp_eq J.2 (mem_univ p.1) hdiff_w p.2)

@[simp]
theorem linearCRSmoothEquiv_apply (A : { A : ℂ → W →L[ℝ] W // ContDiff ℝ ∞ A }) :
    (linearCRSmoothEquiv W A).1 = linearCRSmoothAlmostComplex A.1 A.2 :=
  rfl

@[simp]
theorem linearCRSmoothEquiv_symm_apply
    (J : { J : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ × W) (ℂ × W) //
      IsVerticalLinearACS (fun p ↦ J.toEndomorphism p) }) :
    ((linearCRSmoothEquiv W).symm J).1 = extractLinearCROp (fun p ↦ J.1.toEndomorphism p) :=
  rfl

end Classification

/-! ### 5. Real Cauchy--Riemann operators and holomorphicity equivalence -/

section CauchyRiemannAndHolomorphicity

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The complex-antilinear derivative `∂̄ s (z) : ℂ →L[ℝ] W` of a map `s : ℂ → W`, defined by
`∂̄ s (z) v = ½ (ds_z v + i • ds_z (i v))`. -/
def dbarAt (s : ℂ → W) (z : ℂ) : ℂ →L[ℝ] W :=
  (2⁻¹ : ℝ) • (fderiv ℝ s z +
    Complex.I • (fderiv ℝ s z).comp (Complex.I • ContinuousLinearMap.id ℝ ℂ))

/-- Defining formula of `dbarAt`. -/
theorem dbarAt_def (s : ℂ → W) (z : ℂ) :
    dbarAt s z = (2⁻¹ : ℝ) • (fderiv ℝ s z +
      Complex.I • (fderiv ℝ s z).comp (Complex.I • ContinuousLinearMap.id ℝ ℂ)) :=
  rfl

@[simp, grind =]
theorem dbarAt_apply (s : ℂ → W) (z v : ℂ) :
    dbarAt s z v = (2⁻¹ : ℝ) • (fderiv ℝ s z v + Complex.I • fderiv ℝ s z (Complex.I * v)) :=
  rfl

/-- `dbarAt s z` is the complex-antilinear part of `fderiv ℝ s z`. -/
theorem dbarAt_toLinearMap_eq_complexAntilinearPart (s : ℂ → W) (z : ℂ) :
    (dbarAt s z).toLinearMap =
      complexAntilinearPart (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
        (AlmostComplexStructure.ofComplexModule W).toLinearMap (fderiv ℝ s z).toLinearMap := by
  ext v; simp [dbarAt_apply, complexAntilinearPart_apply]

/-- `dbarAt s z` is complex-antilinear: `∂̄ s (z) (i v) = -(i • ∂̄ s (z) v)`. -/
theorem dbarAt_apply_I (s : ℂ → W) (z v : ℂ) :
    dbarAt s z (Complex.I * v) = -(Complex.I • dbarAt s z v) := by
  simp only [dbarAt_apply, ← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, smul_add,
    smul_neg, smul_smul, neg_one_smul, smul_comm Complex.I (2⁻¹ : ℝ)]
  abel

/-- Every value of `dbarAt s z` is determined by its value at `1`:
`∂̄ s (z) v = conj v • ∂̄ s (z) 1`. -/
theorem dbarAt_apply_eq_conj_smul (s : ℂ → W) (z v : ℂ) :
    dbarAt s z v = (starRingEnd ℂ v) • dbarAt s z 1 :=
  antilinear_complex_apply_eq_conj_smul (dbarAt s z).toLinearMap (dbarAt_apply_I s z) v

@[simp]
theorem dbarAt_const (c : W) (z : ℂ) : dbarAt (fun _ : ℂ ↦ c) z = 0 := by
  ext v; simp [dbarAt_apply]

/-- Additivity of `dbarAt` on real-differentiable maps. -/
theorem dbarAt_add {s₁ s₂ : ℂ → W} {z : ℂ} (hs₁ : DifferentiableAt ℝ s₁ z)
    (hs₂ : DifferentiableAt ℝ s₂ z) :
    dbarAt (s₁ + s₂) z = dbarAt s₁ z + dbarAt s₂ z := by
  ext v; simp only [dbarAt_apply, fderiv_add hs₁ hs₂, add_apply, smul_add]; abel

/-- Leibniz rule for `dbarAt` with respect to real-valued functions `g : ℂ → ℝ`. -/
theorem dbarAt_leibniz_real {g : ℂ → ℝ} {s : ℂ → W} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hs : DifferentiableAt ℝ s z) (v : ℂ) :
    dbarAt (fun ζ ↦ g ζ • s ζ) z v =
      g z • dbarAt s z v +
        (2⁻¹ : ℝ) • (fderiv ℝ g z v • s z + fderiv ℝ g z (Complex.I * v) • Complex.I • s z) := by
  have hfd : fderiv ℝ (fun ζ ↦ g ζ • s ζ) z =
      g z • fderiv ℝ s z + (fderiv ℝ g z).smulRight (s z) :=
    (hg.hasFDerivAt.smul hs.hasFDerivAt).fderiv
  simp only [dbarAt_apply, hfd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_add, smul_comm Complex.I (g z), smul_comm Complex.I (fderiv ℝ g z _),
    smul_comm (2⁻¹ : ℝ) (g z)]
  abel

/-- A real-differentiable map `s : ℂ → W` is `ℂ`-differentiable at `z` if and only if
`dbarAt s z = 0`. -/
theorem dbarAt_eq_zero_iff_differentiableAt_complex {s : ℂ → W} {z : ℂ}
    (hs : DifferentiableAt ℝ s z) :
    dbarAt s z = 0 ↔ DifferentiableAt ℂ s z := by
  constructor
  · intro hd
    have hI : ∀ v : ℂ, fderiv ℝ s z (Complex.I * v) = Complex.I • fderiv ℝ s z v := fun v ↦ by
      have h0 : dbarAt s z v = 0 := congrArg (· v) hd
      simp only [dbarAt_apply, smul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h0
      have h1 := congrArg (Complex.I • ·) h0
      simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at h1
      exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h1)).symm
    let L : ℂ →L[ℂ] W :=
      { toLinearMap :=
          { toFun := fderiv ℝ s z
            map_add' := map_add (fderiv ℝ s z)
            map_smul' := fun c v ↦ by
              have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
              have hcv : c * v = c.re • v + c.im • (Complex.I * v) := by
                simp only [Complex.real_smul]
                calc c * v = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * v := by rw [← hc]
                  _ = (c.re : ℂ) * v + (c.im : ℂ) * (Complex.I * v) := by ring
              have hres : c • fderiv ℝ s z v =
                  c.re • fderiv ℝ s z v + c.im • (Complex.I • fderiv ℝ s z v) := by
                conv_lhs => rw [hc]
                rw [add_smul, mul_smul, complex_ofReal_smul, complex_ofReal_smul]
              simp only [smul_eq_mul, RingHom.id_apply]
              rw [hcv, map_add, map_smul, map_smul, hI v, hres] }
        cont := (fderiv ℝ s z).continuous }
    have hfn : (fun h ↦ s (z + h) - s z - L h) = (fun h ↦ s (z + h) - s z - fderiv ℝ s z h) := rfl
    have hlo : HasFDerivAt s L z := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, hfn]
      exact hasFDerivAt_iff_isLittleO_nhds_zero.mp hs.hasFDerivAt
    exact hlo.differentiableAt
  · intro hc
    ext v
    have hfd : fderiv ℝ s z = (fderiv ℂ s z).restrictScalars ℝ :=
      (hc.hasFDerivAt.restrictScalars ℝ).fderiv
    simp only [dbarAt_apply, hfd, ContinuousLinearMap.coe_restrictScalars', zero_apply]
    have hmul : fderiv ℂ s z (Complex.I * v) = Complex.I • fderiv ℂ s z v := by
      simpa [smul_eq_mul] using (fderiv ℂ s z).map_smul Complex.I v
    rw [hmul, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

/-- The real-linear Cauchy--Riemann operator `D_A(s)(z)(v) = ∂̄ s(z)(v) + conj(v) • A(z)(s(z))`
associated to `A : ℂ → W →L[ℝ] W`. -/
def linearCROperator (A : ℂ → W →L[ℝ] W) (s : ℂ → W) (z : ℂ) : ℂ →L[ℝ] W :=
  dbarAt s z +
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (A z (s z))).restrictScalars
      ℝ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- Defining formula of `linearCROperator`. -/
theorem linearCROperator_def (A : ℂ → W →L[ℝ] W) (s : ℂ → W) (z : ℂ) :
    linearCROperator A s z =
      dbarAt s z +
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (A z (s z))).restrictScalars
          ℝ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
  rfl

@[simp, grind =]
theorem linearCROperator_apply (A : ℂ → W →L[ℝ] W) (s : ℂ → W) (z v : ℂ) :
    linearCROperator A s z v = dbarAt s z v + (starRingEnd ℂ v) • A z (s z) :=
  rfl

/-- `linearCROperator A` is a `TauCeti.IsRealCauchyRiemannOperator` on the trivial complex vector
bundle `Bundle.Trivial ℂ W` over `(ℂ, i)`. -/
theorem isRealCauchyRiemannOperator_linearCROperator (A : ℂ → W →L[ℝ] W) :
    IsRealCauchyRiemannOperator (I := 𝓘(ℝ, ℂ)) (M := ℂ) (V := Bundle.Trivial ℂ W)
      W complexLineSmoothAlmostComplex (linearCROperator A) where
  isZeroOneForm s z := SmoothAlmostComplexStructure.isZeroOneForm_iff.2 fun v ↦ by
    let v0 : ℂ := v
    have hj : complexLineSmoothAlmostComplex z v0 = Complex.I * v0 :=
      complexLineSmoothAlmostComplex_apply z v0
    change linearCROperator A s z (complexLineSmoothAlmostComplex z v0) =
      -(Complex.I • linearCROperator A s z v0)
    rw [hj]
    simp only [linearCROperator_apply, dbarAt_apply_I, map_mul, Complex.conj_I, neg_mul,
      neg_smul, mul_smul, smul_add, neg_add]
  add {s₁ s₂ z} hs₁ hs₂ := by
    have hd₁ : DifferentiableAt ℝ s₁ z :=
      ((mdifferentiableAt_section 𝓘(ℝ, ℂ) (F := W) (E := Bundle.Trivial ℂ W) s₁ (b₀ := z)).1
        hs₁).differentiableAt
    have hd₂ : DifferentiableAt ℝ s₂ z :=
      ((mdifferentiableAt_section 𝓘(ℝ, ℂ) (F := W) (E := Bundle.Trivial ℂ W) s₂ (b₀ := z)).1
        hs₂).differentiableAt
    ext v
    let v0 : ℂ := v
    change linearCROperator A (s₁ + s₂) z v0 =
      linearCROperator A s₁ z v0 + linearCROperator A s₂ z v0
    simp only [linearCROperator_apply, dbarAt_add hd₁ hd₂, add_apply, Pi.add_apply, map_add,
      smul_add]; abel
  leibniz {s g z} hs hg := by
    have hds : DifferentiableAt ℝ s z :=
      ((mdifferentiableAt_section 𝓘(ℝ, ℂ) (F := W) (E := Bundle.Trivial ℂ W) s (b₀ := z)).1
        hs).differentiableAt
    have hdg : DifferentiableAt ℝ g z := hg.differentiableAt
    ext v
    let v0 : ℂ := v
    have hdbar_rhs : (complexLineSmoothAlmostComplex.dbarSMulRight g s z v : W) =
        (2⁻¹ : ℝ) • (fderiv ℝ g z v0 • (s z : W) +
          fderiv ℝ g z (Complex.I * v0) • Complex.I • (s z : W)) := by
      have hd0 := SmoothAlmostComplexStructure.dbarSMulRight_apply
        (j := complexLineSmoothAlmostComplex) g s z v
      have hjv : (complexLineSmoothAlmostComplex z v : ℂ) = Complex.I * v0 :=
        complexLineSmoothAlmostComplex_apply z v0
      have hm1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g z v = fderiv ℝ g z v0 := by
        rw [mfderiv_eq_fderiv]; rfl
      have hm2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g z (complexLineSmoothAlmostComplex z v) =
          fderiv ℝ g z (Complex.I * v0) := by
        rw [mfderiv_eq_fderiv]; exact congrArg (fderiv ℝ g z) hjv
      exact hd0.trans (congrArg ((2⁻¹ : ℝ) • ·)
        (congrArg₂ (· + ·) (congrArg (· • (s z : W)) hm1)
          (congrArg (· • Complex.I • (s z : W)) hm2)))
    change linearCROperator A (fun ζ ↦ g ζ • (s ζ : W)) z v0 =
      g z • linearCROperator A s z v0 +
        (complexLineSmoothAlmostComplex.dbarSMulRight g s z v : W)
    rw [hdbar_rhs, linearCROperator_apply, dbarAt_leibniz_real hdg hds v0,
      linearCROperator_apply, map_smul, smul_add, smul_comm (starRingEnd ℂ v0) (g z) (A z (s z))]
    module

/-- Conversely, when `W` is finite-dimensional over `ℝ`, every
`TauCeti.IsRealCauchyRiemannOperator` `D` on `Bundle.Trivial ℂ W → ℂ` agrees with
`linearCROperator A` on all differentiable sections for a unique `A : ℂ → W →L[ℝ] W`,
namely `A z w = D (fun _ ↦ w) z 1`. -/
theorem isRealCauchyRiemannOperator_eq_linearCROperator [FiniteDimensional ℝ W]
    {D : (Π z : ℂ, Bundle.Trivial ℂ W z) → Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ]
      Bundle.Trivial ℂ W z}
    (hD : IsRealCauchyRiemannOperator W complexLineSmoothAlmostComplex D) :
    ∃! A : ℂ → W →L[ℝ] W,
      ∀ (s : ℂ → W) (z : ℂ), DifferentiableAt ℝ s z → D s z = linearCROperator A s z := by
  have hD0 := isRealCauchyRiemannOperator_linearCROperator (0 : ℂ → W →L[ℝ] W)
  let diff0 : ∀ z : ℂ, W →L[ℝ] (ℂ →L[ℝ] W) := fun z ↦ hD.difference hD0 z
  let A : ℂ → W →L[ℝ] W := fun z ↦ (ContinuousLinearMap.apply ℝ W (1 : ℂ)).comp (diff0 z)
  have hA_apply : ∀ (z : ℂ) (w : W), A z w = diff0 z w 1 := fun _ _ ↦ rfl
  refine ⟨A, fun s z hs ↦ ?_, fun A' hA' ↦ funext fun z ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  · have hms := (mdifferentiableAt_section 𝓘(ℝ, ℂ) (F := W) (E := Bundle.Trivial ℂ W)
      (s : Π ζ : ℂ, Bundle.Trivial ℂ W ζ) (b₀ := z)).2 hs.mdifferentiableAt
    have heq := hD.eq_add_difference hD0 hms
    ext v
    let v0 : ℂ := v
    have hv : (D s z v : W) = linearCROperator 0 s z v0 + diff0 z (s z) v0 :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] Bundle.Trivial ℂ W z ↦ (L v : W)) heq
    have h01 : ∀ ζ : ℂ, diff0 z (s z) (Complex.I * ζ) = -(Complex.I • diff0 z (s z) ζ) :=
      fun ζ ↦ (congrArg (diff0 z (s z)) (complexLineSmoothAlmostComplex_apply z ζ)).symm.trans
        ((SmoothAlmostComplexStructure.isZeroOneForm_iff.1
          (hD.isZeroOneForm_difference hD0 z (s z))) ζ)
    have hdiff_v : diff0 z (s z) v0 = (starRingEnd ℂ v0) • A z (s z) := by
      rw [hA_apply]; exact antilinear_complex_apply_eq_conj_smul (diff0 z (s z)).toLinearMap h01 v0
    change (D s z v : W) = linearCROperator A s z v0
    rw [hv, linearCROperator_apply, linearCROperator_apply, Pi.zero_apply, zero_apply, smul_zero,
      add_zero, hdiff_v]
  · let oneT : TangentSpace 𝓘(ℝ, ℂ) z := (1 : ℂ)
    have hc : DifferentiableAt ℝ (fun _ : ℂ ↦ w) z := differentiableAt_const w
    have h1 : (D (fun _ ↦ w) z oneT : W) = linearCROperator A' (fun _ ↦ w) z 1 :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] Bundle.Trivial ℂ W z ↦ (L oneT : W))
        (hA' (fun _ ↦ w) z hc)
    have hmc := (mdifferentiableAt_section 𝓘(ℝ, ℂ) (F := W) (E := Bundle.Trivial ℂ W)
      ((fun _ : ℂ ↦ w) : Π ζ : ℂ, Bundle.Trivial ℂ W ζ) (b₀ := z)).2 hc.mdifferentiableAt
    have hd : A z w = (D (fun _ ↦ w) z oneT : W) - linearCROperator 0 (fun _ ↦ w) z 1 :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] Bundle.Trivial ℂ W z ↦ (L oneT : W))
        (hD.difference_apply hD0 hmc)
    have hA'w : linearCROperator A' (fun _ ↦ w) z 1 = A' z w := by simp [linearCROperator_apply]
    have h0w : linearCROperator (0 : ℂ → W →L[ℝ] W) (fun _ ↦ w) z 1 = 0 := by
      simp [linearCROperator_apply]
    rw [h0w, sub_zero] at hd
    exact (hd.trans (h1.trans hA'w)).symm

/-- **Holomorphicity equivalence (full one-form version)**: `ζ ↦ (φ ζ, s ζ)` is `J_A`-holomorphic
at `ζ` iff `φ` is `ℂ`-differentiable, `s` is `ℝ`-differentiable, and
`∂̄ s (ζ) v + conj(dφ_ζ v) • A (φ ζ) (s ζ) = 0` for all `v : ℂ`. -/
theorem isJHolomorphicAt_linearCRAlmostComplexField_iff (A : ℂ → W →L[ℝ] W)
    (φ : ℂ → ℂ) (s : ℂ → W) (ζ : ℂ) :
    IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (linearCRAlmostComplexField A) (fun z ↦ (φ z, s z)) ζ ↔
      DifferentiableAt ℂ φ ζ ∧ DifferentiableAt ℝ s ζ ∧
        ∀ v : ℂ, dbarAt s ζ v + starRingEnd ℂ (fderiv ℝ φ ζ v) • A (φ ζ) (s ζ) = 0 := by
  constructor
  · intro hhol
    have hφ_real : DifferentiableAt ℝ φ ζ := hhol.differentiableAt.fst
    have hs_real : DifferentiableAt ℝ s ζ := hhol.differentiableAt.snd
    have hcomm := fun v : ℂ ↦ hhol.fderiv_apply_commute (v := v)
    have hfd : fderiv ℝ (fun z ↦ (φ z, s z)) ζ = (fderiv ℝ φ ζ).prod (fderiv ℝ s ζ) :=
      (hφ_real.hasFDerivAt.prodMk hs_real.hasFDerivAt).fderiv
    have hφ_I : ∀ v : ℂ, fderiv ℝ φ ζ (Complex.I * v) = Complex.I * fderiv ℝ φ ζ v := fun v ↦ by
      simpa [hfd, AlmostComplexStructure.ofComplexModule_apply,
        linearCRAlmostComplexField_apply] using congrArg Prod.fst (hcomm v)
    have hφ_complex : DifferentiableAt ℂ φ ζ :=
      (dbarAt_eq_zero_iff_differentiableAt_complex hφ_real).1 <| ContinuousLinearMap.ext fun v ↦ by
        simp only [dbarAt_apply, hφ_I v, zero_apply, smul_eq_mul, ← mul_assoc, Complex.I_mul_I,
          neg_one_mul, add_neg_cancel, smul_zero]
    refine ⟨hφ_complex, hs_real, fun v ↦ ?_⟩
    have h2 := congrArg Prod.snd (hcomm v)
    simp only [hfd, ContinuousLinearMap.prod_apply, AlmostComplexStructure.ofComplexModule_apply,
      linearCRAlmostComplexField_apply, smul_eq_mul] at h2
    have hmul := congrArg (Complex.I • ·) h2
    simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul] at hmul
    have hcoeff : Complex.I * (2 * Complex.I * starRingEnd ℂ (fderiv ℝ φ ζ v)) =
        -(2 * starRingEnd ℂ (fderiv ℝ φ ζ v)) := by
      calc Complex.I * (2 * Complex.I * starRingEnd ℂ (fderiv ℝ φ ζ v))
          = 2 * (Complex.I * Complex.I) * starRingEnd ℂ (fderiv ℝ φ ζ v) := by ring
        _ = 2 * (-1) * starRingEnd ℂ (fderiv ℝ φ ζ v) := by rw [Complex.I_mul_I]
        _ = -(2 * starRingEnd ℂ (fderiv ℝ φ ζ v)) := by ring
    rw [hcoeff, neg_smul] at hmul
    have hsum : (fderiv ℝ s ζ v + Complex.I • fderiv ℝ s ζ (Complex.I * v)) +
        (2 * starRingEnd ℂ (fderiv ℝ φ ζ v)) • A (φ ζ) (s ζ) = 0 := by rw [hmul]; abel
    have hhalf := congrArg ((2⁻¹ : ℝ) • ·) hsum
    have h2term : (2⁻¹ : ℝ) • ((2 * starRingEnd ℂ (fderiv ℝ φ ζ v)) • A (φ ζ) (s ζ)) =
        starRingEnd ℂ (fderiv ℝ φ ζ v) • A (φ ζ) (s ζ) := by
      rw [← complex_ofReal_smul (2⁻¹ : ℝ), smul_smul]
      have hc : ((2⁻¹ : ℝ) : ℂ) * (2 * starRingEnd ℂ (fderiv ℝ φ ζ v)) =
          starRingEnd ℂ (fderiv ℝ φ ζ v) := by push_cast; ring
      rw [hc]
    rw [smul_add, smul_zero, h2term] at hhalf
    simpa only [dbarAt_apply] using hhalf
  · rintro ⟨hφ, hs, hcr⟩
    have hφ_real : DifferentiableAt ℝ φ ζ := hφ.restrictScalars ℝ
    refine isJHolomorphicAt_of_hasFDerivAt (hφ_real.hasFDerivAt.prodMk hs.hasFDerivAt)
      ((isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ ?_)
    have hφ_I : fderiv ℝ φ ζ (Complex.I * v) = Complex.I * fderiv ℝ φ ζ v := by
      have h0 : dbarAt φ ζ v = 0 :=
        congrArg (· v) ((dbarAt_eq_zero_iff_differentiableAt_complex hφ_real).2 hφ)
      simp only [dbarAt_apply, smul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
        smul_eq_mul] at h0
      have h1 := congrArg (Complex.I * ·) h0
      simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul, mul_zero] at h1
      linear_combination -h1
    refine Prod.ext (by simpa [AlmostComplexStructure.ofComplexModule_apply,
      linearCRAlmostComplexField_apply] using hφ_I) ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      AlmostComplexStructure.ofComplexModule_apply, linearCRAlmostComplexField_apply, smul_eq_mul]
    have hcr_v := hcr v
    rw [dbarAt_apply] at hcr_v
    have h2 := congrArg ((2 * Complex.I) • ·) hcr_v
    have hscale : (2 * Complex.I) • ((2⁻¹ : ℝ) •
        (fderiv ℝ s ζ v + Complex.I • fderiv ℝ s ζ (Complex.I * v))) =
        Complex.I • fderiv ℝ s ζ v - fderiv ℝ s ζ (Complex.I * v) := by
      rw [smul_comm (2 * Complex.I) (2⁻¹ : ℝ), ← complex_ofReal_smul, smul_smul]
      have hc : ((2⁻¹ : ℝ) : ℂ) * (2 * Complex.I) = Complex.I := by push_cast; ring
      rw [hc, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, ← sub_eq_add_neg]
    rw [smul_add, hscale, smul_smul, smul_zero] at h2
    exact (sub_eq_zero.mp (by rw [← h2]; abel)).symm

/-- **Holomorphicity equivalence (single-vector version)**: evaluating at `v = 1`, `ζ ↦ (φ ζ, s ζ)`
is `J_A`-holomorphic at `ζ` iff `φ` is `ℂ`-differentiable, `s` is `ℝ`-differentiable, and
`∂̄ s (ζ) 1 + conj(φ'(ζ)) • A (φ ζ) (s ζ) = 0`. -/
theorem isJHolomorphicAt_linearCRAlmostComplexField_iff_one (A : ℂ → W →L[ℝ] W)
    (φ : ℂ → ℂ) (s : ℂ → W) (ζ : ℂ) :
    IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (linearCRAlmostComplexField A) (fun z ↦ (φ z, s z)) ζ ↔
      DifferentiableAt ℂ φ ζ ∧ DifferentiableAt ℝ s ζ ∧
        dbarAt s ζ 1 + starRingEnd ℂ (deriv φ ζ) • A (φ ζ) (s ζ) = 0 := by
  rw [isJHolomorphicAt_linearCRAlmostComplexField_iff]
  refine and_congr_right fun hφ ↦ and_congr_right fun _ ↦ ?_
  have hfderiv_φ : ∀ v : ℂ, fderiv ℝ φ ζ v = deriv φ ζ * v := fun v ↦ by
    have h := (hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    simp [h, mul_comm]
  exact ⟨fun h ↦ by simpa [hfderiv_φ 1] using h 1, fun h1 v ↦ by
    rw [dbarAt_apply_eq_conj_smul s ζ v, hfderiv_φ v, map_mul, mul_comm (starRingEnd ℂ (deriv φ ζ)),
      mul_smul, ← smul_add, h1, smul_zero]⟩

/-- **Section specialization**: `z ↦ (z, s z)` is `J_A`-holomorphic at `z` iff `s` is
`ℝ`-differentiable at `z` and `linearCROperator A s z = 0`. -/
theorem isJHolomorphicAt_graph_linearCRAlmostComplexField_iff (A : ℂ → W →L[ℝ] W)
    (s : ℂ → W) (z : ℂ) :
    IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (linearCRAlmostComplexField A) (fun ζ ↦ (ζ, s ζ)) z ↔
      DifferentiableAt ℝ s z ∧ linearCROperator A s z = 0 := by
  rw [isJHolomorphicAt_linearCRAlmostComplexField_iff]
  exact ⟨fun ⟨_, hs, hcr⟩ ↦ ⟨hs, ContinuousLinearMap.ext fun v ↦ by
      simpa [linearCROperator_apply] using hcr v⟩,
    fun ⟨hs, hD⟩ ↦ ⟨differentiableAt_id, hs, fun v ↦ by
      simpa [linearCROperator_apply] using congrArg (· v) hD⟩⟩

/-- **Manifold-level pseudoholomorphicity equivalence**: for smooth `A`, `ζ ↦ (φ ζ, s ζ)` is
pseudoholomorphic for `(complexLineSmoothAlmostComplex, linearCRSmoothAlmostComplex A hA)` at `ζ`
iff `φ` is `ℂ`-differentiable, `s` is `ℝ`-differentiable, and
`∂̄ s (ζ) 1 + conj(φ'(ζ)) • A (φ ζ) (s ζ) = 0`. -/
theorem isPseudoholomorphicAt_linearCRSmoothAlmostComplex_iff {A : ℂ → W →L[ℝ] W}
    (hA : ContDiff ℝ ∞ A) (φ : ℂ → ℂ) (s : ℂ → W) (ζ : ℂ) :
    IsPseudoholomorphicAt complexLineSmoothAlmostComplex (linearCRSmoothAlmostComplex A hA)
      (fun z ↦ (φ z, s z)) ζ ↔
      DifferentiableAt ℂ φ ζ ∧ DifferentiableAt ℝ s ζ ∧
        dbarAt s ζ 1 + starRingEnd ℂ (deriv φ ζ) • A (φ ζ) (s ζ) = 0 := by
  rw [isPseudoholomorphicAt_iff_isJHolomorphicAt,
    funext complexLineSmoothAlmostComplex_almostComplexStructureAt,
    funext (linearCRSmoothAlmostComplex_almostComplexStructureAt A hA)]
  exact isJHolomorphicAt_linearCRAlmostComplexField_iff_one A φ s ζ

end CauchyRiemannAndHolomorphicity

/-! ### 6. Complex gauge equivariance -/

section GaugeEquivariance

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The bundle automorphism `(z, w) ↦ (z, g(z) w)` induced by `g : ℂ → (W ≃L[ℂ] W)`. -/
def linearCRGaugeMap (g : ℂ → (W ≃L[ℂ] W)) (p : ℂ × W) : ℂ × W :=
  (p.1, g p.1 p.2)

@[simp, grind =]
theorem linearCRGaugeMap_apply (g : ℂ → (W ≃L[ℂ] W)) (p : ℂ × W) :
    linearCRGaugeMap g p = (p.1, g p.1 p.2) :=
  rfl

/-- The complex gauge action on zero-order real-linear Cauchy--Riemann terms:
`(g · A)(z) = g(z) ∘ A(z) ∘ g(z)⁻¹ - (∂̄ g)_z(1) ∘ g(z)⁻¹`. -/
def linearCRGaugeTransform (g : ℂ → (W ≃L[ℂ] W)) (A : ℂ → W →L[ℝ] W) (z : ℂ) : W →L[ℝ] W :=
  (((g z : W →L[ℂ] W).restrictScalars ℝ).comp (A z) -
    (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1).restrictScalars ℝ).comp
      (((g z).symm : W →L[ℂ] W).restrictScalars ℝ)

/-- Defining formula of `linearCRGaugeTransform`. -/
theorem linearCRGaugeTransform_def (g : ℂ → (W ≃L[ℂ] W)) (A : ℂ → W →L[ℝ] W) (z : ℂ) :
    linearCRGaugeTransform g A z =
      (((g z : W →L[ℂ] W).restrictScalars ℝ).comp (A z) -
        (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1).restrictScalars ℝ).comp
          (((g z).symm : W →L[ℂ] W).restrictScalars ℝ) :=
  rfl

@[simp, grind =]
theorem linearCRGaugeTransform_apply (g : ℂ → (W ≃L[ℂ] W)) (A : ℂ → W →L[ℝ] W) (z : ℂ) (w : W) :
    linearCRGaugeTransform g A z w =
      g z (A z ((g z).symm w)) - (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1) ((g z).symm w) :=
  rfl

private lemma hasFDerivAt_linearCRGaugeMap {g : ℂ → (W ≃L[ℂ] W)} {z : ℂ}
    (hg : DifferentiableAt ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z) (w : W) :
    HasFDerivAt (linearCRGaugeMap g)
      ((ContinuousLinearMap.fst ℝ ℂ W).prod
        (((g z : W →L[ℂ] W).restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ ℂ W) +
          (((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).comp
            (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z)).comp
              (ContinuousLinearMap.fst ℝ ℂ W)).flip w)) (z, w) := by
  have hg1 : HasFDerivAt (fun ζ : ℂ ↦ ((g ζ : W →L[ℂ] W).restrictScalars ℝ))
      ((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).comp
        (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z)) z :=
    (ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).hasFDerivAt.comp z hg.hasFDerivAt
  have hg_real : HasFDerivAt (fun p : ℂ × W ↦ ((g p.1 : W →L[ℂ] W).restrictScalars ℝ))
      (((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).comp
        (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z)).comp (ContinuousLinearMap.fst ℝ ℂ W)) (z, w) :=
    hg1.comp (z, w) (f := ContinuousLinearMap.fst ℝ ℂ W) (ContinuousLinearMap.fst ℝ ℂ W).hasFDerivAt
  exact (ContinuousLinearMap.fst ℝ ℂ W).hasFDerivAt.prodMk
    (hg_real.clm_apply (ContinuousLinearMap.snd ℝ ℂ W).hasFDerivAt)

private lemma fderiv_gauge_I_sub_I_smul (g : ℂ → (W ≃L[ℂ] W)) (z v : ℂ) (w : W) :
    (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z (Complex.I * v)) w -
        Complex.I • (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z v) w =
      -((2 * Complex.I * starRingEnd ℂ v) • (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1) w) := by
  have hd : (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z v) w =
      (starRingEnd ℂ v) • (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1) w := by
    rw [dbarAt_apply_eq_conj_smul (fun ζ ↦ (g ζ : W →L[ℂ] W)) z v]; rfl
  have h1 : (2 * Complex.I) • (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z v) w =
      Complex.I • (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z v) w -
        (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z (Complex.I * v)) w := by
    rw [dbarAt_apply]; simp only [smul_apply, add_apply]
    rw [smul_comm (2 * Complex.I) (2⁻¹ : ℝ), ← complex_ofReal_smul, smul_smul]
    have hc : ((2⁻¹ : ℝ) : ℂ) * (2 * Complex.I) = Complex.I := by push_cast; ring
    rw [hc, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, ← sub_eq_add_neg]
  rw [hd, smul_smul] at h1; rw [h1, neg_sub]

/-- **Complex gauge equivariance (exact characterization)**: for a family `g : ℂ → (W ≃L[ℂ] W)`
real-differentiable at `z`, `(ζ, w) ↦ (ζ, g(ζ) w)` is `(J_{A₁}, J_{A₂})`-holomorphic along the
fiber over `z` iff `A₂ z = linearCRGaugeTransform g A₁ z`. -/
theorem isJHolomorphicAt_linearCRGaugeMap_iff {g : ℂ → (W ≃L[ℂ] W)} {A₁ A₂ : ℂ → W →L[ℝ] W}
    {z : ℂ} (hg : DifferentiableAt ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z) :
    (∀ w : W, IsJHolomorphicAt (linearCRAlmostComplexField A₁) (linearCRAlmostComplexField A₂)
        (linearCRGaugeMap g) (z, w)) ↔
      A₂ z = linearCRGaugeTransform g A₁ z := by
  constructor
  · intro hhol
    ext w'
    let w : W := (g z).symm w'
    have hw : g z w = w' := (g z).apply_symm_apply w'
    have hcomm := congrArg Prod.snd ((hhol w).fderiv_apply_commute (v := (1, 0)))
    rw [(hasFDerivAt_linearCRGaugeMap hg w).fderiv] at hcomm
    simp only [linearCRAlmostComplexField_apply, linearCRGaugeMap_apply, smul_zero, map_one,
      mul_one, zero_add, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_restrict_scalarsL',
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe, map_zero,
      map_smul, hw] at hcomm
    have hdisc := fderiv_gauge_I_sub_I_smul g z 1 w
    simp only [mul_one, map_one] at hdisc
    have hdiff : (2 * Complex.I) • A₂ z w' =
        (2 * Complex.I) • (g z (A₁ z w) - (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1) w) := by
      have hsub : (2 * Complex.I) • A₂ z w' - (2 * Complex.I) • g z (A₁ z w) =
          (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z Complex.I) w -
            Complex.I • (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1) w := by
        calc (2 * Complex.I) • A₂ z w' - (2 * Complex.I) • g z (A₁ z w)
            = (Complex.I • (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1) w +
                (2 * Complex.I) • A₂ z w') -
                (Complex.I • (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1) w +
                (2 * Complex.I) • g z (A₁ z w)) := by abel
          _ = ((2 * Complex.I) • g z (A₁ z w) +
                (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z Complex.I) w) -
                (Complex.I • (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1) w +
                (2 * Complex.I) • g z (A₁ z w)) := by rw [← hcomm]
          _ = _ := by abel
      rw [hdisc] at hsub; rw [smul_sub]
      exact eq_sub_of_add_eq (eq_of_sub_eq_zero (by rw [← neg_eq_iff_eq_neg.mpr hsub]; abel))
    simpa only [smul_smul, inv_two_mul_I_mul_two_mul_I, one_smul, linearCRGaugeTransform_apply,
      w] using congrArg (fun u : W ↦ (-(2⁻¹ : ℂ) * Complex.I) • u) hdiff
  · intro hA₂ w
    refine isJHolomorphicAt_of_hasFDerivAt (hasFDerivAt_linearCRGaugeMap hg w)
      ((isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ Prod.ext (by simp) ?_)
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_restrict_scalarsL',
      ContinuousLinearMap.coe_restrictScalars', linearCRAlmostComplexField_apply,
      linearCRGaugeMap_apply, map_add, map_smul, smul_add, ContinuousLinearEquiv.coe_coe,
      hA₂, linearCRGaugeTransform_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hgoal : (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z (Complex.I * v.1)) w =
        Complex.I • (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z v.1) w -
          (2 * Complex.I * starRingEnd ℂ v.1) • (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1) w :=
      sub_eq_iff_eq_add.mp (fderiv_gauge_I_sub_I_smul g z v.1 w) |>.trans (by abel)
    rw [smul_sub, hgoal]; abel

/-- Forward complex gauge equivariance: `(ζ, w) ↦ (ζ, g(ζ) w)` is
`(J_A, J_{g · A})`-holomorphic at `(z, w)`. -/
theorem isJHolomorphicAt_linearCRGaugeMap {g : ℂ → (W ≃L[ℂ] W)} (A : ℂ → W →L[ℝ] W)
    {z : ℂ} (hg : DifferentiableAt ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z) (w : W) :
    IsJHolomorphicAt (linearCRAlmostComplexField A)
      (linearCRAlmostComplexField (linearCRGaugeTransform g A))
      (linearCRGaugeMap g) (z, w) :=
  (isJHolomorphicAt_linearCRGaugeMap_iff hg).2 rfl w

private lemma dbarAt_gauge_apply {g : ℂ → (W ≃L[ℂ] W)} {s : ℂ → W} {z : ℂ}
    (hg : DifferentiableAt ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z) (hs : DifferentiableAt ℝ s z)
    (v : ℂ) :
    dbarAt (fun ζ ↦ g ζ (s ζ)) z v =
      g z (dbarAt s z v) + (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z v) (s z) := by
  have hg_real : HasFDerivAt (fun ζ ↦ ((g ζ : W →L[ℂ] W).restrictScalars ℝ))
      ((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).comp
        (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z)) z :=
    (ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).hasFDerivAt.comp z hg.hasFDerivAt
  have hgs : fderiv ℝ (fun ζ ↦ g ζ (s ζ)) z =
      ((g z : W →L[ℂ] W).restrictScalars ℝ).comp (fderiv ℝ s z) +
        ((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).comp
          (fderiv ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z)).flip (s z) :=
    (hg_real.clm_apply hs.hasFDerivAt).fderiv
  have hr : ∀ u : W, g z ((2⁻¹ : ℝ) • u) = (2⁻¹ : ℝ) • g z u :=
    fun u ↦ (g z).toLinearEquiv.map_smul _ _
  have hc : ∀ u : W, g z (Complex.I • u) = Complex.I • g z u := fun u ↦ (g z).map_smul _ _
  simp only [dbarAt_apply, hgs, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_restrict_scalarsL',
    ContinuousLinearMap.coe_restrictScalars', smul_apply, map_add, smul_add,
    ContinuousLinearEquiv.coe_coe, hr, hc]
  abel

/-- **Operator gauge conjugation**: for differentiable `g` and `s`, the real Cauchy--Riemann
operator transforms by `D_{g · A}(g · s) = g · D_A(s)`. -/
theorem linearCROperator_gauge_equiv {g : ℂ → (W ≃L[ℂ] W)} (A : ℂ → W →L[ℝ] W)
    {s : ℂ → W} {z : ℂ} (hg : DifferentiableAt ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) z)
    (hs : DifferentiableAt ℝ s z) (v : ℂ) :
    linearCROperator (linearCRGaugeTransform g A) (fun ζ ↦ g ζ (s ζ)) z v =
      g z (linearCROperator A s z v) := by
  have hdbar_g : (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z v) (s z) =
      (starRingEnd ℂ v) • (dbarAt (fun ζ ↦ (g ζ : W →L[ℂ] W)) z 1) (s z) := by
    rw [dbarAt_apply_eq_conj_smul (fun ζ ↦ (g ζ : W →L[ℂ] W)) z v]; rfl
  simp only [linearCROperator_apply, dbarAt_gauge_apply hg hs v, hdbar_g,
    linearCRGaugeTransform_apply, ContinuousLinearEquiv.symm_apply_apply, map_add, map_smul,
    smul_sub]
  abel

/-- Identity gauge transformation fixes every `A`. -/
@[simp]
theorem linearCRGaugeTransform_refl (A : ℂ → W →L[ℝ] W) :
    linearCRGaugeTransform (fun _ ↦ ContinuousLinearEquiv.refl ℂ W) A = A :=
  funext fun _ ↦ ContinuousLinearMap.ext fun w ↦ by simp [linearCRGaugeTransform_apply]

/-- Composition law (left group action) for complex gauge transformations. -/
theorem linearCRGaugeTransform_trans {g₁ g₂ : ℂ → (W ≃L[ℂ] W)} (A : ℂ → W →L[ℝ] W) {z : ℂ}
    (hg₁ : DifferentiableAt ℝ (fun ζ ↦ (g₁ ζ : W →L[ℂ] W)) z)
    (hg₂ : DifferentiableAt ℝ (fun ζ ↦ (g₂ ζ : W →L[ℂ] W)) z) :
    linearCRGaugeTransform (fun ζ ↦ (g₁ ζ).trans (g₂ ζ)) A z =
      linearCRGaugeTransform g₂ (linearCRGaugeTransform g₁ A) z := by
  have h12_diff : DifferentiableAt ℝ
      (fun ζ ↦ (((g₁ ζ).trans (g₂ ζ) : W ≃L[ℂ] W) : W →L[ℂ] W)) z := by
    let compB : IsBoundedBilinearMap ℝ
        (fun p : (W →L[ℂ] W) × (W →L[ℂ] W) ↦ p.1.comp p.2) :=
      { add_left := fun _ _ _ ↦ ContinuousLinearMap.add_comp _ _ _
        smul_left := fun _ _ _ ↦ ContinuousLinearMap.smul_comp _ _ _
        add_right := fun _ _ _ ↦ ContinuousLinearMap.comp_add _ _ _
        smul_right := fun _ _ _ ↦ ContinuousLinearMap.comp_smul _ _ _
        bound := ⟨1, zero_lt_one, fun f₁ f₂ ↦ by
          simpa only [one_mul] using ContinuousLinearMap.opNorm_comp_le f₁ f₂⟩ }
    exact (compB.hasFDerivAt (g₂ z, g₁ z)).differentiableAt.comp z (hg₂.prodMk hg₁)
  symm
  refine (isJHolomorphicAt_linearCRGaugeMap_iff
    (A₁ := A) (A₂ := linearCRGaugeTransform g₂ (linearCRGaugeTransform g₁ A)) h12_diff).1
    fun w ↦ ?_
  have h1 := isJHolomorphicAt_linearCRGaugeMap A hg₁ w
  have h2 : IsJHolomorphicAt (linearCRAlmostComplexField (linearCRGaugeTransform g₁ A))
      (linearCRAlmostComplexField (linearCRGaugeTransform g₂ (linearCRGaugeTransform g₁ A)))
      (linearCRGaugeMap g₂) (linearCRGaugeMap g₁ (z, w)) :=
    isJHolomorphicAt_linearCRGaugeMap (linearCRGaugeTransform g₁ A) hg₂ (g₁ z w)
  exact h2.comp h1

/-- Smoothness preservation: if `g` and `g⁻¹` are `C^∞` on an open set `U ⊆ ℂ` and `A` is `C^∞`
on `U`, then `linearCRGaugeTransform g A` is `C^∞` on `U`. -/
theorem contDiffOn_linearCRGaugeTransform {g : ℂ → (W ≃L[ℂ] W)} {A : ℂ → W →L[ℝ] W} {U : Set ℂ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ (fun ζ ↦ (g ζ : W →L[ℂ] W)) U)
    (hg_inv : ContDiffOn ℝ ∞ (fun ζ ↦ ((g ζ).symm : W →L[ℂ] W)) U)
    (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (linearCRGaugeTransform g A) U := by
  have hg_real : ContDiffOn ℝ ∞ (fun ζ ↦ ((g ζ : W →L[ℂ] W).restrictScalars ℝ)) U :=
    (ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).contDiff.comp_contDiffOn hg
  have hg_inv_real : ContDiffOn ℝ ∞ (fun ζ ↦ (((g ζ).symm : W →L[ℂ] W).restrictScalars ℝ)) U :=
    (ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).contDiff.comp_contDiffOn hg_inv
  have hDg : ContDiffOn ℝ ∞ (fderivWithin ℝ (fun ζ ↦ (g ζ : W →L[ℂ] W)) U) U :=
    hg.fderivWithin hU.uniqueDiffOn (by simp)
  have h1 : ContDiffOn ℝ ∞
      (fun ζ ↦ (2⁻¹ : ℝ) • ((fderivWithin ℝ (fun ξ ↦ (g ξ : W →L[ℂ] W)) U ζ) 1 +
        Complex.I • (fderivWithin ℝ (fun ξ ↦ (g ξ : W →L[ℂ] W)) U ζ) Complex.I)) U :=
    (contDiffOn_const (c := (2⁻¹ : ℝ))).smul
      ((hDg.clm_apply (contDiffOn_const (c := (1 : ℂ)))).add
        ((contDiffOn_const (c := Complex.I)).smul
          (hDg.clm_apply (contDiffOn_const (c := Complex.I)))))
  have hdbar_g : ContDiffOn ℝ ∞ (fun ζ ↦ dbarAt (fun ξ ↦ (g ξ : W →L[ℂ] W)) ζ 1) U :=
    h1.congr fun z hz ↦ by
      simp only [dbarAt_apply, fderivWithin_of_isOpen hU hz, mul_one]
  exact ((hg_real.clm_comp hA).sub
    ((ContinuousLinearMap.restrictScalarsL ℂ W W ℝ ℝ).contDiff.comp_contDiffOn hdbar_g)).clm_comp
      hg_inv_real

end GaugeEquivariance

/-! ### 7. Nontrivial positive and negative witnesses on `ℂ × ℂ` -/

section Witnesses

/-- Constant complex-conjugation zero-order operator `Â(z)(w) = conj(w)` on `ℂ × ℂ`. -/
def conjLinearCROp : ℂ → ℂ →L[ℝ] ℂ := fun _ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp, grind =]
theorem conjLinearCROp_apply (z w : ℂ) : conjLinearCROp z w = starRingEnd ℂ w := rfl

/-- `conjLinearCROp` is smooth on `ℂ`. -/
theorem contDiff_conjLinearCROp : ContDiff ℝ ∞ conjLinearCROp := contDiff_const

/-- The smooth vertical linear almost complex structure on `ℂ × ℂ` associated to `conjLinearCROp`
is genuinely non-standard (distinct from `stdProdComplexCLM ℂ` at `(0, 1)`). -/
theorem linearCRCLM_conjLinearCROp_ne_std :
    linearCRCLM conjLinearCROp (0, 1) ≠ stdProdComplexCLM ℂ := fun h ↦ by
  have h1 := congrArg (fun T : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) ↦ (T (1, 0)).2) h
  simp [linearCRCLM_apply, stdProdComplexCLM_apply, Complex.I_ne_zero] at h1

/-- The real-valued exponential section `s(z) = exp(-2 Re z)` on `ℂ`. -/
def expNegTwoRe (z : ℂ) : ℂ := ((Real.exp (-2 * z.re) : ℝ) : ℂ)

@[simp, grind =]
theorem expNegTwoRe_apply (z : ℂ) : expNegTwoRe z = ((Real.exp (-2 * z.re) : ℝ) : ℂ) := rfl

/-- `expNegTwoRe` is real-differentiable everywhere, with derivative
`v ↦ (-2 * v.re) * exp(-2 Re z)`. -/
theorem hasFDerivAt_expNegTwoRe (z : ℂ) :
    HasFDerivAt expNegTwoRe
      (Complex.ofRealCLM.comp (ContinuousLinearMap.smulRight
        ((-2 : ℝ) • Complex.reCLM) (Real.exp (-2 * z.re)))) z := by
  have h1 : HasFDerivAt (fun ζ : ℂ ↦ -2 * ζ.re) ((-2 : ℝ) • Complex.reCLM) z := by
    simpa [smul_apply] using (Complex.reCLM.hasFDerivAt (x := z)).const_mul (-2 : ℝ)
  have hexp := (Real.hasDerivAt_exp (-2 * z.re)).comp_hasFDerivAt z h1
  have hclm : Real.exp (-2 * z.re) • ((-2 : ℝ) • Complex.reCLM) =
      ContinuousLinearMap.smulRight ((-2 : ℝ) • Complex.reCLM) (Real.exp (-2 * z.re)) := by
    ext v; simp [mul_comm]
  rw [show Real.exp ∘ (fun ζ : ℂ ↦ -2 * ζ.re) = fun ζ : ℂ ↦ Real.exp (-2 * ζ.re) from rfl,
    hclm] at hexp
  exact Complex.ofRealCLM.hasFDerivAt.comp z hexp

/-- Positive nontrivial witness: the graph `z ↦ (z, exp(-2 Re z))` is globally
`J_{conj}`-holomorphic on `ℂ`. -/
theorem isJHolomorphic_graph_expNegTwoRe :
    IsJHolomorphic (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (linearCRAlmostComplexField conjLinearCROp) (fun z ↦ (z, expNegTwoRe z)) := by
  rw [isJHolomorphic_iff]; intro z
  rw [isJHolomorphicAt_graph_linearCRAlmostComplexField_iff]
  have hd := hasFDerivAt_expNegTwoRe z
  refine ⟨hd.differentiableAt, ContinuousLinearMap.ext fun v ↦ ?_⟩
  simp only [linearCROperator_apply, dbarAt_apply, hd.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, Complex.reCLM_apply,
    Complex.ofRealCLM_apply, conjLinearCROp_apply, expNegTwoRe_apply, Complex.conj_ofReal,
    zero_apply, smul_eq_mul]
  have hre : (Complex.I * v).re = -v.im := by simp
  have hconj : starRingEnd ℂ v = (v.re : ℂ) - Complex.I * (v.im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hre, hconj, Complex.real_smul]; push_cast; ring

/-- `expNegTwoRe` is not `ℂ`-differentiable at `0`, confirming that
`isJHolomorphic_graph_expNegTwoRe` is not a trivial holomorphic section. -/
theorem not_differentiableAt_complex_expNegTwoRe : ¬ DifferentiableAt ℂ expNegTwoRe 0 := fun hc ↦ by
  have hd := (hasFDerivAt_expNegTwoRe 0).differentiableAt
  have h0 := congrArg (· (1 : ℂ)) ((dbarAt_eq_zero_iff_differentiableAt_complex hd).2 hc)
  simp only [dbarAt_apply, (hasFDerivAt_expNegTwoRe 0).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, Complex.reCLM_apply,
    Complex.ofRealCLM_apply, Complex.zero_re, mul_zero, Real.exp_zero, Complex.one_re,
    Complex.I_re, mul_one, zero_apply, Complex.real_smul, smul_eq_mul] at h0
  norm_num at h0

/-- Negative witness 1: the negated standard structure `-stdProdComplexCLM ℂ` fails
`IsVerticalLinearACSOn` on any nonempty set. -/
theorem not_isVerticalLinearACSOn_negStd {U : Set ℂ} (hU : U.Nonempty) :
    ¬ IsVerticalLinearACSOn (fun _ : ℂ × ℂ ↦ -stdProdComplexCLM ℂ) U := by
  obtain ⟨z, hz⟩ := hU; intro h
  have h1 : -Complex.I = Complex.I := by
    simpa [stdProdComplexCLM_apply] using h.proj_holomorphic z hz 0 (1, 0)
  exact Complex.I_ne_zero ((mul_eq_zero.mp (by linear_combination -h1 :
    (2 : ℂ) * Complex.I = 0)).resolve_left two_ne_zero)

/-- Constant affine skew perturbation `(ż, ẇ) ↦ (i ż, i ẇ + 2 i conj(ż))` on `ℂ × ℂ`. -/
def constSkewCLM : ℂ × ℂ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  fun _ ↦ stdProdComplexCLM ℂ + linearCRSkewOperator ℂ (1 : ℂ)

/-- Negative witness 2: `constSkewCLM` fails `zeroSection_apply` and `IsVerticalLinearACSOn` on
any nonempty `U`. -/
theorem not_isVerticalLinearACSOn_constSkew {U : Set ℂ} (hU : U.Nonempty) :
    ¬ IsVerticalLinearACSOn constSkewCLM U := by
  obtain ⟨z, hz⟩ := hU; intro h
  have h0 := congrArg Prod.snd (h.zeroSection_apply z hz 1)
  simp [constSkewCLM, stdProdComplexCLM_apply, linearCRSkewOperator_apply, Complex.I_ne_zero] at h0

/-- Smooth quadratic skew perturbation `(z, w) ↦ ((ż, ẇ) ↦ (i ż, i ẇ + 2 i conj(ż) * w²))` on
`ℂ × ℂ`. -/
def quadSkewCLM (p : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  stdProdComplexCLM ℂ + linearCRSkewOperator ℂ (p.2 ^ 2)

/-- `quadSkewCLM` is `C^∞` on `ℂ × ℂ`. -/
theorem contDiff_quadSkewCLM : ContDiff ℝ ∞ quadSkewCLM :=
  contDiff_const.add ((linearCRSkewOperator ℂ).contDiff.comp (contDiff_snd.pow 2))

/-- `quadSkewCLM` satisfies `square_neg`, `proj_holomorphic`, `vertical_apply`, and
`zeroSection_apply` everywhere on `ℂ × ℂ`. -/
theorem quadSkewCLM_satisfies_first_three (z w : ℂ) :
    (∀ v, quadSkewCLM (z, w) (quadSkewCLM (z, w) v) = -v) ∧
    (∀ v, (quadSkewCLM (z, w) v).1 = Complex.I * v.1) ∧
    (∀ w', quadSkewCLM (z, w) (0, w') = (0, Complex.I * w')) ∧
    (∀ v₁, quadSkewCLM (z, 0) (v₁, 0) = (Complex.I * v₁, 0)) := by
  refine ⟨fun v ↦ Prod.ext (by simp [quadSkewCLM, ← mul_assoc]) ?_,
    fun _ ↦ by simp [quadSkewCLM], fun _ ↦ by simp [quadSkewCLM], fun _ ↦ by simp [quadSkewCLM]⟩
  simp only [quadSkewCLM, add_apply, stdProdComplexCLM_apply, linearCRSkewOperator_apply,
    Prod.snd_add, Prod.fst_add, add_zero, Prod.snd_neg, smul_eq_mul, map_mul, Complex.conj_I]
  ring_nf; simp [Complex.I_sq]

/-- Negative witness 3: `quadSkewCLM` fails `ℝˣ`-scale invariance and hence fails
`IsVerticalLinearACSOn` on any nonempty `U ⊆ ℂ`. -/
theorem not_isVerticalLinearACSOn_quadSkew {U : Set ℂ} (hU : U.Nonempty) :
    ¬ IsVerticalLinearACSOn quadSkewCLM U := by
  obtain ⟨z, hz⟩ := hU; intro h
  have hs := congrArg Prod.snd (h.scale_invariant z hz 1 2 two_ne_zero (1, 0))
  simp only [quadSkewCLM, add_apply, stdProdComplexCLM_apply, linearCRSkewOperator_apply,
    Prod.snd_add, smul_zero, map_one, mul_one, Complex.real_smul, smul_eq_mul, one_pow] at hs
  push_cast at hs
  exact Complex.I_ne_zero ((mul_eq_zero.mp (by linear_combination hs :
    (4 : ℂ) * Complex.I = 0)).resolve_left (by norm_num))

/-- Negative witness 4: for `A = 0`, `z ↦ (z, conj z)` is not `J_0`-holomorphic at `0`. -/
theorem not_isJHolomorphicAt_conj_zero :
    ¬ IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
        (linearCRAlmostComplexField (0 : ℂ → ℂ →L[ℝ] ℂ))
        (fun z : ℂ ↦ (z, starRingEnd ℂ z)) 0 := by
  rw [isJHolomorphicAt_graph_linearCRAlmostComplexField_iff]
  rintro ⟨_, hD⟩
  have h1 := congrArg (· (1 : ℂ)) hD
  have hfd : fderiv ℝ (fun z : ℂ ↦ starRingEnd ℂ z) 0 = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.fderiv
  simp only [linearCROperator_apply, dbarAt_apply, hfd, Pi.zero_apply, zero_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, mul_one, Complex.conj_I,
    smul_eq_mul, mul_neg, Complex.I_mul_I, neg_neg, Complex.real_smul] at h1
  norm_num at h1

end Witnesses

end TauCeti

end
