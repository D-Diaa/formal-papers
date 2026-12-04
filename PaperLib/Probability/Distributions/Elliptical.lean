module

public import PaperLib.Probability.Exchangeability.OrthogonalInvariance.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Quantile.Map

/-!
# Spherically and Elliptically Symmetric Distributions

Spherical symmetry (orthogonal invariance) of Borel measures on real inner product spaces and
elliptical symmetry (affine pushforwards of spherically symmetric probability measures) on finite
Euclidean spaces `EuclideanSpace ℝ ι`, together with their linear-functional projection laws,
quantile scaling identities, and separation witnesses.

## Main declarations

* `ProbabilityTheory.IsSphericallySymmetric`: orthogonal invariance of a measure on a real inner
  product space (`∀ U : E ≃ₗᵢ[ℝ] E, μ.map U = μ`), with bridge
  `ProbabilityTheory.isSphericallySymmetric_iff_isOrthogonallyInvariantTupleLaw` to
  `IsOrthogonallyInvariantTupleLaw`, negation invariance
  `ProbabilityTheory.IsSphericallySymmetric.map_neg_eq_self`, and standard Gaussian membership
  `ProbabilityTheory.isSphericallySymmetric_stdGaussian`.
* `ProbabilityTheory.exists_linearIsometryEquiv_apply_eq_of_norm_eq`: Householder reflection
  transitivity on spheres of equal radius in any real inner product space.
* `ProbabilityTheory.IsSphericallySymmetric.map_inner_eq`,
  `ProbabilityTheory.IsSphericallySymmetric.map_inner_neg_eq`,
  `ProbabilityTheory.IsSphericallySymmetric.quantile_map_inner`: linear-functional projection law,
  central symmetry of 1D projections, and exact quantile scaling for spherically symmetric laws.
* `ProbabilityTheory.ellipticalTransform`, `ProbabilityTheory.IsEllipticalWith`,
  `ProbabilityTheory.IsEllipticallySymmetric`: affine elliptical generator `x ↦ P x + m`,
  witnessed elliptical representation, and elliptical symmetry predicate on `EuclideanSpace ℝ ι`,
  with multivariate Gaussian membership
  `ProbabilityTheory.isEllipticallySymmetric_multivariateGaussian`,
  `ProbabilityTheory.exists_isEllipticalWith_multivariateGaussian`, and center-reflection symmetry
  `ProbabilityTheory.IsEllipticallySymmetric.exists_center_reflection_eq`.
* `ProbabilityTheory.IsSphericallySymmetric.map_inner_ellipticalTransform`,
  `ProbabilityTheory.IsSphericallySymmetric.map_neg_inner_ellipticalTransform`,
  `ProbabilityTheory.IsSphericallySymmetric.quantile_map_inner_ellipticalTransform`,
  `ProbabilityTheory.IsSphericallySymmetric.quantile_map_neg_inner_ellipticalTransform`, and
  coordinate specializations (`*_single`): exact linear-functional laws and quantile formulas for
  elliptical distributions.
* `ProbabilityTheory.isSphericallySymmetric_stdGaussian_fin_two`,
  `ProbabilityTheory.isEllipticallySymmetric_stdGaussian_fin_two`,
  `ProbabilityTheory.isEllipticallySymmetric_multivariateGaussian_fin_two`,
  `ProbabilityTheory.not_isSphericallySymmetric_dirac_single_fin_two`,
  `ProbabilityTheory.not_isEllipticallySymmetric_twoPoint_fin_two`: positive and negative
  separation witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

namespace ProbabilityTheory

/-! ### Spherical Symmetry on Real Inner Product Spaces -/

section Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A measure `μ` on a real inner product space `E` is *spherically symmetric* (orthogonally
invariant) if it is invariant under pushforward by every linear isometric equivalence
`U : E ≃ₗᵢ[ℝ] E`. -/
def IsSphericallySymmetric [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U = μ

/-- Definitional expansion of `IsSphericallySymmetric μ`. -/
theorem isSphericallySymmetric_def [MeasurableSpace E] {μ : Measure E} :
    IsSphericallySymmetric μ ↔ ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U = μ := Iff.rfl

/-- Characterization of `IsSphericallySymmetric μ` by invariance under all linear isometry
equivalences. -/
@[simp, grind =]
theorem isSphericallySymmetric_iff [MeasurableSpace E] {μ : Measure E} :
    IsSphericallySymmetric μ ↔ ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U = μ := Iff.rfl

/-- Pushing forward a spherically symmetric measure by any linear isometry equivalence leaves it
unchanged. -/
theorem IsSphericallySymmetric.map_eq [MeasurableSpace E] {μ : Measure E}
    (hμ : IsSphericallySymmetric μ) (U : E ≃ₗᵢ[ℝ] E) : μ.map U = μ := hμ U

/-- Every spherically symmetric measure is invariant under negation `x ↦ -x`. -/
theorem IsSphericallySymmetric.map_neg_eq_self [MeasurableSpace E] {μ : Measure E}
    (hμ : IsSphericallySymmetric μ) : μ.map (fun x : E ↦ -x) = μ :=
  hμ (LinearIsometryEquiv.neg ℝ)

/-- **Householder reflection transitivity**: for any two vectors `u, v : E` of equal norm in a real
inner product space, there exists a linear isometric equivalence `U : E ≃ₗᵢ[ℝ] E` mapping `u` to
`v`. -/
theorem exists_linearIsometryEquiv_apply_eq_of_norm_eq {u v : E} (h : ‖u‖ = ‖v‖) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U u = v :=
  ⟨(ℝ ∙ (u - v))ᗮ.reflection, Submodule.reflection_sub h⟩

/-- The standard Gaussian measure on a finite-dimensional real inner product space is spherically
symmetric. -/
theorem isSphericallySymmetric_stdGaussian [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : IsSphericallySymmetric (stdGaussian E) := fun U ↦ stdGaussian_map U

/-- A Borel measure `μ` on `EuclideanSpace ℝ (Fin n)` is spherically symmetric if and only if its
coordinate pushforward to `Fin n → ℝ` is an orthogonally invariant tuple law. -/
theorem isSphericallySymmetric_iff_isOrthogonallyInvariantTupleLaw {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsSphericallySymmetric μ ↔ IsOrthogonallyInvariantTupleLaw (μ.map WithLp.ofLp) := by
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    (PiLp.continuous_ofLp 2 _).measurable
  have hto : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 _).measurable
  constructor
  · intro hμ U
    rw [Measure.map_map (measurable_euclideanTupleAct U) hof]
    have hcomp : euclideanTupleAct U ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) =
        WithLp.ofLp ∘ U := by
      funext x
      simp [euclideanTupleAct_def]
    rw [hcomp, ← Measure.map_map hof U.continuous.measurable, hμ U]
  · intro hρ U
    have hU := congrArg (Measure.map (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)))
      (hρ U)
    rw [Measure.map_map hto (measurable_euclideanTupleAct U),
      Measure.map_map (hto.comp (measurable_euclideanTupleAct U)) hof,
      Measure.map_map hto hof] at hU
    have hlhs : ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘
        euclideanTupleAct U) ∘ WithLp.ofLp = U := by
      funext x
      simp [euclideanTupleAct_def]
    have hrhs : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘ WithLp.ofLp = id := by
      funext x
      simp
    simpa [hlhs, hrhs] using hU

/-- **Fundamental linear-functional projection theorem**: for any spherically symmetric Borel
measure `μ` on a real inner product space `E`, any unit vector `e : E` (`‖e‖ = 1`), and any vector
`v : E`, the 1D projection `x ↦ ⟪v, x⟫_ℝ` has the same law as `‖v‖` times the reference projection
`x ↦ ⟪e, x⟫_ℝ`. -/
theorem IsSphericallySymmetric.map_inner_eq [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (hμ : IsSphericallySymmetric μ) {e : E} (he : ‖e‖ = 1) (v : E) :
    μ.map (fun x ↦ ⟪v, x⟫_ℝ) = (μ.map (fun x ↦ ⟪e, x⟫_ℝ)).map (fun t ↦ ‖v‖ * t) := by
  have hnorm : ‖‖v‖ • e‖ = ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v), he, mul_one]
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq hnorm
  have hinner_e : Measurable (fun x : E ↦ ⟪e, x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  have hinner_v : Measurable (fun x : E ↦ ⟪v, x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  have hmul_meas : Measurable (fun t : ℝ ↦ ‖v‖ * t) := measurable_const_mul ‖v‖
  have hfun : (fun t : ℝ ↦ ‖v‖ * t) ∘ (fun x : E ↦ ⟪e, x⟫_ℝ) =
      (fun x : E ↦ ⟪v, x⟫_ℝ) ∘ U := by
    funext x
    change ‖v‖ * ⟪e, x⟫_ℝ = ⟪v, U x⟫_ℝ
    rw [← real_inner_smul_left, ← U.inner_map_map, hU]
  rw [Measure.map_map hmul_meas hinner_e, hfun,
    ← Measure.map_map hinner_v U.continuous.measurable, hμ U]

/-- Every 1D linear projection of a spherically symmetric Borel measure is symmetric around `0`. -/
theorem IsSphericallySymmetric.map_inner_neg_eq [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    (hμ : IsSphericallySymmetric μ) (v : E) :
    (μ.map (fun x ↦ ⟪v, x⟫_ℝ)).map (fun t ↦ -t) = μ.map (fun x ↦ ⟪v, x⟫_ℝ) := by
  have hinner_meas : Measurable (fun x : E ↦ ⟪v, x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  have hfun : (fun t : ℝ ↦ -t) ∘ (fun x : E ↦ ⟪v, x⟫_ℝ) =
      (fun x : E ↦ ⟪v, x⟫_ℝ) ∘ (fun x : E ↦ -x) := by
    funext x
    simp [inner_neg_right]
  rw [Measure.map_map measurable_neg hinner_meas, hfun,
    ← Measure.map_map hinner_meas measurable_neg, hμ.map_neg_eq_self]

/-- **1D quantile scaling for spherical projections**: for a spherically symmetric probability
measure `μ`, unit vector `e : E` (`‖e‖ = 1`), vector `v : E`, and level `t ∈ (0, 1)`, the
`t`-quantile of `x ↦ ⟪v, x⟫_ℝ` equals `‖v‖` times the `t`-quantile of `x ↦ ⟪e, x⟫_ℝ`. -/
theorem IsSphericallySymmetric.quantile_map_inner [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : IsSphericallySymmetric μ)
    {e : E} (he : ‖e‖ = 1) (v : E) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (μ.map (fun x ↦ ⟪v, x⟫_ℝ)).quantile t = ‖v‖ * (μ.map (fun x ↦ ⟪e, x⟫_ℝ)).quantile t := by
  have hprob : IsProbabilityMeasure (μ.map (fun x ↦ ⟪e, x⟫_ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const.inner continuous_id).measurable.aemeasurable).mpr inferInstance
  rw [hμ.map_inner_eq he v]
  exact Measure.quantile_map_const_mul (norm_nonneg v) ht.1 ht.2

end Spherical

/-! ### Elliptical Distributions on `EuclideanSpace ℝ ι` -/

section Elliptical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Affine elliptical transformation `x ↦ P x + m` on `EuclideanSpace ℝ ι`, where `P` acts via
`Matrix.toEuclideanLin`. -/
def ellipticalTransform (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  P.toEuclideanLin x + m

/-- Definitional expansion of `ellipticalTransform m P x`. -/
theorem ellipticalTransform_def (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    ellipticalTransform m P x = P.toEuclideanLin x + m := rfl

/-- Evaluation of `ellipticalTransform m P` at `x`. -/
@[simp, grind =]
theorem ellipticalTransform_apply (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    ellipticalTransform m P x = P.toEuclideanLin x + m := rfl

/-- `ellipticalTransform m P` is continuous on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem continuous_ellipticalTransform (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    Continuous (ellipticalTransform m P) := by
  change Continuous (fun x ↦ P.toEuclideanLin x + m)
  exact (P.toEuclideanLin.continuous_of_finiteDimensional).add continuous_const

/-- `ellipticalTransform m P` is Borel measurable on `EuclideanSpace ℝ ι`. -/
@[fun_prop]
theorem measurable_ellipticalTransform (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    Measurable (ellipticalTransform m P) :=
  (continuous_ellipticalTransform m P).measurable

/-- A measure `μ` on `EuclideanSpace ℝ ι` is *elliptical with location `m`, dispersion factor `P`,
and spherical generator `Q`* if `Q` is spherically symmetric and `μ` is the pushforward of `Q`
under `ellipticalTransform m P`. -/
def IsEllipticalWith (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ)
    (Q μ : Measure (EuclideanSpace ℝ ι)) : Prop :=
  IsSphericallySymmetric Q ∧ μ = Q.map (ellipticalTransform m P)

/-- Definitional expansion of `IsEllipticalWith m P Q μ`. -/
theorem isEllipticalWith_def {m : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ}
    {Q μ : Measure (EuclideanSpace ℝ ι)} :
    IsEllipticalWith m P Q μ ↔
      IsSphericallySymmetric Q ∧ μ = Q.map (ellipticalTransform m P) := Iff.rfl

/-- Characterization of `IsEllipticalWith m P Q μ`. -/
@[simp, grind =]
theorem isEllipticalWith_iff {m : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ}
    {Q μ : Measure (EuclideanSpace ℝ ι)} :
    IsEllipticalWith m P Q μ ↔
      IsSphericallySymmetric Q ∧ μ = Q.map (ellipticalTransform m P) := Iff.rfl

/-- A measure `μ` on `EuclideanSpace ℝ ι` is *elliptically symmetric* if it is the pushforward
under `ellipticalTransform m P` of some spherically symmetric probability measure `Q`. -/
def IsEllipticallySymmetric (μ : Measure (EuclideanSpace ℝ ι)) : Prop :=
  ∃ m P Q, IsProbabilityMeasure Q ∧ IsEllipticalWith m P Q μ

/-- Definitional expansion of `IsEllipticallySymmetric μ`. -/
theorem isEllipticallySymmetric_def {μ : Measure (EuclideanSpace ℝ ι)} :
    IsEllipticallySymmetric μ ↔
      ∃ m P Q, IsProbabilityMeasure Q ∧ IsEllipticalWith m P Q μ :=
  Iff.rfl

/-- Characterization of `IsEllipticallySymmetric μ`. -/
@[simp, grind =]
theorem isEllipticallySymmetric_iff {μ : Measure (EuclideanSpace ℝ ι)} :
    IsEllipticallySymmetric μ ↔
      ∃ m P Q, IsProbabilityMeasure Q ∧ IsEllipticalWith m P Q μ :=
  Iff.rfl

/-- Every spherically symmetric probability measure on `EuclideanSpace ℝ ι` is elliptically
symmetric (with location `0` and dispersion factor `1`). -/
theorem IsSphericallySymmetric.isEllipticallySymmetric {Q : Measure (EuclideanSpace ℝ ι)}
    [hprob : IsProbabilityMeasure Q] (hQ : IsSphericallySymmetric Q) :
    IsEllipticallySymmetric Q := by
  refine ⟨0, 1, Q, hprob, hQ, ?_⟩
  have hid : ellipticalTransform (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) = id := by
    funext x
    simp [ellipticalTransform_apply]
  rw [hid, Measure.map_id]

/-- Every multivariate Gaussian distribution `multivariateGaussian m S` is elliptically symmetric
(generated from `stdGaussian` via `CFC.sqrt S`). When `S.PosSemidef`, `(CFC.sqrt S) ^ 2 = S`;
otherwise `CFC.sqrt S = 0` and the measure reduces to `Measure.dirac m`, which is still
elliptically symmetric. -/
theorem isEllipticallySymmetric_multivariateGaussian (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    IsEllipticallySymmetric (multivariateGaussian m S) := by
  refine ⟨m, CFC.sqrt S, stdGaussian (EuclideanSpace ℝ ι), inferInstance,
    isSphericallySymmetric_stdGaussian, ?_⟩
  rw [multivariateGaussian]
  congr 1
  funext x
  rw [ellipticalTransform_apply, add_comm]
  rfl

/-- Every positive-semidefinite multivariate Gaussian `multivariateGaussian m S` admits a canonical
elliptical representation `IsEllipticalWith m P (stdGaussian _)` whose dispersion factor satisfies
`P * Pᵀ = S` (namely `P = CFC.sqrt S`). -/
theorem exists_isEllipticalWith_multivariateGaussian (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∃ P : Matrix ι ι ℝ, P * Pᵀ = S ∧
      IsEllipticalWith m P (stdGaussian (EuclideanSpace ℝ ι)) (multivariateGaussian m S) := by
  refine ⟨CFC.sqrt S, ?_, isSphericallySymmetric_stdGaussian, ?_⟩
  · have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      have hH : (CFC.sqrt S).IsHermitian := (CFC.sqrt_nonneg S).isSelfAdjoint
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
    rw [hsymm]
    exact CFC.sqrt_mul_sqrt_self S hS.nonneg
  · rw [multivariateGaussian]
    congr 1
    funext x
    rw [ellipticalTransform_apply, add_comm]
    rfl

/-- Every elliptically symmetric measure on `EuclideanSpace ℝ ι` is symmetric by reflection across
some center `m : EuclideanSpace ℝ ι`, i.e., invariant under `y ↦ 2 • m - y`. -/
theorem IsEllipticallySymmetric.exists_center_reflection_eq {μ : Measure (EuclideanSpace ℝ ι)}
    (hμ : IsEllipticallySymmetric μ) :
    ∃ m : EuclideanSpace ℝ ι, μ.map (fun y ↦ (2 : ℝ) • m - y) = μ := by
  rcases hμ with ⟨m, P, Q, _, hQ, rfl⟩
  refine ⟨m, ?_⟩
  have hrefl_meas : Measurable (fun y : EuclideanSpace ℝ ι ↦ (2 : ℝ) • m - y) :=
    measurable_const.sub measurable_id
  have hcomp : (fun y : EuclideanSpace ℝ ι ↦ (2 : ℝ) • m - y) ∘ ellipticalTransform m P =
      ellipticalTransform m P ∘ (fun z : EuclideanSpace ℝ ι ↦ -z) := by
    funext z
    simp only [Function.comp_apply, ellipticalTransform_apply, map_neg, two_smul]
    abel
  rw [Measure.map_map hrefl_meas (measurable_ellipticalTransform m P), hcomp,
    ← Measure.map_map (measurable_ellipticalTransform m P) measurable_neg, hQ.map_neg_eq_self]

private lemma inner_ellipticalTransform (m x z : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) :
    ⟪x, ellipticalTransform m P z⟫_ℝ = ⟪Pᵀ.toEuclideanLin x, z⟫_ℝ + ⟪x, m⟫_ℝ := by
  rw [ellipticalTransform_apply, inner_add_right]
  congr 1
  symm
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial P,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- **Elliptical linear-functional projection law**: if `Q` is spherically symmetric on
`EuclideanSpace ℝ ι` and `e` is a unit vector (`‖e‖ = 1`), then the projection `y ↦ ⟪x, y⟫_ℝ` of
`Q.map (ellipticalTransform m P)` has the law of `‖Pᵀ x‖ * Z + ⟪x, m⟫_ℝ`, where `Z` has law
`Q.map (fun z ↦ ⟪e, z⟫_ℝ)`. -/
theorem IsSphericallySymmetric.map_inner_ellipticalTransform
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ : IsSphericallySymmetric Q)
    (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) (x : EuclideanSpace ℝ ι) :
    (Q.map (ellipticalTransform m P)).map (fun y ↦ ⟪x, y⟫_ℝ) =
      (Q.map (fun z ↦ ⟪e, z⟫_ℝ)).map (fun t ↦ ‖Pᵀ.toEuclideanLin x‖ * t + ⟪x, m⟫_ℝ) := by
  have hinner_x : Measurable (fun y : EuclideanSpace ℝ ι ↦ ⟪x, y⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  have hinner_Px : Measurable (fun z : EuclideanSpace ℝ ι ↦ ⟪Pᵀ.toEuclideanLin x, z⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  have hcomp1 : (fun y : EuclideanSpace ℝ ι ↦ ⟪x, y⟫_ℝ) ∘ ellipticalTransform m P =
      (fun s : ℝ ↦ s + ⟪x, m⟫_ℝ) ∘ (fun z ↦ ⟪Pᵀ.toEuclideanLin x, z⟫_ℝ) := by
    funext z
    exact inner_ellipticalTransform m x z P
  rw [Measure.map_map hinner_x (measurable_ellipticalTransform m P), hcomp1,
    ← Measure.map_map (measurable_add_const ⟪x, m⟫_ℝ) hinner_Px,
    hQ.map_inner_eq he (Pᵀ.toEuclideanLin x),
    Measure.map_map (measurable_add_const ⟪x, m⟫_ℝ) (measurable_const_mul _)]
  rfl

/-- **Elliptical negated linear-functional (loss) projection law**: if `Q` is spherically symmetric
on `EuclideanSpace ℝ ι` and `e` is a unit vector (`‖e‖ = 1`), then the loss projection
`y ↦ -⟪x, y⟫_ℝ` of `Q.map (ellipticalTransform m P)` has the law of `‖Pᵀ x‖ * Z - ⟪x, m⟫_ℝ`,
where `Z` has law `Q.map (fun z ↦ ⟪e, z⟫_ℝ)`. -/
theorem IsSphericallySymmetric.map_neg_inner_ellipticalTransform
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ : IsSphericallySymmetric Q)
    (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) (x : EuclideanSpace ℝ ι) :
    (Q.map (ellipticalTransform m P)).map (fun y ↦ -⟪x, y⟫_ℝ) =
      (Q.map (fun z ↦ ⟪e, z⟫_ℝ)).map (fun t ↦ ‖Pᵀ.toEuclideanLin x‖ * t - ⟪x, m⟫_ℝ) := by
  have hneg_inner : (fun y : EuclideanSpace ℝ ι ↦ -⟪x, y⟫_ℝ) = fun y ↦ ⟪-x, y⟫_ℝ := by
    funext y
    rw [inner_neg_left]
  rw [hneg_inner, hQ.map_inner_ellipticalTransform m P he (-x)]
  simp only [map_neg, norm_neg, inner_neg_left, sub_eq_add_neg]

/-- **Elliptical linear-functional quantile formula**: for a spherically symmetric probability
measure `Q`, unit vector `e` (`‖e‖ = 1`), and level `t ∈ (0, 1)`, the `t`-quantile of
`y ↦ ⟪x, y⟫_ℝ` under `Q.map (ellipticalTransform m P)` equals
`‖Pᵀ x‖ * q_e(t) + ⟪x, m⟫_ℝ`. -/
theorem IsSphericallySymmetric.quantile_map_inner_ellipticalTransform
    {Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q] (hQ : IsSphericallySymmetric Q)
    (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) (x : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ((Q.map (ellipticalTransform m P)).map (fun y ↦ ⟪x, y⟫_ℝ)).quantile t =
      ‖Pᵀ.toEuclideanLin x‖ * (Q.map (fun z ↦ ⟪e, z⟫_ℝ)).quantile t + ⟪x, m⟫_ℝ := by
  have hprob : IsProbabilityMeasure (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const.inner continuous_id).measurable.aemeasurable).mpr inferInstance
  rw [hQ.map_inner_ellipticalTransform m P he x]
  have hmono : Monotone (fun s : ℝ ↦ ‖Pᵀ.toEuclideanLin x‖ * s + ⟪x, m⟫_ℝ) :=
    fun _ _ h ↦ add_le_add_left (mul_le_mul_of_nonneg_left h (norm_nonneg _)) _
  have hcont : Continuous (fun s : ℝ ↦ ‖Pᵀ.toEuclideanLin x‖ * s + ⟪x, m⟫_ℝ) :=
    (continuous_const_mul _).add continuous_const
  exact Measure.quantile_map_of_monotone hmono hcont ht.1 ht.2

/-- **Elliptical negated linear-functional (loss) quantile formula**: for a spherically symmetric
probability measure `Q`, unit vector `e` (`‖e‖ = 1`), and level `t ∈ (0, 1)`, the `t`-quantile of
`y ↦ -⟪x, y⟫_ℝ` under `Q.map (ellipticalTransform m P)` equals
`‖Pᵀ x‖ * q_e(t) - ⟪x, m⟫_ℝ`. -/
theorem IsSphericallySymmetric.quantile_map_neg_inner_ellipticalTransform
    {Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q] (hQ : IsSphericallySymmetric Q)
    (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) (x : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ((Q.map (ellipticalTransform m P)).map (fun y ↦ -⟪x, y⟫_ℝ)).quantile t =
      ‖Pᵀ.toEuclideanLin x‖ * (Q.map (fun z ↦ ⟪e, z⟫_ℝ)).quantile t - ⟪x, m⟫_ℝ := by
  have hprob : IsProbabilityMeasure (Q.map (fun z ↦ ⟪e, z⟫_ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const.inner continuous_id).measurable.aemeasurable).mpr inferInstance
  rw [hQ.map_neg_inner_ellipticalTransform m P he x]
  have hmono : Monotone (fun s : ℝ ↦ ‖Pᵀ.toEuclideanLin x‖ * s - ⟪x, m⟫_ℝ) :=
    fun _ _ h ↦ sub_le_sub_right (mul_le_mul_of_nonneg_left h (norm_nonneg _)) _
  have hcont : Continuous (fun s : ℝ ↦ ‖Pᵀ.toEuclideanLin x‖ * s - ⟪x, m⟫_ℝ) :=
    (continuous_const_mul _).sub continuous_const
  exact Measure.quantile_map_of_monotone hmono hcont ht.1 ht.2

private lemma inner_single_one (i₀ : ι) (z : EuclideanSpace ℝ ι) :
    ⟪EuclideanSpace.single i₀ (1 : ℝ), z⟫_ℝ = z i₀ := by
  simp [EuclideanSpace.inner_single_left]

private lemma norm_single_one (i₀ : ι) :
    ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

/-- Coordinate specialization of `map_inner_ellipticalTransform` using the standard basis vector
`e = EuclideanSpace.single i₀ 1` (`⟪e, z⟫_ℝ = z i₀`). -/
theorem IsSphericallySymmetric.map_inner_ellipticalTransform_single
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ : IsSphericallySymmetric Q)
    (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) (i₀ : ι) (x : EuclideanSpace ℝ ι) :
    (Q.map (ellipticalTransform m P)).map (fun y ↦ ⟪x, y⟫_ℝ) =
      (Q.map (fun z ↦ z i₀)).map (fun t ↦ ‖Pᵀ.toEuclideanLin x‖ * t + ⟪x, m⟫_ℝ) := by
  simpa only [inner_single_one] using
    hQ.map_inner_ellipticalTransform m P (norm_single_one i₀) x

/-- Coordinate specialization of `map_neg_inner_ellipticalTransform` using the standard basis vector
`e = EuclideanSpace.single i₀ 1` (`⟪e, z⟫_ℝ = z i₀`). -/
theorem IsSphericallySymmetric.map_neg_inner_ellipticalTransform_single
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ : IsSphericallySymmetric Q)
    (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) (i₀ : ι) (x : EuclideanSpace ℝ ι) :
    (Q.map (ellipticalTransform m P)).map (fun y ↦ -⟪x, y⟫_ℝ) =
      (Q.map (fun z ↦ z i₀)).map (fun t ↦ ‖Pᵀ.toEuclideanLin x‖ * t - ⟪x, m⟫_ℝ) := by
  simpa only [inner_single_one] using
    hQ.map_neg_inner_ellipticalTransform m P (norm_single_one i₀) x

/-- Coordinate specialization of `quantile_map_inner_ellipticalTransform` using the standard basis
vector `e = EuclideanSpace.single i₀ 1`. -/
theorem IsSphericallySymmetric.quantile_map_inner_ellipticalTransform_single
    {Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q] (hQ : IsSphericallySymmetric Q)
    (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) (i₀ : ι) (x : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ((Q.map (ellipticalTransform m P)).map (fun y ↦ ⟪x, y⟫_ℝ)).quantile t =
      ‖Pᵀ.toEuclideanLin x‖ * (Q.map (fun z ↦ z i₀)).quantile t + ⟪x, m⟫_ℝ := by
  simpa only [inner_single_one] using
    hQ.quantile_map_inner_ellipticalTransform m P (norm_single_one i₀) x ht

/-- Coordinate specialization of `quantile_map_neg_inner_ellipticalTransform` using the standard
basis vector `e = EuclideanSpace.single i₀ 1`. -/
theorem IsSphericallySymmetric.quantile_map_neg_inner_ellipticalTransform_single
    {Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q] (hQ : IsSphericallySymmetric Q)
    (m : EuclideanSpace ℝ ι) (P : Matrix ι ι ℝ) (i₀ : ι) (x : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ((Q.map (ellipticalTransform m P)).map (fun y ↦ -⟪x, y⟫_ℝ)).quantile t =
      ‖Pᵀ.toEuclideanLin x‖ * (Q.map (fun z ↦ z i₀)).quantile t - ⟪x, m⟫_ℝ := by
  simpa only [inner_single_one] using
    hQ.quantile_map_neg_inner_ellipticalTransform m P (norm_single_one i₀) x ht

end Elliptical

/-! ### Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- Positive witness: `stdGaussian (EuclideanSpace ℝ (Fin 2))` is spherically symmetric. -/
theorem isSphericallySymmetric_stdGaussian_fin_two :
    IsSphericallySymmetric (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
  isSphericallySymmetric_stdGaussian

/-- Positive witness: `stdGaussian (EuclideanSpace ℝ (Fin 2))` is elliptically symmetric. -/
theorem isEllipticallySymmetric_stdGaussian_fin_two :
    IsEllipticallySymmetric (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
  isSphericallySymmetric_stdGaussian_fin_two.isEllipticallySymmetric

/-- Positive witness: a shifted non-isotropic multivariate Gaussian on `EuclideanSpace ℝ (Fin 2)`
is elliptically symmetric. -/
theorem isEllipticallySymmetric_multivariateGaussian_fin_two :
    IsEllipticallySymmetric
      (multivariateGaussian (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (Matrix.diagonal ![4, 1])) :=
  isEllipticallySymmetric_multivariateGaussian _ _

/-- Negative witness: the point mass at the first basis vector `e₀` on `EuclideanSpace ℝ (Fin 2)`
is not spherically symmetric. -/
theorem not_isSphericallySymmetric_dirac_single_fin_two :
    ¬ IsSphericallySymmetric (Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  intro h
  have hneg := h.map_neg_eq_self
  rw [Measure.map_dirac' measurable_neg] at hneg
  have heq : -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    by_contra hne
    have h1 := congrArg
      (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦
        μ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}) hneg
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne] at h1
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp at h0
  linarith

/-- Negative witness: the asymmetric two-point probability measure
`(1 / 3) • δ_0 + (2 / 3) • δ_{e₀}` on `EuclideanSpace ℝ (Fin 2)` is not elliptically symmetric
(its two atoms carry unequal masses, violating reflection symmetry around any center). -/
theorem not_isEllipticallySymmetric_twoPoint_fin_two :
    ¬ IsEllipticallySymmetric
      ((1 / 3 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) +
        (2 / 3 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac e₀
  have he0_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (fun v ↦ v 0) h
  have hμ_single : ∀ y : EuclideanSpace ℝ (Fin 2),
      μ {y} = (if (0 : EuclideanSpace ℝ (Fin 2)) = y then (1 / 3 : ℝ≥0∞) else 0) +
        (if e₀ = y then (2 / 3 : ℝ≥0∞) else 0) := fun y ↦ by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator]
  intro hell
  obtain ⟨m, hm⟩ := hell.exists_center_reflection_eq
  have hrefl_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • m - y) :=
    measurable_const.sub measurable_id
  have hrefl : ∀ x : EuclideanSpace ℝ (Fin 2), μ {(2 : ℝ) • m - x} = μ {x} := fun x ↦ by
    have hval := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν {x}) hm
    rw [Measure.map_apply hrefl_meas (measurableSet_singleton x)] at hval
    have hpre : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • m - y) ⁻¹' {x} =
        {(2 : ℝ) • m - x} := by
      ext y; simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
    rwa [hpre] at hval
  have hval := hrefl e₀
  rw [hμ_single e₀, ite_eq_right he0_ne.symm, ite_eq_left rfl, zero_add,
    hμ_single ((2 : ℝ) • m - e₀)] at hval
  by_cases h1 : (0 : EuclideanSpace ℝ (Fin 2)) = (2 : ℝ) • m - e₀
  · rw [ite_eq_left h1, ite_eq_right (h1 ▸ he0_ne), add_zero] at hval
    have hreal := congrArg ENNReal.toReal hval; norm_num at hreal
  · by_cases h2 : e₀ = (2 : ℝ) • m - e₀
    · have hm_eq : m = e₀ :=
        smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (2 : ℝ) ≠ 0)
          (by change (2 : ℝ) • m = (2 : ℝ) • e₀; rw [eq_add_of_sub_eq h2.symm, two_smul])
      have hval0 := hrefl 0
      rw [hm_eq, sub_zero, hμ_single 0, ite_eq_left rfl, ite_eq_right he0_ne, add_zero,
        hμ_single ((2 : ℝ) • e₀),
        ite_eq_right (fun h ↦ by simpa [e₀] using congrArg (fun v ↦ v 0) h),
        ite_eq_right (fun h ↦ by simpa [e₀] using congrArg (fun v ↦ v 0) h), add_zero] at hval0
      have hreal0 := congrArg ENNReal.toReal hval0; norm_num at hreal0
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero] at hval
      have hreal := congrArg ENNReal.toReal hval; norm_num at hreal

end Witnesses

end ProbabilityTheory
