module

public import PaperLib.Geometry.DifferentialGeometry.ConformalKillingCurvature

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Affine Killing Vector Fields and Yano's Integral Formula

This module develops affine Killing vector fields (infinitesimal affine transformations), the
pointwise squared Hilbert–Schmidt norm of the Levi-Civita covariant derivative, Yano's 1952
pointwise divergence identity, and Yano's global integral formula and conformal rigidity theorems on
closed Riemannian manifolds:

1. **Affine Killing vector fields**: smooth vector fields `V` along which the Lie derivative of the
   Levi-Civita connection vanishes (`[V, ∇_X Y] = ∇_{[V, X]} Y + ∇_X [V, Y]`), their real
   vector-space closure, tensorial equivalence to `lieDerivConnTensor I V = 0`, inclusion of Killing
   vector fields, parallelism `∇(𝓛_V g) = 0`, and Yano's conformal-affine integrability `dσ = 0` in
   dimension `n ≥ 1`.
2. **Covariant-derivative Hilbert–Schmidt norm `covDerivSqNorm`**: basis independence,
   nonnegativity, vanishing characterization `|∇V|² = 0 ↔ ∇V = 0`, trace Cauchy–Schwarz inequality
   `(div V)² ≤ n |∇V|²`, and smoothness/continuity for smooth vector fields.
3. **Yano's pointwise divergence identity and integral formula (1952)**:
   `div(∇_V V - (div V) V) = Ric(V, V) + (1 / 2) |𝓛_V g|² - |∇V|² - (div V)²`, its vanishing
   integral on compact boundaryless Riemannian manifolds, and Yano's conformal parallel and
   vanishing corollaries under nonpositive or strictly negative Ricci curvature.
4. **Euclidean benchmarks**: affine-linear vector fields on flat inner-product spaces, an
   anisotropic linear vector field on `EuclideanSpace ℝ (Fin 2)` separating affine Killing fields
   from conformal Killing fields, and quadratic and Kelvin vector fields on
   `EuclideanSpace ℝ (Fin 2)` that are not affine Killing.

## Main declarations

- `TauCeti.Manifold.IsAffineKillingField`, `TauCeti.Manifold.isAffineKillingField_iff`,
  `TauCeti.Manifold.isAffineKillingField_zero`, `TauCeti.Manifold.IsAffineKillingField.add`,
  `TauCeti.Manifold.IsAffineKillingField.neg`, `TauCeti.Manifold.IsAffineKillingField.sub`,
  `TauCeti.Manifold.IsAffineKillingField.const_smul`: affine Killing vector fields and real
  vector-space closure.
- `TauCeti.Manifold.isAffineKillingField_iff_lieDerivConnTensor_eq_zero`,
  `TauCeti.Manifold.IsKillingField.isAffineKillingField`,
  `TauCeti.Manifold.IsAffineKillingField.derivBilinearTensor_lieDerivMetric_eq_zero`,
  `TauCeti.Manifold.IsAffineKillingField.mvfderiv_divergence_eq_zero`,
  `IsConformalKillingFieldWith.mvfderiv_conformalFactor_eq_zero_of_isAffineKillingField`,
  `TauCeti.Manifold.IsConformalKillingField.isHomotheticField_of_isAffineKillingField`: curvature
  characterization, parallelism of `𝓛_V g`, and Yano's conformal-affine integrability.
- `TauCeti.Manifold.covDerivSqNorm`, `TauCeti.Manifold.covDerivSqNorm_eq_sum`,
  `TauCeti.Manifold.covDerivSqNorm_eq_zero_iff`,
  `TauCeti.Manifold.divergence_sq_le_finrank_mul_covDerivSqNorm`,
  `TauCeti.Manifold.contMDiff_covDerivSqNorm`, `TauCeti.Manifold.continuous_covDerivSqNorm`:
  pointwise squared Hilbert–Schmidt norm of `∇V` and trace Cauchy–Schwarz inequality.
- `TauCeti.Manifold.divergence_leviCivita_self_sub_divergence_smul`,
  `TauCeti.Manifold.integral_yano_formula`,
  `TauCeti.Manifold.IsConformalKillingField.leviCivitaConnection_eq_zero_of_ricciTensor_nonpos`,
  `TauCeti.Manifold.IsConformalKillingField.eq_zero_of_ricciTensor_neg`: Yano's pointwise
  divergence identity, 1952 integral formula, and conformal parallel/vanishing theorems.
- `TauCeti.Manifold.isAffineKillingField_affineLinear_model_space`,
  `TauCeti.Manifold.euclideanAnisotropicLinearCLM`,
  `TauCeti.Manifold.euclideanAnisotropicLinearCLM_def`,
  `TauCeti.Manifold.euclideanAnisotropicLinearCLM_apply`,
  `TauCeti.Manifold.euclideanAnisotropicLinearCLM_apply_zero`,
  `TauCeti.Manifold.euclideanAnisotropicLinearCLM_apply_one`,
  `TauCeti.Manifold.isAffineKillingField_euclideanAnisotropicLinear`,
  `TauCeti.Manifold.not_isConformalKillingField_euclideanAnisotropicLinear`,
  `TauCeti.Manifold.exists_isAffineKillingField_not_isConformalKillingField_euclideanSpace`,
  `TauCeti.Manifold.not_isAffineKillingField_euclideanQuadratic`,
  `TauCeti.Manifold.not_isAffineKillingField_euclideanKelvin`: Euclidean witnesses.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle MeasureTheory Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Affine Killing vector fields and real vector-space closure -/

section AffineKillingField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

variable (I : ModelWithCorners ℝ E H) in
/-- An **affine Killing vector field** (or infinitesimal affine transformation) on a smooth
Riemannian manifold `(M, g)`: a smooth vector field `V` along which the Lie derivative of the
Levi-Civita connection `∇` vanishes, expressed via the bracket derivation identity
`[V, ∇_X Y] = ∇_{[V, X]} Y + ∇_X [V, Y]` for all smooth vector fields `X` and `Y`. -/
structure IsAffineKillingField {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (V : Π x : M, TangentSpace I x) : Prop where
  /-- An affine Killing vector field is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- The Lie bracket with `V` acts as a derivation on the Levi-Civita connection `∇`. -/
  mlieBracket_leviCivita : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      VectorField.mlieBracket I V
        (fun y ↦ CovariantDerivative.leviCivitaConnection I M Y y (X y)) x =
      CovariantDerivative.leviCivitaConnection I M Y x (VectorField.mlieBracket I V X x) +
        CovariantDerivative.leviCivitaConnection I M (VectorField.mlieBracket I V Y) x (X x)

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Unpacked characterization of `IsAffineKillingField`. -/
@[grind =]
theorem isAffineKillingField_iff {V : Π x : M, TangentSpace I x} :
    IsAffineKillingField I V ↔
      CMDiff ∞ (T% V) ∧
        ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
          VectorField.mlieBracket I V
            (fun y ↦ CovariantDerivative.leviCivitaConnection I M Y y (X y)) x =
          CovariantDerivative.leviCivitaConnection I M Y x (VectorField.mlieBracket I V X x) +
            CovariantDerivative.leviCivitaConnection I M (VectorField.mlieBracket I V Y) x (X x) :=
  ⟨fun h ↦ ⟨h.contMDiff, h.mlieBracket_leviCivita⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- The zero vector field is an affine Killing vector field. -/
theorem isAffineKillingField_zero :
    IsAffineKillingField I (0 : Π x : M, TangentSpace I x) where
  contMDiff := contMDiff_zeroSection ℝ (TangentSpace I)
  mlieBracket_leviCivita X Y _ _ x := by
    simp only [mlieBracket_zero_left, Pi.zero_apply, map_zero, CovariantDerivative.zero,
      zero_apply, add_zero]

/-- The sum of two affine Killing vector fields is an affine Killing vector field. -/
theorem IsAffineKillingField.add {V W : Π x : M, TangentSpace I x}
    (hV : IsAffineKillingField I V) (hW : IsAffineKillingField I W) :
    IsAffineKillingField I (V + W) where
  contMDiff := hV.contMDiff.add_section hW.contMDiff
  mlieBracket_leviCivita X Y hX hY x := by
    set cov := CovariantDerivative.leviCivitaConnection I M
    have hVd := fun y ↦ hV.contMDiff.mdifferentiable (by simp) y
    have hWd := fun y ↦ hW.contMDiff.mdifferentiable (by simp) y
    have hbrY : mlieBracket I (V + W) Y = mlieBracket I V Y + mlieBracket I W Y :=
      funext fun y ↦ mlieBracket_add_left (hVd y) (hWd y)
    have hVYd : MDiffAt (T% (mlieBracket I V Y)) x :=
      (contMDiff_mlieBracket hV.contMDiff hY).mdifferentiableAt (by simp)
    have hWYd : MDiffAt (T% (mlieBracket I W Y)) x :=
      (contMDiff_mlieBracket hW.contMDiff hY).mdifferentiableAt (by simp)
    rw [mlieBracket_add_left (hVd x) (hWd x), mlieBracket_add_left (hVd x) (hWd x), map_add,
      hbrY, cov.isCovariantDerivativeOnUniv.add hVYd hWYd, add_apply,
      hV.mlieBracket_leviCivita hX hY x, hW.mlieBracket_leviCivita hX hY x]
    abel

/-- Scaling an affine Killing vector field by a real constant yields an affine Killing field. -/
theorem IsAffineKillingField.const_smul {V : Π x : M, TangentSpace I x}
    (hV : IsAffineKillingField I V) (c : ℝ) :
    IsAffineKillingField I (c • V) where
  contMDiff := hV.contMDiff.const_smul_section
  mlieBracket_leviCivita X Y hX hY x := by
    set cov := CovariantDerivative.leviCivitaConnection I M
    have hVd := fun y ↦ hV.contMDiff.mdifferentiable (by simp) y
    have hbrY : mlieBracket I (c • V) Y = c • mlieBracket I V Y :=
      funext fun y ↦ mlieBracket_const_smul_left (hVd y)
    have hVYd : MDiffAt (T% (mlieBracket I V Y)) x :=
      (contMDiff_mlieBracket hV.contMDiff hY).mdifferentiableAt (by simp)
    rw [mlieBracket_const_smul_left (hVd x), mlieBracket_const_smul_left (hVd x), map_smul,
      hbrY, cov.isCovariantDerivativeOnUniv.smul_const c hVYd, smul_apply,
      hV.mlieBracket_leviCivita hX hY x, smul_add]

/-- The negation of an affine Killing vector field is an affine Killing vector field. -/
theorem IsAffineKillingField.neg {V : Π x : M, TangentSpace I x}
    (hV : IsAffineKillingField I V) : IsAffineKillingField I (-V) := by
  simpa only [neg_one_smul] using hV.const_smul (-1)

/-- The difference of two affine Killing vector fields is an affine Killing vector field. -/
theorem IsAffineKillingField.sub {V W : Π x : M, TangentSpace I x}
    (hV : IsAffineKillingField I V) (hW : IsAffineKillingField I W) :
    IsAffineKillingField I (V - W) := by
  simpa only [sub_eq_add_neg] using hV.add hW.neg

end AffineKillingField

/-! ### 2. Curvature characterization, Killing inclusion, and conformal-affine integrability -/

section AffineKillingCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Tensorial characterization of affine Killing vector fields**: on a Hausdorff smooth
Riemannian manifold, `V` is affine Killing if and only if `V` is smooth and Yano's connection
Lie-derivative tensor `(𝓛_V ∇)(u, v) = ∇²V(u, v) + R(V, u) v` vanishes identically. -/
theorem isAffineKillingField_iff_lieDerivConnTensor_eq_zero
    {V : Π x : M, TangentSpace I x} :
    IsAffineKillingField I V ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x), lieDerivConnTensor I V x u v = 0 := by
  refine ⟨fun h ↦ ⟨h.contMDiff, fun x u v ↦ ?_⟩, fun ⟨hV, h0⟩ ↦ ⟨hV, fun X Y hX hY x ↦ ?_⟩⟩
  · obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    rw [lieDerivConnTensor_eq_mlieBracket h.contMDiff hX hY x, h.mlieBracket_leviCivita hX hY x]
    abel
  · have h := h0 x (X x) (Y x)
    rw [lieDerivConnTensor_eq_mlieBracket hV hX hY x] at h
    exact eq_of_sub_eq_zero (by rw [← h]; abel)

/-- Yano's connection Lie-derivative tensor vanishes identically for an affine Killing field. -/
theorem IsAffineKillingField.lieDerivConnTensor_eq_zero {V : Π x : M, TangentSpace I x}
    (hV : IsAffineKillingField I V) (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor I V x u v = 0 :=
  (isAffineKillingField_iff_lieDerivConnTensor_eq_zero.1 hV).2 x u v

/-- For an affine Killing vector field `V`, `∇²V(u, v) = -R(V, u) v` at every point. -/
theorem IsAffineKillingField.secondCovariantDerivative_eq_neg_curvatureTensor
    {V : Π x : M, TangentSpace I x} (hV : IsAffineKillingField I V)
    (x : M) (u v : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).secondCovariantDerivative
        (CovariantDerivative.leviCivitaConnection I M) V x u v =
      -(CovariantDerivative.leviCivitaConnection I M).curvatureTensor x (V x) u v := by
  have h := hV.lieDerivConnTensor_eq_zero x u v; rw [lieDerivConnTensor_def] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **Every Killing vector field is an affine Killing vector field.** -/
theorem IsKillingField.isAffineKillingField {V : Π x : M, TangentSpace I x}
    (hV : IsKillingField I V) : IsAffineKillingField I V := by
  rw [isAffineKillingField_iff_lieDerivConnTensor_eq_zero]
  refine ⟨hV.contMDiff, fun x u v ↦ ?_⟩
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [lieDerivConnTensor_def, hV.secondCovariantDerivative_eq_curvatureTensor hcov ht x u v,
    (CovariantDerivative.leviCivitaConnection I M).curvatureTensor_antisymm x u (V x),
    LinearMap.neg_apply, neg_add_cancel]

/-- **Parallelism of `𝓛_V g` for affine Killing fields**: if `V` is an affine Killing vector field,
then the covariant derivative of `lieDerivMetric I V` vanishes identically (`∇(𝓛_V g) = 0`). -/
theorem IsAffineKillingField.derivBilinearTensor_lieDerivMetric_eq_zero
    {V : Π x : M, TangentSpace I x} (hV : IsAffineKillingField I V)
    (x : M) (u v w : TangentSpace I x) :
    (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor
        (lieDerivMetric I V) x u v w = 0 := by
  rw [derivBilinearTensor_lieDerivMetric hV.contMDiff x u v w,
    hV.lieDerivConnTensor_eq_zero x w u, hV.lieDerivConnTensor_eq_zero x w v,
    inner_zero_left, inner_zero_right, add_zero]

/-- **Directional derivative of the divergence via Yano's connection tensor**: for any smooth
vector field `V` and orthonormal basis `b` of `T_x M`,
`d(div V)_x(w) = ∑ i, ⟪(𝓛_V ∇)_x(w, b i), b i⟫`. -/
private theorem mvfderiv_divergence_eq_sum_lieDerivConnTensor
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w : TangentSpace I x) :
    mvfderiv I (divergence I V) x w =
      ∑ i, inner ℝ (lieDerivConnTensor I V x w (b i)) (b i) := by
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have htr_fun : (fun y ↦ TauCeti.bilinFormTrace
      (ContinuousLinearMap.toLinearMap₁₂ (lieDerivMetric I V y))) =
      fun y ↦ 2 * divergence I V y := by
    funext y; let e := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [TauCeti.bilinFormTrace_eq_sum _ e, ← sum_lieDerivMetric_eq_two_mul_divergence V y e]; rfl
  have hdiv_d : MDiffAt (divergence I V) x :=
    (contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
      (by simpa using hV)).mdifferentiableAt (by simp)
  have htr := hcov.mvfderiv_bilinFormTrace
    (fun _ _ hσ hτ ↦ mdifferentiableAt_lieDerivMetric_apply hV hσ hτ) b w
  have hd2 : mvfderiv I (fun y ↦ 2 * divergence I V y) x w =
      2 * mvfderiv I (divergence I V) x w := by
    have hmul := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w)
      (mvfderiv_fun_mul (f := fun _ : M ↦ (2 : ℝ)) mdifferentiableAt_const hdiv_d)
    simpa only [add_apply, smul_apply, smul_eq_mul, mvfderiv_const, zero_apply, mul_zero,
      add_zero] using hmul
  rw [htr_fun, hd2] at htr
  have hsum : ∑ i, (CovariantDerivative.leviCivitaConnection I M).derivBilinearTensor
      (lieDerivMetric I V) x (b i) (b i) w =
      2 * ∑ i, inner ℝ (lieDerivConnTensor I V x w (b i)) (b i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [derivBilinearTensor_lieDerivMetric hV x (b i) (b i) w,
      real_inner_comm (b i) (lieDerivConnTensor I V x w (b i))]; ring
  linarith

/-- For an affine Killing vector field `V`, `d(div V) = 0` everywhere. -/
theorem IsAffineKillingField.mvfderiv_divergence_eq_zero
    {V : Π x : M, TangentSpace I x} (hV : IsAffineKillingField I V) (x : M) :
    mvfderiv I (divergence I V) x = 0 := by
  ext w; rw [mvfderiv_divergence_eq_sum_lieDerivConnTensor hV.contMDiff x
    (stdOrthonormalBasis ℝ (TangentSpace I x)) w]
  simp [hV.lieDerivConnTensor_eq_zero]

namespace IsConformalKillingFieldWith

/-- **Yano's conformal-affine integrability (`dσ = 0`)**: on a Hausdorff smooth Riemannian manifold
of dimension `1 ≤ Module.finrank ℝ E`, if `V` is simultaneously a conformal Killing vector field
with conformal factor `σ` and an affine Killing vector field, then `mvfderiv I σ x = 0` at every
point `x`. -/
theorem mvfderiv_conformalFactor_eq_zero_of_isAffineKillingField
    {σ : M → ℝ} {V : Π x : M, TangentSpace I x}
    (hVc : IsConformalKillingFieldWith I σ V) (hVa : IsAffineKillingField I V)
    (hdim : 1 ≤ Module.finrank ℝ E) (x : M) :
    mvfderiv I σ x = 0 := by
  ext v; simp only [zero_apply]
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i, inner ℝ (lieDerivConnTensor I V x (b i) v) (b i) = 0 := by
    simp [hVa.lieDerivConnTensor_eq_zero]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      inner ℝ (lieDerivConnTensor I V x (b i) v) (b i) =
        mvfderiv I σ x (b i) * inner ℝ v (b i) + mvfderiv I σ x v -
          inner ℝ (b i) v * inner ℝ (mgradient I σ x) (b i) := by
    rw [hVc.lieDerivConnTensor_eq x (b i) v, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, b.inner_eq_one, mul_one]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hcanc : ∑ i, mvfderiv I σ x (b i) * inner ℝ v (b i) =
      ∑ i, inner ℝ (b i) v * inner ℝ (mgradient I σ x) (b i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← inner_mgradient, real_inner_comm v (b i), mul_comm]
  have hconst_sum : ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)), mvfderiv I σ x v =
      (Module.finrank ℝ E : ℝ) * mvfderiv I σ x v := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      TauCeti.finrank_tangentSpace, nsmul_eq_mul]
  rw [hcanc, hconst_sum] at hsum
  exact (mul_eq_zero.1 (by linarith)).resolve_left (Nat.cast_ne_zero.2 (by omega))

/-- Under `mvfderiv_conformalFactor_eq_zero_of_isAffineKillingField`, `mgradient I σ x = 0`. -/
theorem mgradient_conformalFactor_eq_zero_of_isAffineKillingField
    {σ : M → ℝ} {V : Π x : M, TangentSpace I x}
    (hVc : IsConformalKillingFieldWith I σ V) (hVa : IsAffineKillingField I V)
    (hdim : 1 ≤ Module.finrank ℝ E) (x : M) :
    mgradient I σ x = 0 :=
  mgradient_eq_zero_iff.2 (hVc.mvfderiv_conformalFactor_eq_zero_of_isAffineKillingField hVa hdim x)

end IsConformalKillingFieldWith

/-- On a preconnected Hausdorff smooth Riemannian manifold of dimension `1 ≤ Module.finrank ℝ E`,
every vector field that is both conformal Killing and affine Killing is homothetic. -/
theorem IsConformalKillingField.isHomotheticField_of_isAffineKillingField [PreconnectedSpace M]
    {V : Π x : M, TangentSpace I x}
    (hVc : IsConformalKillingField I V) (hVa : IsAffineKillingField I V)
    (hdim : 1 ≤ Module.finrank ℝ E) :
    IsHomotheticField I V := by
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    obtain ⟨σ, hσ⟩ := isConformalKillingField_iff.1 hVc
    have hσ_diff : MDifferentiable I 𝓘(ℝ) σ :=
      (hσ.contMDiff_conformalFactor hdim).mdifferentiable (by simp)
    have hmf0 : ∀ y, mfderiv I 𝓘(ℝ) σ y = 0 := fun y ↦ by
      rw [← mvfderiv_eq_zero_iff]
      exact hσ.mvfderiv_conformalFactor_eq_zero_of_isAffineKillingField hVa hdim y
    refine isHomotheticField_iff.2 ⟨σ x₀, isHomotheticFieldWith_iff.2 (hσ.congr fun y ↦ ?_)⟩
    exact hσ_diff.apply_eq_of_mfderiv_eq_zero hmf0 y x₀
  · rw [not_nonempty_iff] at hne
    exact isHomotheticField_iff.2 ⟨0, isHomotheticFieldWith_iff.2
      ⟨hVa.contMDiff, fun _ _ _ _ x ↦ hne.elim x⟩⟩

end AffineKillingCharacterization

/-! ### 3. Covariant-derivative Hilbert–Schmidt norm and trace Cauchy–Schwarz inequality -/

section CovDerivSqNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

variable (I : ModelWithCorners ℝ E H) in
/-- The **pointwise squared Hilbert–Schmidt norm** `|∇V|²(x)` of the Levi-Civita covariant
derivative of a vector field `V` at `x : M`, defined in the standard orthonormal basis of `T_x M`
as `∑ i, ‖∇_{e_i} V(x)‖²` and independent of the orthonormal basis (`covDerivSqNorm_eq_sum`). -/
def covDerivSqNorm {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (V : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  ∑ i, ‖CovariantDerivative.leviCivitaConnection I M V x
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Definitional unfolding of `covDerivSqNorm`. -/
theorem covDerivSqNorm_def (V : Π x : M, TangentSpace I x) (x : M) :
    covDerivSqNorm I V x =
      ∑ i, ‖CovariantDerivative.leviCivitaConnection I M V x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2 := rfl

/-- Parseval expansion of `∑ i, ‖∇_{b i} V‖²` via `(u, v) ↦ ⟪∇_u V, v⟫`. -/
private theorem sum_norm_sq_leviCivitaConnection_eq_hilbertSchmidtNormSq {ι : Type*} [Fintype ι]
    (V : Π x : M, TangentSpace I x) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ‖CovariantDerivative.leviCivitaConnection I M V x (b i)‖ ^ 2 =
      LinearMap.BilinForm.hilbertSchmidtNormSq
        (((innerSL ℝ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ).comp
          (CovariantDerivative.leviCivitaConnection I M V x)).toLinearMap₁₂) := by
  rw [LinearMap.BilinForm.hilbertSchmidtNormSq_eq_sum _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_comm (b j), sq]

/-- **Orthonormal-basis independence of `covDerivSqNorm`**: `covDerivSqNorm I V x` equals
`∑ i, ‖∇_{b i} V(x)‖²` in every orthonormal basis `b` of `T_x M`. -/
theorem covDerivSqNorm_eq_sum {ι : Type*} [Fintype ι]
    (V : Π x : M, TangentSpace I x) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    covDerivSqNorm I V x = ∑ i, ‖CovariantDerivative.leviCivitaConnection I M V x (b i)‖ ^ 2 := by
  rw [covDerivSqNorm_def,
    sum_norm_sq_leviCivitaConnection_eq_hilbertSchmidtNormSq V x
      (stdOrthonormalBasis ℝ (TangentSpace I x)),
    sum_norm_sq_leviCivitaConnection_eq_hilbertSchmidtNormSq V x b]

/-- The squared covariant-derivative norm of the zero vector field vanishes everywhere. -/
@[simp, grind =]
theorem covDerivSqNorm_zero (x : M) : covDerivSqNorm I (0 : Π y : M, TangentSpace I y) x = 0 := by
  simp [covDerivSqNorm_def, CovariantDerivative.zero]

/-- Nonnegativity of `covDerivSqNorm`. -/
theorem covDerivSqNorm_nonneg (V : Π x : M, TangentSpace I x) (x : M) :
    0 ≤ covDerivSqNorm I V x := by
  rw [covDerivSqNorm_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Vanishing characterization of `covDerivSqNorm`**: `|∇V|²(x) = 0` if and only if `∇V_x = 0`. -/
@[simp, grind =]
theorem covDerivSqNorm_eq_zero_iff {V : Π x : M, TangentSpace I x} {x : M} :
    covDerivSqNorm I V x = 0 ↔ CovariantDerivative.leviCivitaConnection I M V x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [covDerivSqNorm_def, h]⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [covDerivSqNorm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  ext v; rw [← b.sum_repr' v, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, norm_eq_zero.1 (sq_eq_zero_iff.1 (h i (Finset.mem_univ i))), smul_zero]

/-- **Trace Cauchy–Schwarz inequality**: `(div V(x))² ≤ finrank ℝ E * covDerivSqNorm I V x`. -/
theorem divergence_sq_le_finrank_mul_covDerivSqNorm
    (V : Π x : M, TangentSpace I x) (x : M) :
    divergence I V x ^ 2 ≤ (Module.finrank ℝ E : ℝ) * covDerivSqNorm I V x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [divergence_eq_sum_inner I V x b, covDerivSqNorm_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun _ : Fin (Module.finrank ℝ (TangentSpace I x)) ↦ (1 : ℝ))
    (g := fun i ↦ inner ℝ (CovariantDerivative.leviCivitaConnection I M V x (b i)) (b i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    TauCeti.finrank_tangentSpace, nsmul_eq_mul, mul_one] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _))
  have hin : |inner ℝ (CovariantDerivative.leviCivitaConnection I M V x (b i)) (b i)| ≤
      ‖CovariantDerivative.leviCivitaConnection I M V x (b i)‖ := by
    simpa only [b.orthonormal.1 i, mul_one] using
      abs_real_inner_le_norm (CovariantDerivative.leviCivitaConnection I M V x (b i)) (b i)
  exact sq_le_sq.2 (hin.trans_eq (abs_norm _).symm)

/-- Smoothness of `covDerivSqNorm I V` on `M` for every smooth vector field `V`. -/
theorem contMDiff_covDerivSqNorm {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ) ∞ (covDerivSqNorm I V) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := CovariantDerivative.leviCivitaConnection I M
  have hcovV : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov V y)) := by
    rw [← contMDiffOn_univ]
    exact (inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff hV.contMDiffOn
  intro α
  have hx : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    mem_baseSet_trivializationAt E _ α
  have hU := (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx
  have hsum_cmd : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ i, inner ℝ (cov V y (Riemannian.Tensor.chartLocalFrame (I := I) α i y))
        (cov V y (Riemannian.Tensor.chartDualFrame (I := I) α i y))) α := by
    refine ContMDiffAt.sum fun i _ ↦ ?_
    have hfL := (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) α i).contMDiffAt hU
    have hfD := Riemannian.Tensor.contMDiffAt_chartDualFrame (I := I) (n := ∞) α hx i
    exact ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      ((hcovV α).clm_bundle_apply hfL) ((hcovV α).clm_bundle_apply hfD)
  refine hsum_cmd.congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  have hyc : y ∈ (chartAt H α).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let Q : LinearMap.BilinForm ℝ (TangentSpace I y) :=
    LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ (cov V y u) (cov V y v))
      (fun _ _ _ ↦ by simp only [map_add, inner_add_left])
      (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [map_add, inner_add_right])
      (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_right, smul_eq_mul])
  have hQ_tr : covDerivSqNorm I V y = TauCeti.bilinFormTrace Q := by
    rw [covDerivSqNorm_def,
      TauCeti.bilinFormTrace_eq_sum Q (stdOrthonormalBasis ℝ (TangentSpace I y))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Q, LinearMap.mk₂_apply, real_inner_self_eq_norm_sq, cov]
  let fb := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hy
  have hfb : ⇑fb = fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) α i y := funext fun i ↦
    (Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source (I := I) α hyc i).symm
  have hgram : Matrix.gram ℝ fb = Riemannian.Tensor.chartGramMatrix (I := I) α y := by
    ext i j
    rw [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply, hfb]
  have hinv : (Matrix.gram ℝ fb)⁻¹ = Riemannian.Tensor.chartInvGramMatrix (I := I) α y :=
    Matrix.inv_eq_left_inv
      (hgram ▸ Riemannian.Tensor.chartInvGramMatrix_mul_chartGramMatrix (I := I) α hyc)
  rw [hQ_tr, TauCeti.bilinFormTrace_eq_sum_inv_gram Q fb, hinv, hfb]
  simp only [Riemannian.Tensor.chartDualFrame_apply, Q, LinearMap.mk₂_apply, map_sum, map_smul,
    inner_sum, real_inner_smul_right]

/-- Continuity of `covDerivSqNorm I V` on `M` for every smooth vector field `V`. -/
theorem continuous_covDerivSqNorm {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
    Continuous (covDerivSqNorm I V) :=
  (contMDiff_covDerivSqNorm hV).continuous

end CovDerivSqNorm

/-! ### 4. Yano's pointwise divergence identity and 1952 integral formula -/

section YanoIdentityAndIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Yano's pointwise divergence identity**: for any smooth vector field `V` on a Hausdorff smooth
Riemannian manifold `(M, g)` and any `x : M`,
`div(∇_V V - (div V) V)(x) = Ric_x(V x, V x) + (1 / 2) |𝓛_V g|_x² - |∇V|²(x) - (div V(x))²`. -/
theorem divergence_leviCivita_self_sub_divergence_smul
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (x : M) :
    divergence I (fun y ↦
        CovariantDerivative.leviCivitaConnection I M V y (V y) - divergence I V y • V y) x =
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (V x) (V x) +
        (1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtNormSq
          (lieDerivMetric I V x).toLinearMap₁₂ -
        covDerivSqNorm I V x - divergence I V x ^ 2 := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hVV_cmd : CMDiff ∞ (T% (fun y ↦ cov V y (V y))) := cov.contMDiff_apply hV hV
  have hdiv_cmd : ContMDiff I 𝓘(ℝ) ∞ (divergence I V) :=
    contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) (by simpa using hV)
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hVVd : MDiffAt (T% (fun y ↦ cov V y (V y))) x := hVV_cmd.mdifferentiableAt (by simp)
  have hdivd : MDiffAt (divergence I V) x := hdiv_cmd.mdifferentiableAt (by simp)
  have hsmuld : MDiffAt (T% (divergence I V • V)) x := hdivd.smul_section hVd
  -- Split `div(∇_V V - (div V) V) = div(∇_V V) - (div V)² - d(div V)(V)`.
  have hsplit : divergence I (fun y ↦ cov V y (V y) - divergence I V y • V y) x =
      divergence I (fun y ↦ cov V y (V y)) x - divergence I V x ^ 2 -
        mvfderiv I (divergence I V) x (V x) := by
    have hsub_eq : (fun y ↦ cov V y (V y) - divergence I V y • V y) =
        (fun y ↦ cov V y (V y)) + -(divergence I V • V) := by
      funext y; simp [sub_eq_add_neg]
    rw [hsub_eq, divergence_add I (fun y ↦ cov V y (V y)) (-(divergence I V • V)) x hVVd
        (mdifferentiableAt_neg_section hsmuld),
      ← neg_one_smul ℝ (divergence I V • V), divergence_smul I (-1) _ x hsmuld,
      divergence_smul_function I (divergence I V) V x hdivd hVd]
    ring
  -- Express `div(∇_V V)` via `∇²V` and `∑ i, ⟪∇_{∇_{b i} V} V, b i⟫`.
  have hdiv_VV : divergence I (fun y ↦ cov V y (V y)) x =
      (∑ i, inner ℝ (cov.secondCovariantDerivative cov V x (b i) (V x)) (b i)) +
        ∑ i, inner ℝ (cov V x (cov V x (b i))) (b i) := by
    rw [divergence_eq_sum_inner I (fun y ↦ cov V y (V y)) x b, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 := cov.secondCovariantDerivative_apply cov hV x hV (b i)
    have hadd : cov (fun y ↦ cov V y (V y)) x (b i) =
        cov.secondCovariantDerivative cov V x (b i) (V x) + cov V x (cov V x (b i)) := by
      rw [h2]; abel
    rw [hadd, inner_add_left]
  -- Express `d(div V)_x(V x)` via `lieDerivConnTensor` and swap slots by symmetry.
  have hd_div : mvfderiv I (divergence I V) x (V x) =
      (∑ i, inner ℝ (cov.secondCovariantDerivative cov V x (b i) (V x)) (b i)) -
        cov.ricciTensor x (V x) (V x) := by
    rw [mvfderiv_divergence_eq_sum_lieDerivConnTensor hV x b (V x),
      cov.ricciTensor_eq_sum_inner x b (V x) (V x), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lieDerivConnTensor_comm hV x (V x) (b i), lieDerivConnTensor_def,
      cov.curvatureTensor_antisymm x (V x) (b i), LinearMap.neg_apply, inner_add_left,
      inner_neg_left, real_inner_comm (cov.curvatureTensor x (b i) (V x) (V x)) (b i)]
    ring
  -- Relate `∑ i, ⟪∇_{∇_{b i} V} V, b i⟫` to `(1 / 2) |𝓛_V g|² - |∇V|²`.
  have hquad : ∑ i, inner ℝ (cov V x (cov V x (b i))) (b i) =
      (1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtNormSq (lieDerivMetric I V x).toLinearMap₁₂ -
        covDerivSqNorm I V x := by
    have htr2 : ∑ i, inner ℝ (cov V x (cov V x (b i))) (b i) =
        ∑ i, ∑ j, inner ℝ (cov V x (b i)) (b j) * inner ℝ (cov V x (b j)) (b i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← b.sum_repr' (cov V x (b i))]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, real_inner_smul_left, real_inner_comm (b j)]
    have hHS_L : LinearMap.BilinForm.hilbertSchmidtNormSq (lieDerivMetric I V x).toLinearMap₁₂ =
        (∑ i, ∑ j, inner ℝ (cov V x (b i)) (b j) ^ 2) +
          2 * (∑ i, ∑ j, inner ℝ (cov V x (b i)) (b j) * inner ℝ (cov V x (b j)) (b i)) +
          ∑ i, ∑ j, inner ℝ (cov V x (b j)) (b i) ^ 2 := by
      rw [LinearMap.BilinForm.hilbertSchmidtNormSq_eq_sum _ b]
      have hterm (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :
          ((lieDerivMetric I V x).toLinearMap₁₂ (b i) (b j)) ^ 2 =
            (inner ℝ (cov V x (b i)) (b j) ^ 2 +
              2 * (inner ℝ (cov V x (b i)) (b j) * inner ℝ (cov V x (b j)) (b i))) +
              inner ℝ (cov V x (b j)) (b i) ^ 2 := by
        simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, lieDerivMetric_apply,
          real_inner_comm (b i) (cov V x (b j))]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcov_sq : covDerivSqNorm I V x = ∑ i, ∑ j, inner ℝ (cov V x (b i)) (b j) ^ 2 := by
      rw [covDerivSqNorm_def, sum_norm_sq_leviCivitaConnection_eq_hilbertSchmidtNormSq V x b,
        LinearMap.BilinForm.hilbertSchmidtNormSq_eq_sum _ b]; rfl
    have hswap_sq : (∑ i, ∑ j, inner ℝ (cov V x (b j)) (b i) ^ 2) =
        ∑ i, ∑ j, inner ℝ (cov V x (b i)) (b j) ^ 2 := Finset.sum_comm
    rw [htr2, hHS_L, hswap_sq, hcov_sq]; ring
  rw [hsplit, hdiv_VV, hd_div, hquad]; ring

section ClosedYano

variable [I.Boundaryless] [CompactSpace M]

/-- **Yano's Integral Formula (1952)**: on a compact smooth boundaryless Riemannian manifold
`(M, g)`, every smooth vector field `V` satisfies
`∫ x, (Ric(V, V) + (1 / 2) |𝓛_V g|² - |∇V|² - (div V)²) dVol_g = 0`. -/
theorem integral_yano_formula [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
    ∫ x, ((CovariantDerivative.leviCivitaConnection I M).ricciTensor x (V x) (V x) +
        (1 / 2 : ℝ) * LinearMap.BilinForm.hilbertSchmidtNormSq
          (lieDerivMetric I V x).toLinearMap₁₂ -
        covDerivSqNorm I V x - divergence I V x ^ 2) ∂TauCeti.riemannianVolume I M = 0 := by
  set cov := CovariantDerivative.leviCivitaConnection I M
  let W : Π y : M, TangentSpace I y := fun y ↦ cov V y (V y) - divergence I V y • V y
  have hdiv_cmd : ContMDiff I 𝓘(ℝ) ∞ (divergence I V) :=
    contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) (by simpa using hV)
  have hW : CMDiff ∞ (T% W) :=
    (cov.contMDiff_apply hV hV).sub_section (hdiv_cmd.smul_section hV)
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (divergence_leviCivita_self_sub_divergence_smul hV x).symm)]
  exact integral_divergence_eq_zero (hW.of_le (by simp)) (.of_compactSpace W)

/-- **Yano's conformal parallel theorem (1952), combined conclusion**: on a compact smooth
boundaryless Riemannian manifold of dimension `2 ≤ Module.finrank ℝ E`, every conformal Killing
vector field `V` satisfying `Ric_x(V x, V x) ≤ 0` everywhere is parallel (`∇V = 0`) and satisfies
`Ric_x(V x, V x) = 0` everywhere. -/
theorem IsConformalKillingField.leviCivitaConnection_eq_zero_and_ricci_eq_zero
    {V : Π x : M, TangentSpace I x} (hV : IsConformalKillingField I V)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (V x) (V x) ≤ 0) :
    (∀ x : M, CovariantDerivative.leviCivitaConnection I M V x = 0) ∧
      ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (V x) (V x) = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨σ, hσ⟩ := isConformalKillingField_iff.1 hV
  set cov := CovariantDerivative.leviCivitaConnection I M
  let W : Π y : M, TangentSpace I y := fun y ↦ cov V y (V y) - divergence I V y • V y
  have hdiv_cmd : ContMDiff I 𝓘(ℝ) ∞ (divergence I V) :=
    contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
      (by simpa using hσ.contMDiff)
  have hW : CMDiff ∞ (T% W) :=
    (cov.contMDiff_apply hσ.contMDiff hσ.contMDiff).sub_section (hdiv_cmd.smul_section hσ.contMDiff)
  set F : M → ℝ := fun x ↦ -divergence I W x
  have hF_cont : Continuous F :=
    (contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
      (by simpa using hW.of_le (by simp))).continuous.neg
  have hHS (x : M) :
      LinearMap.BilinForm.hilbertSchmidtNormSq (lieDerivMetric I V x).toLinearMap₁₂ =
        4 * (Module.finrank ℝ E : ℝ) * σ x ^ 2 := by
    classical
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [LinearMap.BilinForm.hilbertSchmidtNormSq_eq_sum _ b]
    have hrow (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        ∑ j, ((lieDerivMetric I V x).toLinearMap₁₂ (b i) (b j)) ^ 2 = 4 * σ x ^ 2 := by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
        (isConformalKillingFieldWith_iff_lieDerivMetric_eq.1 hσ).2 x,
        orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero, ite_pow, zero_pow
          two_ne_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      TauCeti.finrank_tangentSpace, nsmul_eq_mul]
    ring
  have hcov_ge (x : M) : (Module.finrank ℝ E : ℝ) * σ x ^ 2 ≤ covDerivSqNorm I V x := by
    have hcs := divergence_sq_le_finrank_mul_covDerivSqNorm V x
    rw [hσ.divergence_eq x] at hcs
    have hn : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 (by omega)
    nlinarith
  have hn_nn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) := by
    have hn2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    nlinarith
  have hF_decomp (x : M) :
      F x = -cov.ricciTensor x (V x) (V x) +
        (covDerivSqNorm I V x - (Module.finrank ℝ E : ℝ) * σ x ^ 2) +
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * σ x ^ 2 := by
    dsimp only [F, W]
    rw [divergence_leviCivita_self_sub_divergence_smul hσ.contMDiff x, hHS x, hσ.divergence_eq x]
    ring
  have hF_nonneg (x : M) : 0 ≤ F x := by
    rw [hF_decomp x]
    linarith [neg_nonneg.2 (hRic x), sub_nonneg.2 (hcov_ge x),
      mul_nonneg hn_nn1_pos.le (sq_nonneg (σ x))]
  have hF_zero (x : M) : F x = 0 := by
    by_contra hx
    have hpos : 0 < F x := lt_of_le_of_ne (hF_nonneg x) (Ne.symm hx)
    have hlint := TauCeti.lintegral_riemannianVolume_pos (I := I) hF_cont ⟨x, hpos⟩
    have hF_int : Integrable F (TauCeti.riemannianVolume I M) :=
      hF_cont.integrable_of_hasCompactSupport (.of_compactSpace F)
    have hint0 : ∫ y, F y ∂TauCeti.riemannianVolume I M = 0 := by
      dsimp only [F]
      rw [integral_neg, integral_divergence_eq_zero (hW.of_le (by simp)) (.of_compactSpace W),
        neg_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall hF_nonneg),
      hint0, ENNReal.ofReal_zero] at hlint
    exact lt_irrefl 0 hlint
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hFx := hF_zero x; rw [hF_decomp x] at hFx
    have h1 : 0 ≤ -cov.ricciTensor x (V x) (V x) := neg_nonneg.2 (hRic x)
    have h2 : 0 ≤ covDerivSqNorm I V x - (Module.finrank ℝ E : ℝ) * σ x ^ 2 :=
      sub_nonneg.2 (hcov_ge x)
    have h3 := mul_nonneg hn_nn1_pos.le (sq_nonneg (σ x))
    have hσ_sq : σ x ^ 2 = 0 := (mul_eq_zero.1 (by linarith)).resolve_left hn_nn1_pos.ne'
    rw [hσ_sq, mul_zero, sub_zero] at h2 hFx
    exact covDerivSqNorm_eq_zero_iff.1 (by linarith)
  · have hFx := hF_zero x; rw [hF_decomp x] at hFx
    have h1 : 0 ≤ -cov.ricciTensor x (V x) (V x) := neg_nonneg.2 (hRic x)
    linarith [sub_nonneg.2 (hcov_ge x), mul_nonneg hn_nn1_pos.le (sq_nonneg (σ x))]

/-- **Yano's conformal parallel theorem (1952)**: on a compact smooth boundaryless Riemannian
manifold of dimension `2 ≤ Module.finrank ℝ E`, any conformal Killing vector field `V` satisfying
`Ric_x(V x, V x) ≤ 0` everywhere is parallel (`∇V = 0`). -/
theorem IsConformalKillingField.leviCivitaConnection_eq_zero_of_ricciTensor_nonpos
    {V : Π x : M, TangentSpace I x} (hV : IsConformalKillingField I V)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (V x) (V x) ≤ 0)
    (x : M) :
    CovariantDerivative.leviCivitaConnection I M V x = 0 :=
  (hV.leviCivitaConnection_eq_zero_and_ricci_eq_zero hdim hRic).1 x

/-- Under `IsConformalKillingField.leviCivitaConnection_eq_zero_of_ricciTensor_nonpos` hypotheses,
`Ric_x(V x, V x) = 0` holds at every point `x : M`. -/
theorem IsConformalKillingField.ricciTensor_eq_zero_of_ricciTensor_nonpos
    {V : Π x : M, TangentSpace I x} (hV : IsConformalKillingField I V)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (V x) (V x) ≤ 0)
    (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (V x) (V x) = 0 :=
  (hV.leviCivitaConnection_eq_zero_and_ricci_eq_zero hdim hRic).2 x

/-- On a compact smooth boundaryless Riemannian manifold of dimension `2 ≤ Module.finrank ℝ E`,
every conformal Killing vector field with `Ric(V, V) ≤ 0` everywhere is a Killing vector field. -/
theorem IsConformalKillingField.isKillingField_of_ricciTensor_nonpos
    {V : Π x : M, TangentSpace I x} (hV : IsConformalKillingField I V)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ x : M, (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (V x) (V x) ≤ 0) :
    IsKillingField I V := by
  rw [isKillingField_iff_lieDerivMetric_eq_zero]
  refine ⟨hV.contMDiff, fun x ↦ ?_⟩
  ext u v
  simp [lieDerivMetric_apply, hV.leviCivitaConnection_eq_zero_of_ricciTensor_nonpos hdim hRic x]

/-- **Yano's conformal vanishing theorem (1952)**: on a compact smooth boundaryless Riemannian
manifold whose Ricci curvature is strictly negative on all nonzero tangent vectors, every conformal
Killing vector field vanishes identically. -/
theorem IsConformalKillingField.eq_zero_of_ricciTensor_neg
    {V : Π x : M, TangentSpace I x} (hV : IsConformalKillingField I V)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v < 0) :
    V = 0 := by
  rcases lt_or_ge (Module.finrank ℝ E) 2 with hlt | hdim
  · interval_cases hd : Module.finrank ℝ E
    · funext x
      have hsub : Subsingleton (TangentSpace I x) :=
        Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hd])
      exact hsub.elim (V x) 0
    · funext x
      set cov := CovariantDerivative.leviCivitaConnection I M
      let b := stdOrthonormalBasis ℝ (TangentSpace I x)
      have hcard : Module.finrank ℝ (TangentSpace I x) = 1 := by
        rw [TauCeti.finrank_tangentSpace, hd]
      let i₀ : Fin (Module.finrank ℝ (TangentSpace I x)) := ⟨0, by omega⟩
      have hb_ne : b i₀ ≠ 0 := b.orthonormal.ne_zero i₀
      have hR0 : cov.ricciTensor x (b i₀) (b i₀) = 0 := by
        rw [cov.ricciTensor_eq_sum_inner x b]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : j = i₀ := Fin.ext (by omega)
        rw [hj, cov.curvatureTensor_self x (b i₀), LinearMap.zero_apply, inner_zero_right]
      exact False.elim ((hRic x (b i₀) hb_ne).ne hR0)
  · have hnonpos (x : M) :
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x (V x) (V x) ≤ 0 := by
      by_cases hx : V x = 0
      · simp [hx]
      · exact (hRic x (V x) hx).le
    have hzero := hV.ricciTensor_eq_zero_of_ricciTensor_nonpos hdim hnonpos
    funext x
    by_contra hx
    exact (hRic x (V x) hx).ne (hzero x)

end ClosedYano

end YanoIdentityAndIntegral

/-! ### 5. Concrete non-degenerate Euclidean witnesses -/

section EuclideanWitnesses

/-- Computing `(𝓛_V ∇)_x(u, v)` on a flat inner-product space `F` for a smooth vector field `V`. -/
private theorem lieDerivConnTensor_model_space_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Π y : F, TangentSpace 𝓘(ℝ, F) y} (hV : CMDiff ∞ (T% V)) (x u₀ v₀ : F)
    {D₁ : F → F} (hD₁ : ∀ y, fderiv ℝ (fun z : F ↦ tangentSpaceCastModel 𝓘(ℝ, F) z (V z)) y v₀ =
      D₁ y)
    {D₂ : F →L[ℝ] F} (hD₂ : HasFDerivAt D₁ D₂ x) :
    tangentSpaceCastModel 𝓘(ℝ, F) x
      (lieDerivConnTensor 𝓘(ℝ, F) V x
        ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm u₀)
        ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm v₀)) = D₂ u₀ := by
  have hV_cd : ContDiff ℝ ∞ (fun z : F ↦ tangentSpaceCastModel 𝓘(ℝ, F) z (V z)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hV
  set cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F
  let Y : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm v₀
  let S : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, F) y).symm (D₁ y)
  have hY : CMDiff ∞ (T% Y) := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hcov_Y : cov Y = 0 := funext (leviCivitaConnection_const_model_space v₀)
  have hcov_VY : (fun y : F ↦ cov V y (Y y)) = S := by
    funext y
    have hconn := leviCivitaConnection_eq_fderiv_model_space (V := V)
      (hV_cd.differentiable (by simp) y) v₀
    apply (tangentSpaceCastModel 𝓘(ℝ, F) y).injective
    change NormedSpace.fromTangentSpace y (cov V y (Y y)) = tangentSpaceCastModel 𝓘(ℝ, F) y (S y)
    simp only [Y, S, ContinuousLinearEquiv.apply_symm_apply] at hconn ⊢; exact hconn.trans (hD₁ y)
  have hcov_S : tangentSpaceCastModel 𝓘(ℝ, F) x
      (cov S x ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm u₀)) = D₂ u₀ := by
    have hS_eq : (S : F → F) = D₁ := by
      change (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, F) y (S y)) = D₁
      simp only [S, ContinuousLinearEquiv.apply_symm_apply]
    have hconn := leviCivitaConnection_eq_fderiv_model_space (V := S) (x := x)
      (by rw [hS_eq]; exact hD₂.differentiableAt) u₀
    have hfS : fderiv ℝ (S : F → F) x = D₂ := by rw [hS_eq, hD₂.fderiv]
    simpa only [NormedSpace.fromTangentSpace, hfS] using hconn
  rw [lieDerivConnTensor_def, curvatureTensor_leviCivitaConnection_model_space x,
    LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
  have h2 := cov.secondCovariantDerivative_apply cov hV x hY
    ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm u₀)
  simp only [Y] at h2
  rw [h2, hcov_VY, hcov_Y, Pi.zero_apply, zero_apply, map_zero, sub_zero, hcov_S]

/-- **Every affine-linear vector field on a flat inner-product space is affine Killing**: for any
continuous linear endomorphism `A : F →L[ℝ] F` and translation vector `b : F` on a
finite-dimensional real inner-product space `F`, `V(x) = A x + b` satisfies
`IsAffineKillingField 𝓘(ℝ, F) V`. -/
theorem isAffineKillingField_affineLinear_model_space
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : F →L[ℝ] F) (b : F) :
    IsAffineKillingField 𝓘(ℝ, F)
      (fun x : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).symm (A x + b)) := by
  have hV_cmd : CMDiff ∞ (T% (fun x : F ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).symm (A x + b))) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    change ContDiff ℝ ∞ fun x : F ↦
      (tangentSpaceCastModel 𝓘(ℝ, F) x) ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm (A x + b))
    simp only [ContinuousLinearEquiv.apply_symm_apply]; exact A.contDiff.add contDiff_const
  rw [isAffineKillingField_iff_lieDerivConnTensor_eq_zero]
  refine ⟨hV_cmd, fun x u v ↦ (tangentSpaceCastModel 𝓘(ℝ, F) x).injective ?_⟩
  rw [map_zero, ← ContinuousLinearEquiv.symm_apply_apply (tangentSpaceCastModel 𝓘(ℝ, F) x) u,
    ← ContinuousLinearEquiv.symm_apply_apply (tangentSpaceCastModel 𝓘(ℝ, F) x) v]
  have heq := lieDerivConnTensor_model_space_eq hV_cmd x
    (tangentSpaceCastModel 𝓘(ℝ, F) x u) (tangentSpaceCastModel 𝓘(ℝ, F) x v)
    (fun _ ↦ by
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      exact congrArg (fun L : F →L[ℝ] F ↦ L _) (A.hasFDerivAt.add_const b).fderiv)
    (hasFDerivAt_const _ x)
  simpa using heq

/-- The anisotropic linear endomorphism `(x₀, x₁) ↦ (x₀, 2 x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclideanAnisotropicLinearCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) 2)

/-- Definitional unfolding of `euclideanAnisotropicLinearCLM`. -/
theorem euclideanAnisotropicLinearCLM_def :
    euclideanAnisotropicLinearCLM =
      (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) 2) := rfl

/-- Coordinate evaluation of `euclideanAnisotropicLinearCLM` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanAnisotropicLinearCLM_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    euclideanAnisotropicLinearCLM x i = if i = 0 then x 0 else 2 * x 1 := by
  fin_cases i <;> simp [euclideanAnisotropicLinearCLM_def, mul_comm]

/-- Zeroth coordinate of `euclideanAnisotropicLinearCLM x`. -/
@[simp, grind =]
theorem euclideanAnisotropicLinearCLM_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanAnisotropicLinearCLM x 0 = x 0 := by
  simp [euclideanAnisotropicLinearCLM_apply]

/-- First coordinate of `euclideanAnisotropicLinearCLM x`. -/
@[simp, grind =]
theorem euclideanAnisotropicLinearCLM_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanAnisotropicLinearCLM x 1 = 2 * x 1 := by
  simp [euclideanAnisotropicLinearCLM_apply]

/-- Positive witness: `V(x₀, x₁) = (x₀, 2 x₁)` on `EuclideanSpace ℝ (Fin 2)` is affine Killing. -/
theorem isAffineKillingField_euclideanAnisotropicLinear :
    IsAffineKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
          (euclideanAnisotropicLinearCLM x)) := by
  simpa only [add_zero] using
    isAffineKillingField_affineLinear_model_space euclideanAnisotropicLinearCLM 0

/-- Negative witness: `V(x₀, x₁) = (x₀, 2 x₁)` on `EuclideanSpace ℝ (Fin 2)` is NOT conformal
Killing. -/
theorem not_isConformalKillingField_euclideanAnisotropicLinear :
    ¬ IsConformalKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
          (euclideanAnisotropicLinearCLM x)) := by
  intro hC; obtain ⟨σ, hσ⟩ := isConformalKillingField_iff.1 hC
  rw [isConformalKillingFieldWith_model_space_iff] at hσ
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hσ; obtain ⟨_, hderiv⟩ := hσ
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have h0 := hderiv 0 e₀; have h1 := hderiv 0 e₁
  rw [euclideanAnisotropicLinearCLM.fderiv] at h0 h1
  have hAe0 : euclideanAnisotropicLinearCLM e₀ = e₀ := by ext i; fin_cases i <;> simp [e₀]
  have hAe1 : euclideanAnisotropicLinearCLM e₁ = (2 : ℝ) • e₁ := by ext i; fin_cases i <;> simp [e₁]
  have he0 : ‖e₀‖ = 1 := by simp [e₀]
  have he1 : ‖e₁‖ = 1 := by simp [e₁]
  rw [hAe0, real_inner_self_eq_norm_sq, he0, one_pow, mul_one] at h0
  rw [hAe1, real_inner_smul_left, real_inner_self_eq_norm_sq, he1, one_pow, mul_one, mul_one] at h1
  linarith

/-- Separation witness: on `EuclideanSpace ℝ (Fin 2)`, there exists an affine Killing vector field
that is not a conformal Killing vector field. -/
theorem exists_isAffineKillingField_not_isConformalKillingField_euclideanSpace :
    ∃ V : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x,
      IsAffineKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V ∧
        ¬ IsConformalKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V :=
  ⟨_, isAffineKillingField_euclideanAnisotropicLinear,
    not_isConformalKillingField_euclideanAnisotropicLinear⟩

/-- Negative witness: `Q(x) = (x₀²) • e₀` on `EuclideanSpace ℝ (Fin 2)` is NOT affine Killing. -/
theorem not_isAffineKillingField_euclideanQuadratic :
    ¬ IsAffineKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
          ((x 0 ^ 2) • EuclideanSpace.single 0 1)) := by
  intro hQ
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hpe0 : p₀ e₀ = 1 := by simp [p₀, e₀]
  have hD₁ (y : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z
          ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) z).symm ((z 0 ^ 2) • e₀))) y e₀ =
        (((2 : ℝ) • p₀).smulRight e₀) y := by
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (p₀ z ^ 2) • e₀)
        (((2 * p₀ y) • p₀).smulRight e₀) y := by
      simpa [pow_one] using (p₀.hasFDerivAt.pow 2).smul_const e₀
    change fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (p₀ z ^ 2) • e₀) y e₀ = _
    rw [hd.fderiv]; simp [hpe0, smul_eq_mul]
  have heval := lieDerivConnTensor_model_space_eq hQ.contMDiff 0 e₀ e₀
    hD₁ (((2 : ℝ) • p₀).smulRight e₀).hasFDerivAt
  rw [hQ.lieDerivConnTensor_eq_zero, map_zero] at heval
  have hc0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) heval) 0
  simp [hpe0, e₀] at hc0

/-- Negative witness: on `EuclideanSpace ℝ (Fin 2)`, the quadratic Kelvin conformal Killing field
along `e₀ = EuclideanSpace.single 0 1` is NOT an affine Killing vector field. -/
theorem not_isAffineKillingField_euclideanKelvin :
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ¬ IsAffineKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x).symm
          (inner ℝ a x • x - (‖x‖ ^ 2 / 2) • a)) := by
  intro a hAff
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp [finrank_euclideanSpace]
  exact not_isHomotheticField_euclideanKelvin
    ((isConformalKillingFieldWith_kelvin a).isConformalKillingField
      |>.isHomotheticField_of_isAffineKillingField hAff hdim)

/-- Converse separation witness: on `EuclideanSpace ℝ (Fin 2)`, there exists a conformal Killing
vector field that is not an affine Killing vector field. -/
theorem exists_isConformalKillingField_not_isAffineKillingField_euclideanSpace :
    ∃ V : Π x : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x,
      IsConformalKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V ∧
        ¬ IsAffineKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V :=
  ⟨_, (isConformalKillingFieldWith_kelvin (EuclideanSpace.single 0 1)).isConformalKillingField,
    not_isAffineKillingField_euclideanKelvin⟩

end EuclideanWitnesses

end TauCeti.Manifold
