module

public import PaperLib.Geometry.Riemannian.NonMetricConnection
public import PaperLib.Geometry.Riemannian.SemiSymmetricNonmetric

-- Only used for definitional access to Euclidean witness fields from `SemiSymmetricConnection`.
import all PaperLib.Geometry.Riemannian.SemiSymmetricConnection
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Agashe–Chafle `(0, 2)`-Tensor, Opposite Ricci Contractions, and Submanifold Prerequisites

This module extends `PaperLib.Geometry.Riemannian.NonMetricConnection` and
`PaperLib.Geometry.Riemannian.SemiSymmetricNonmetric` with the Agashe–Chafle `(0, 2)`-tensor
`s` and its metric trace `tr_g s`, the opposite and symmetrized Ricci contractions
(`oppositeRicciTensor`, `symmetrizedRicciTensor`), Riesz-dual and non-metricity properties of
`semiSymmetricNonMetricConnection`, the `s`-tensor curvature/Ricci/scalar identities, and concrete
Euclidean witnesses on `ℝ³` and `ℝ¹`.

## Main declarations

* `CovariantDerivative.semiSymmetricNonMetricOneForm_rieszDual`,
  `CovariantDerivative.mvfderiv_inner_eq_semiSymmetricNonMetricConnection`,
  `CovariantDerivative.not_isMetricCompatible_semiSymmetricNonMetricConnection` (building on
  `isTorsionFree_semiSymmetricNonMetricConnection_of_finrank_le_one`,
  `torsion_semiSymmetricNonMetricConnection_eq_zero_iff`, and
  `isTorsionFree_semiSymmetricNonMetricConnection_iff` from
  `PaperLib.Geometry.Riemannian.SemiSymmetricNonmetric`).
* `CovariantDerivative.agasheChafleSTensor`,
  `CovariantDerivative.agasheChafleSTensor_eq_semiSymmetricNonMetricAlpha`,
  `CovariantDerivative.agasheChafleSTensor_eq_mvfderiv_sub`,
  `CovariantDerivative.agasheChafleSTensorTrace`,
  `CovariantDerivative.agasheChafleSTensorTrace_eq_sum`,
  `CovariantDerivative.agasheChafleSTensorTrace_eq_divergence_sub`.
* Curvature and Ricci formulas in `CovariantDerivative`:
  `curvatureTensor_ssnm_eq_add_agasheChafleSTensor`,
  `inner_curvatureTensor_semiSymmetricNonMetricConnection`,
  `inner_curvatureTensor_semiSymmetricNonMetricConnection_of_hasSectionalCurvatureAt`,
  `ricciTensor_ssnm_eq_sub_agasheChafleSTensor`,
  `ricciTensor_semiSymmetricNonMetricConnection_sub_swap`,
  `oppositeRicciTensor`,
  `oppositeRicciTensor_eq_ricciTensor_of_isMetricCompatible`,
  `oppositeRicciTensor_semiSymmetricNonMetricConnection`,
  `symmetrizedRicciTensor`,
  `symmetrizedRicciTensor_eq_ricciTensor_of_isMetricCompatible`,
  `symmetrizedRicciTensor_semiSymmetricNonMetricConnection`,
  `scalarCurvature_ssnm_eq_sub_agasheChafleSTensorTrace`,
  `bilinFormTrace_oppositeRicciTensor_semiSymmetricNonMetricConnection`.
* Concrete Euclidean witnesses on `ℝ³` and `ℝ¹` extending `constUnitFieldEuclid3`,
  `rotFieldEuclid3`, and `constUnitFieldEuclid1`:
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_torsion`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_agasheChafleSTensor`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_curvature`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid3_ricci_ne_oppositeRicci`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_rot_euclid3_ricci_ne_swap`,
  `CovariantDerivative.semiSymmetricNonMetricConnection_const_euclid1_witness`.

## References

* N. S. Agashe and M. R. Chafle, *A semi-symmetric non-metric connection on a Riemannian manifold*,
  Indian J. Pure Appl. Math. 23 (1992), 399–409.
* H. A. Hayden, *Sub-spaces of a space with torsion*, Proc. London Math. Soc. (2) 34 (1932),
  27–50.
* K. Yano, *On semi-symmetric metric connection*, Rev. Roumaine Math. Pures Appl. 15 (1970),
  1579–1586.
-/

public section

open Bundle FiberBundle Manifold Module
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace CovariantDerivative

/-! ### Section 1: Riesz dual and universal non-metricity -/

section RieszAndTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Any continuous `1`-form `φ` yields a generator vector field via the fibrewise Riesz dual
`P x = Riemannian.Tensor.rieszDual (I := I) x (φ x)` satisfying `⟪y₀, P x⟫_ℝ = φ x y₀`, so the
associated perturbation one-form acts by `φ x y₀ • x₀`. -/
theorem semiSymmetricNonMetricOneForm_rieszDual
    (φ : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) (y₀ x₀ : TangentSpace I x) :
    semiSymmetricNonMetricOneForm I
        (fun y ↦ Riemannian.Tensor.rieszDual (I := I) y (φ y)) x y₀ x₀ =
      φ x y₀ • x₀ := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  rw [semiSymmetricNonMetricOneForm_apply, real_inner_comm, Riemannian.Tensor.inner_rieszDual]

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Non-metricity identity** for `semiSymmetricNonMetricConnection I M P`:
`d% ⟪Y, Z⟫ x (X x) - ⟪∇̃_X Y, Z⟫ - ⟪Y, ∇̃_X Z⟫ = -(⟪Y x, P x⟫ ⟪X x, Z x⟫ + ⟪Z x, P x⟫ ⟪X x, Y x⟫)`.
-/
theorem mvfderiv_inner_eq_semiSymmetricNonMetricConnection
    (P X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mvfderiv I (fun y ↦ ⟪Y y, Z y⟫_ℝ) x (X x) -
        ⟪semiSymmetricNonMetricConnection I M P Y x (X x), Z x⟫_ℝ -
        ⟪Y x, semiSymmetricNonMetricConnection I M P Z x (X x)⟫_ℝ =
      -(⟪Y x, P x⟫_ℝ * ⟪X x, Z x⟫_ℝ + ⟪Z x, P x⟫_ℝ * ⟪X x, Y x⟫_ℝ) := by
  rw [(isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X hY hZ]
  simp only [semiSymmetricNonMetricConnection_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (Y x) (X x)]
  ring

/-- Whenever `P ≠ 0` (in any dimension, including dimension one),
`semiSymmetricNonMetricConnection I M P` is not metric-compatible. -/
theorem not_isMetricCompatible_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : P ≠ 0) :
    ¬ CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x)
        (semiSymmetricNonMetricConnection I M P) := by
  intro hmet
  have hex : ∃ x : M, P x ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (funext h)
  obtain ⟨x, hx⟩ := hex
  have hzero := congrArg (fun T ↦ T x (P x) (P x) (P x))
    (isMetricCompatible_iff_derivMetricTensor_eq_zero.mp hmet)
  rw [derivMetricTensor_semiSymmetricNonMetricConnection] at hzero
  simp only [zero_apply, real_inner_self_eq_norm_sq] at hzero
  have hnorm : 0 < ‖P x‖ := norm_pos_iff.mpr hx
  nlinarith [sq_pos_of_pos hnorm]

end RieszAndTorsion

/-! ### Section 2: The Agashe–Chafle `(0, 2)`-tensor and its metric trace -/

section AgasheChafleTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **Agashe–Chafle `(0, 2)`-tensor** `s` associated with a vector field `P` on `(M, g)`:
`s(u, v) = ⟪∇̊_u P, v⟫ - ⟪u, P x⟫ ⟪v, P x⟫`, i.e. `(∇̊_u φ)(v) - φ(u) φ(v)` for `φ = ⟪P, ·⟫`. -/
def agasheChafleSTensor (P : Π x : M, TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ⟪leviCivitaConnection I M P x u, v⟫_ℝ - ⟪u, P x⟫_ℝ * ⟪v, P x⟫_ℝ)
    (fun u₁ u₂ v ↦ by simp only [map_add, inner_add_left]; ring)
    (fun c u v ↦ by simp only [map_smul, real_inner_smul_left, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [inner_add_right, inner_add_left]; ring)
    (fun c u v ↦ by simp only [real_inner_smul_right, real_inner_smul_left, smul_eq_mul]; ring)

/-- Pointwise evaluation of `agasheChafleSTensor`. -/
@[simp]
theorem agasheChafleSTensor_apply (P : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    agasheChafleSTensor I M P x u v =
      ⟪leviCivitaConnection I M P x u, v⟫_ℝ - ⟪u, P x⟫_ℝ * ⟪v, P x⟫_ℝ := by
  rfl

/-- For the zero generator field, `agasheChafleSTensor` vanishes identically. -/
@[simp]
theorem agasheChafleSTensor_zero (x : M) :
    agasheChafleSTensor I M (0 : Π y : M, TangentSpace I y) x = 0 := by
  ext u v
  simp [(leviCivitaConnection I M).zero]

/-- Characterization of `agasheChafleSTensor` in terms of the covariant derivative `(∇̊_X φ)(Y)`
of the metric-dual `1`-form `φ(Y) = ⟪P, Y⟫`: `s(X, Y) = (∇̊_X φ)(Y) - φ(X) φ(Y)`. -/
theorem agasheChafleSTensor_eq_mvfderiv_sub
    {P : Π x : M, TangentSpace I x} (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} {x : M}
    (hP : MDiffAt (T% P) x) (hY : MDiffAt (T% Y) x) :
    agasheChafleSTensor I M P x (X x) (Y x) =
      (mvfderiv I (fun y ↦ ⟪P y, Y y⟫_ℝ) x (X x) -
          ⟪P x, leviCivitaConnection I M Y x (X x)⟫_ℝ) -
        ⟪X x, P x⟫_ℝ * ⟪Y x, P x⟫_ℝ := by
  rw [(isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X hP hY]
  simp only [agasheChafleSTensor_apply]
  ring

/-- The metric trace `tr_g s(x)` of the Agashe–Chafle `(0, 2)`-tensor at `x`. -/
def agasheChafleSTensorTrace (P : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  TauCeti.bilinFormTrace (agasheChafleSTensor I M P x)

/-- The trace of `agasheChafleSTensor` for the zero generator field is `0`. -/
@[simp]
theorem agasheChafleSTensorTrace_zero (x : M) :
    agasheChafleSTensorTrace I M (0 : Π y : M, TangentSpace I y) x = 0 := by
  simp [agasheChafleSTensorTrace]

/-- Orthonormal-basis formula for `agasheChafleSTensorTrace`. -/
theorem agasheChafleSTensorTrace_eq_sum {ι : Type*} [Fintype ι]
    (P : Π x : M, TangentSpace I x) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    agasheChafleSTensorTrace I M P x = ∑ i, agasheChafleSTensor I M P x (b i) (b i) :=
  TauCeti.bilinFormTrace_eq_sum _ b

/-- Explicit divergence-norm formula: `tr_g s(x) = div P(x) - ‖P x‖²`. -/
theorem agasheChafleSTensorTrace_eq_divergence_sub
    (P : Π x : M, TangentSpace I x) (x : M) :
    agasheChafleSTensorTrace I M P x = TauCeti.Manifold.divergence I P x - ‖P x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum_P : ∑ i, ⟪b i, P x⟫_ℝ * ⟪b i, P x⟫_ℝ = ⟪P x, P x⟫_ℝ := by
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner (P x) (P x)
  rw [agasheChafleSTensorTrace_eq_sum I M P x b]
  simp only [agasheChafleSTensor_apply, Finset.sum_sub_distrib,
    ← TauCeti.Manifold.divergence_eq_sum_inner I P x b, hsum_P, real_inner_self_eq_norm_sq]

end AgasheChafleTensor

/-! ### Section 3: Curvature, standard and opposite Ricci tensors, and scalar curvature -/

section CurvatureAndRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Equivalence between `agasheChafleSTensor` and `CovariantDerivative.semiSymmetricNonMetricAlpha`:
`s(u, v) = α*(u, v) = ⟪∇̊_u P, v⟫ - ⟪u, P x⟫ ⟪v, P x⟫`. -/
theorem agasheChafleSTensor_eq_semiSymmetricNonMetricAlpha
    (P : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    agasheChafleSTensor I M P x u v = semiSymmetricNonMetricAlpha (I := I) P x u v := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [agasheChafleSTensor_apply, semiSymmetricNonMetricAlpha_def, real_inner_comm]

variable [T2Space M]

/-- **Agashe–Chafle curvature identity**: the `(1, 3)` curvature tensor of the Agashe–Chafle
semi-symmetric non-metric connection `∇̃` generated by a smooth vector field `P` satisfies
`R̃(u, v) w = R̊(u, v) w + s(u, w) • v - s(v, w) • u`. -/
theorem curvatureTensor_ssnm_eq_add_agasheChafleSTensor
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v w : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        agasheChafleSTensor I M P x u w • v -
        agasheChafleSTensor I M P x v w • u := by
  rw [curvatureTensor_semiSymmetricNonMetricConnection hP x u v w,
    ← agasheChafleSTensor_eq_semiSymmetricNonMetricAlpha,
    ← agasheChafleSTensor_eq_semiSymmetricNonMetricAlpha]
  abel

/-- Metric-lowered `(0, 4)` curvature identity for `semiSymmetricNonMetricConnection`:
`⟪R̃(u, v) w, z⟫ = ⟪R̊(u, v) w, z⟫ + s(u, w) ⟪v, z⟫ - s(v, w) ⟪u, z⟫`. -/
theorem inner_curvatureTensor_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v w z : TangentSpace I x) :
    ⟪(semiSymmetricNonMetricConnection I M P).curvatureTensor x u v w, z⟫_ℝ =
      ⟪(leviCivitaConnection I M).curvatureTensor x u v w, z⟫_ℝ +
        agasheChafleSTensor I M P x u w * ⟪v, z⟫_ℝ -
        agasheChafleSTensor I M P x v w * ⟪u, z⟫_ℝ := by
  rw [curvatureTensor_ssnm_eq_add_agasheChafleSTensor hP x u v w]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left]

/-- Specialization of `inner_curvatureTensor_semiSymmetricNonMetricConnection` when the underlying
Riemannian manifold has sectional curvature `c` at `x`:
`⟪R̃(u, v) w, z⟫ = c (⟪u, z⟫ ⟪v, w⟫ - ⟪u, w⟫ ⟪v, z⟫) + s(u, w) ⟪v, z⟫ - s(v, w) ⟪u, z⟫`. -/
theorem inner_curvatureTensor_semiSymmetricNonMetricConnection_of_hasSectionalCurvatureAt
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    {x : M} {c : ℝ}
    (hc : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) x c)
    (u v w z : TangentSpace I x) :
    ⟪(semiSymmetricNonMetricConnection I M P).curvatureTensor x u v w, z⟫_ℝ =
      c * (⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ - ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ) +
        agasheChafleSTensor I M P x u w * ⟪v, z⟫_ℝ -
        agasheChafleSTensor I M P x v w * ⟪u, z⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [inner_curvatureTensor_semiSymmetricNonMetricConnection hP x u v w z,
    hc.curvatureTensor_eq_smul_inner_sub (torsion_leviCivitaConnection_eq_zero I) u v w]
  simp only [real_inner_smul_left, inner_sub_left]
  ring

/-- **Agashe–Chafle standard Ricci formula**:
`Ric̃(u, v) = Ric̊(u, v) - (n - 1) * s(u, v)` on an `n`-dimensional Riemannian manifold. -/
theorem ricciTensor_ssnm_eq_sub_agasheChafleSTensor
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).ricciTensor x u v =
      (leviCivitaConnection I M).ricciTensor x u v -
        ((Module.finrank ℝ E : ℝ) - 1) * agasheChafleSTensor I M P x u v := by
  rw [ricciTensor_semiSymmetricNonMetricConnection hP x u v,
    ← agasheChafleSTensor_eq_semiSymmetricNonMetricAlpha]

/-- Antisymmetric part of the standard Ricci tensor of `semiSymmetricNonMetricConnection`:
`Ric̃(u, v) - Ric̃(v, u) = -(n - 1) * (⟪∇̊_u P, v⟫ - ⟪∇̊_v P, u⟫)`. -/
theorem ricciTensor_semiSymmetricNonMetricConnection_sub_swap
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M P).ricciTensor x u v -
        (semiSymmetricNonMetricConnection I M P).ricciTensor x v u =
      -((Module.finrank ℝ E : ℝ) - 1) *
        (⟪leviCivitaConnection I M P x u, v⟫_ℝ - ⟪leviCivitaConnection I M P x v, u⟫_ℝ) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hsymm :
      (leviCivitaConnection I M).ricciTensor x u v =
        (leviCivitaConnection I M).ricciTensor x v u :=
    IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x u v
  rw [ricciTensor_ssnm_eq_sub_agasheChafleSTensor hP x u v,
    ricciTensor_ssnm_eq_sub_agasheChafleSTensor hP x v u, hsymm]
  simp only [agasheChafleSTensor_apply]
  ring

end CurvatureAndRicci

section OppositeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **opposite Ricci tensor** of a smooth connection `cov` on a Riemannian tangent bundle,
defined basis-independently as the metric trace `tr_g ((w, z) ↦ ⟪R(u, w) z, v⟫)`. For
non-metric connections this contraction generally differs from `cov.ricciTensor`. -/
def oppositeRicciTensor (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ TauCeti.bilinFormTrace
      (LinearMap.mk₂ ℝ
        (fun w z ↦ ⟪cov.curvatureTensor x u w z, v⟫_ℝ)
        (fun w₁ w₂ z ↦ by simp only [map_add, LinearMap.add_apply, inner_add_left])
        (fun c w z ↦ by
          simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul])
        (fun w z₁ z₂ ↦ by simp only [map_add, inner_add_left])
        (fun c w z ↦ by simp only [map_smul, real_inner_smul_left, smul_eq_mul])))
    (fun u₁ u₂ v ↦ by
      rw [← map_add TauCeti.bilinFormTrace]
      congr 1; ext w z
      simp only [LinearMap.add_apply, LinearMap.mk₂_apply, map_add, inner_add_left])
    (fun c u v ↦ by
      rw [← map_smul TauCeti.bilinFormTrace]
      congr 1; ext w z
      simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, map_smul, real_inner_smul_left,
        smul_eq_mul])
    (fun u v₁ v₂ ↦ by
      rw [← map_add TauCeti.bilinFormTrace]
      congr 1; ext w z
      simp only [LinearMap.add_apply, LinearMap.mk₂_apply, inner_add_right])
    (fun c u v ↦ by
      rw [← map_smul TauCeti.bilinFormTrace]
      congr 1; ext w z
      simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, real_inner_smul_right, smul_eq_mul])

/-- Defining trace formula for `oppositeRicciTensor`. -/
theorem oppositeRicciTensor_def (x : M) (u v : TangentSpace I x) :
    oppositeRicciTensor cov x u v =
      TauCeti.bilinFormTrace
        (LinearMap.mk₂ ℝ
          (fun w z ↦ ⟪cov.curvatureTensor x u w z, v⟫_ℝ)
          (fun w₁ w₂ z ↦ by simp only [map_add, LinearMap.add_apply, inner_add_left])
          (fun c w z ↦ by
            simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, smul_eq_mul])
          (fun w z₁ z₂ ↦ by simp only [map_add, inner_add_left])
          (fun c w z ↦ by simp only [map_smul, real_inner_smul_left, smul_eq_mul])) := by
  rfl

/-- Orthonormal-basis formula for the opposite Ricci tensor:
`Ric*(u, v) = ∑ i, ⟪R(u, b i) (b i), v⟫`. -/
theorem oppositeRicciTensor_eq_sum {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    oppositeRicciTensor cov x u v = ∑ i, ⟪cov.curvatureTensor x u (b i) (b i), v⟫_ℝ := by
  rw [oppositeRicciTensor_def, TauCeti.bilinFormTrace_eq_sum _ b]
  simp only [LinearMap.mk₂_apply]

/-- For any smooth metric-compatible connection, the opposite Ricci tensor coincides with the
standard Ricci tensor. -/
theorem oppositeRicciTensor_eq_ricciTensor_of_isMetricCompatible
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) :
    oppositeRicciTensor cov x = cov.ricciTensor x := by
  ext u v
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [oppositeRicciTensor_eq_sum cov x b u v, cov.ricciTensor_eq_sum_inner x b u v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cov.curvatureTensor_antisymm x u (b i), LinearMap.neg_apply, inner_neg_left,
    hcov.inner_curvatureTensor_eq_neg x (b i) u (b i) v, neg_neg]

/-- The **symmetrized Ricci tensor** (averaged Ricci contraction) of a smooth connection:
`(1 / 2) • (cov.ricciTensor x + oppositeRicciTensor cov x)`. -/
def symmetrizedRicciTensor (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (1 / 2 : ℝ) • (cov.ricciTensor x + oppositeRicciTensor cov x)

/-- Pointwise evaluation of `symmetrizedRicciTensor`. -/
@[simp]
theorem symmetrizedRicciTensor_apply (x : M) (u v : TangentSpace I x) :
    symmetrizedRicciTensor cov x u v =
      (1 / 2 : ℝ) * (cov.ricciTensor x u v + oppositeRicciTensor cov x u v) := by
  simp [symmetrizedRicciTensor]
  ring

/-- For any smooth metric-compatible connection, the symmetrized Ricci tensor coincides with the
standard Ricci tensor. -/
theorem symmetrizedRicciTensor_eq_ricciTensor_of_isMetricCompatible
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) :
    symmetrizedRicciTensor cov x = cov.ricciTensor x := by
  ext u v
  simp only [symmetrizedRicciTensor_apply,
    oppositeRicciTensor_eq_ricciTensor_of_isMetricCompatible cov hcov x]
  ring

end OppositeRicci

section OppositeAndScalarFormulas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Agashe–Chafle opposite Ricci formula**:
`Ric̃*(u, v) = Ric̊(u, v) + s(u, v) - agasheChafleSTensorTrace I M P x * ⟪u, v⟫`. -/
theorem oppositeRicciTensor_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v : TangentSpace I x) :
    oppositeRicciTensor (semiSymmetricNonMetricConnection I M P) x u v =
      (leviCivitaConnection I M).ricciTensor x u v + agasheChafleSTensor I M P x u v -
        agasheChafleSTensorTrace I M P x * ⟪u, v⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum_s : ∑ i, agasheChafleSTensor I M P x u (b i) * ⟪b i, v⟫_ℝ =
      agasheChafleSTensor I M P x u v := by
    calc
      ∑ i, agasheChafleSTensor I M P x u (b i) * ⟪b i, v⟫_ℝ
        = ∑ i, ⟪b i, v⟫_ℝ • agasheChafleSTensor I M P x u (b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = agasheChafleSTensor I M P x u (∑ i, ⟪b i, v⟫_ℝ • b i) := by
          simp only [map_sum, map_smul]
      _ = agasheChafleSTensor I M P x u v := by rw [b.sum_repr' v]
  have hLC : ∑ i, ⟪(leviCivitaConnection I M).curvatureTensor x u (b i) (b i), v⟫_ℝ =
      (leviCivitaConnection I M).ricciTensor x u v := by
    rw [← oppositeRicciTensor_eq_sum (leviCivitaConnection I M) x b u v,
      oppositeRicciTensor_eq_ricciTensor_of_isMetricCompatible (leviCivitaConnection I M)
        (isMetricCompatible_leviCivitaConnection I) x]
  rw [oppositeRicciTensor_eq_sum _ x b u v]
  simp only [curvatureTensor_ssnm_eq_add_agasheChafleSTensor hP x,
    inner_add_left, inner_sub_left, real_inner_smul_left,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hLC, hsum_s, ← Finset.sum_mul,
    ← agasheChafleSTensorTrace_eq_sum I M P x b]

/-- Formula for the symmetrized (averaged) Ricci tensor of `semiSymmetricNonMetricConnection`:
`Ric̃^sym(u, v) = Ric̊(u, v) - ((n - 2) / 2) * s(u, v) - (1 / 2) * (tr_g s) * ⟪u, v⟫`. -/
theorem symmetrizedRicciTensor_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) (u v : TangentSpace I x) :
    symmetrizedRicciTensor (semiSymmetricNonMetricConnection I M P) x u v =
      (leviCivitaConnection I M).ricciTensor x u v -
        (((Module.finrank ℝ E : ℝ) - 2) / 2) * agasheChafleSTensor I M P x u v -
        (1 / 2 : ℝ) * agasheChafleSTensorTrace I M P x * ⟪u, v⟫_ℝ := by
  rw [symmetrizedRicciTensor_apply,
    ricciTensor_ssnm_eq_sub_agasheChafleSTensor hP x u v,
    oppositeRicciTensor_semiSymmetricNonMetricConnection hP x u v]
  ring

/-- **Agashe–Chafle scalar curvature formula**: the scalar curvature of `∇̃` satisfies
`r̃(x) = r̊(x) - (n - 1) * tr_g s(x)`. -/
theorem scalarCurvature_ssnm_eq_sub_agasheChafleSTensorTrace
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) :
    (semiSymmetricNonMetricConnection I M P).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature x -
        ((Module.finrank ℝ E : ℝ) - 1) * agasheChafleSTensorTrace I M P x := by
  rw [scalarCurvature_semiSymmetricNonMetricConnection hP x,
    agasheChafleSTensorTrace_eq_divergence_sub]

/-- The metric trace of the opposite Ricci tensor of `semiSymmetricNonMetricConnection` equals the
standard scalar curvature `r̃(x)`. -/
theorem bilinFormTrace_oppositeRicciTensor_semiSymmetricNonMetricConnection
    {P : Π x : M, TangentSpace I x} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M P) ∞]
    (x : M) :
    TauCeti.bilinFormTrace
        (oppositeRicciTensor (semiSymmetricNonMetricConnection I M P) x) =
      (semiSymmetricNonMetricConnection I M P).scalarCurvature x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [TauCeti.bilinFormTrace_eq_sum _ b, scalarCurvature_ssnm_eq_sub_agasheChafleSTensorTrace hP x,
    (leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  simp only [oppositeRicciTensor_semiSymmetricNonMetricConnection hP x,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← agasheChafleSTensorTrace_eq_sum I M P x b, b.inner_eq_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    TauCeti.finrank_tangentSpace]
  ring

end OppositeAndScalarFormulas

/-! ### Section 4: Concrete witnesses on Euclidean spaces -/

section EuclideanWitnesses

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E1" => EuclideanSpace ℝ (Fin 1)

private theorem constUnitFieldEuclid3_eq (x : E3) :
    constUnitFieldEuclid3 x = euclid3BasisVec x 0 :=
  rfl

private theorem inner_euclid3BasisVec (x : E3) (i j : Fin 3) :
    ⟪euclid3BasisVec x i, euclid3BasisVec x j⟫_ℝ = if i = j then 1 else 0 := by
  change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
  rw [EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]

private theorem norm_sq_euclid3BasisVec (x : E3) (i : Fin 3) :
    ‖euclid3BasisVec x i‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclid3BasisVec]; simp

private theorem contMDiff_constUnitFieldEuclid3 : CMDiff ∞ (T% constUnitFieldEuclid3) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

private theorem contMDiff_rotFieldEuclid3 : CMDiff ∞ (T% rotFieldEuclid3) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 rotLinearMapEuclid3.contDiff

/-- Smoothness of the Agashe–Chafle connection generated by `rotFieldEuclid3`. -/
instance instContMDiffCovariantDerivativeNonMetricRotEuclid3 :
    ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 rotFieldEuclid3) ∞ :=
  contMDiffCovariantDerivative_semiSymmetricNonMetricConnection contMDiff_rotFieldEuclid3

private theorem leviCivita_constUnitFieldEuclid3 (x : E3) :
    leviCivitaConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3 x = 0 :=
  TauCeti.Manifold.leviCivitaConnection_const_model_space (EuclideanSpace.single (0 : Fin 3) 1) x

private theorem leviCivita_rotFieldEuclid3 (x : E3) (i : Fin 3) :
    leviCivitaConnection 𝓘(ℝ, E3) E3 rotFieldEuclid3 x (euclid3BasisVec x i) =
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm
        (rotLinearMapEuclid3 (EuclideanSpace.single i (1 : ℝ))) := by
  have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space
    (F := E3) (V := rotFieldEuclid3) (x := x)
    rotLinearMapEuclid3.differentiableAt (EuclideanSpace.single i (1 : ℝ))
  have h' := congrArg (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm h
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h'
  have hfd : fderiv ℝ rotFieldEuclid3 x = rotLinearMapEuclid3 := rotLinearMapEuclid3.fderiv
  rwa [hfd] at h'

private theorem divergence_constUnitFieldEuclid3 (x : E3) :
    TauCeti.Manifold.divergence 𝓘(ℝ, E3) constUnitFieldEuclid3 x = 0 := by
  rw [TauCeti.Manifold.divergence_def, leviCivita_constUnitFieldEuclid3]; simp

private theorem finrank_euclid3 : Module.finrank ℝ E3 = 3 := by simp

private theorem constUnitFieldEuclid3_ne_zero : constUnitFieldEuclid3 ≠ 0 := by
  intro h0
  have h1 : ⟪constUnitFieldEuclid3 0, constUnitFieldEuclid3 0⟫_ℝ = 1 := by
    rw [constUnitFieldEuclid3_eq, inner_euclid3BasisVec]; simp
  rw [h0] at h1; simp at h1

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, the torsion satisfies
`T̃(e₀, e₁) = -e₁ ≠ 0`, so the connection is not torsion-free. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_torsion (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).torsion x
        (euclid3BasisVec x 0) (euclid3BasisVec x 1) = -(euclid3BasisVec x 1) ∧
      ¬ (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).IsTorsionFree := by
  refine ⟨?_, ?_⟩
  · rw [semiSymmetricNonMetricConnection_torsion, constUnitFieldEuclid3_eq]
    simp [inner_euclid3BasisVec, norm_sq_euclid3BasisVec]
  · rw [isTorsionFree_semiSymmetricNonMetricConnection_iff (by rw [finrank_euclid3]; decide)]
    exact constUnitFieldEuclid3_ne_zero

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, `s(u, v) = -⟪u, e₀⟫ ⟪v, e₀⟫` and
`tr_g s = -1`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_agasheChafleSTensor (x : E3) :
    (∀ u v : TangentSpace 𝓘(ℝ, E3) x,
      agasheChafleSTensor 𝓘(ℝ, E3) E3 constUnitFieldEuclid3 x u v =
        -(⟪u, euclid3BasisVec x 0⟫_ℝ * ⟪v, euclid3BasisVec x 0⟫_ℝ)) ∧
      agasheChafleSTensorTrace 𝓘(ℝ, E3) E3 constUnitFieldEuclid3 x = -1 := by
  refine ⟨fun u v ↦ ?_, ?_⟩
  · rw [agasheChafleSTensor_apply, leviCivita_constUnitFieldEuclid3, constUnitFieldEuclid3_eq]
    simp
  · rw [agasheChafleSTensorTrace_eq_divergence_sub, divergence_constUnitFieldEuclid3]
    have hnorm : ‖constUnitFieldEuclid3 x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, constUnitFieldEuclid3_eq]
      exact inner_euclid3BasisVec x 0 0
    rw [hnorm]; norm_num

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, `R̃(e₀, e₁) e₀ = -e₁`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_curvature (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).curvatureTensor x
        (euclid3BasisVec x 0) (euclid3BasisVec x 1) (euclid3BasisVec x 0) =
      -(euclid3BasisVec x 1) := by
  rw [curvatureTensor_ssnm_eq_add_agasheChafleSTensor contMDiff_constUnitFieldEuclid3 x,
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space,
    agasheChafleSTensor_apply, agasheChafleSTensor_apply, leviCivita_constUnitFieldEuclid3,
    constUnitFieldEuclid3_eq]
  simp [inner_euclid3BasisVec, norm_sq_euclid3BasisVec]

/-- On `EuclideanSpace ℝ (Fin 3)` with `P = e₀`, the standard and opposite Ricci contractions take
distinct values: `Ric̃(e₀, e₀) = 2 ≠ 0 = Ric̃*(e₀, e₀)` and
`Ric̃(e₁, e₁) = 0 ≠ 1 = Ric̃*(e₁, e₁)`. -/
theorem semiSymmetricNonMetricConnection_const_euclid3_ricci_ne_oppositeRicci (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).ricciTensor x
        (euclid3BasisVec x 0) (euclid3BasisVec x 0) = 2 ∧
      oppositeRicciTensor
          (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3) x
          (euclid3BasisVec x 0) (euclid3BasisVec x 0) = 0 ∧
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3).ricciTensor x
        (euclid3BasisVec x 1) (euclid3BasisVec x 1) = 0 ∧
      oppositeRicciTensor
          (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 constUnitFieldEuclid3) x
          (euclid3BasisVec x 1) (euclid3BasisVec x 1) = 1 := by
  have htr := (semiSymmetricNonMetricConnection_const_euclid3_agasheChafleSTensor x).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ricciTensor_ssnm_eq_sub_agasheChafleSTensor contMDiff_constUnitFieldEuclid3 x,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space,
      agasheChafleSTensor_apply, leviCivita_constUnitFieldEuclid3, finrank_euclid3,
      constUnitFieldEuclid3_eq]
    simp [norm_sq_euclid3BasisVec]
    norm_num
  · rw [oppositeRicciTensor_semiSymmetricNonMetricConnection contMDiff_constUnitFieldEuclid3 x,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space,
      agasheChafleSTensor_apply, leviCivita_constUnitFieldEuclid3, htr, constUnitFieldEuclid3_eq]
    simp [norm_sq_euclid3BasisVec]
  · rw [ricciTensor_ssnm_eq_sub_agasheChafleSTensor contMDiff_constUnitFieldEuclid3 x,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space,
      agasheChafleSTensor_apply, leviCivita_constUnitFieldEuclid3, finrank_euclid3,
      constUnitFieldEuclid3_eq]
    simp [inner_euclid3BasisVec]
  · rw [oppositeRicciTensor_semiSymmetricNonMetricConnection contMDiff_constUnitFieldEuclid3 x,
      TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space,
      agasheChafleSTensor_apply, leviCivita_constUnitFieldEuclid3, htr, constUnitFieldEuclid3_eq]
    simp [inner_euclid3BasisVec, norm_sq_euclid3BasisVec]

/-- On `EuclideanSpace ℝ (Fin 3)` with the rotational field `P(x) = (x₁, -x₀, 0)`, the standard
Ricci tensor of `semiSymmetricNonMetricConnection` is nonsymmetric:
`Ric̃(e₀, e₁) ≠ Ric̃(e₁, e₀)`. -/
theorem semiSymmetricNonMetricConnection_rot_euclid3_ricci_ne_swap (x : E3) :
    (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 rotFieldEuclid3).ricciTensor x
        (euclid3BasisVec x 0) (euclid3BasisVec x 1) ≠
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 rotFieldEuclid3).ricciTensor x
        (euclid3BasisVec x 1) (euclid3BasisVec x 0) := by
  intro heq
  have hsub := ricciTensor_semiSymmetricNonMetricConnection_sub_swap contMDiff_rotFieldEuclid3 x
    (euclid3BasisVec x 0) (euclid3BasisVec x 1)
  rw [heq, sub_self, leviCivita_rotFieldEuclid3, leviCivita_rotFieldEuclid3, finrank_euclid3]
    at hsub
  have hrot (v : E3) : rotLinearMapEuclid3 v =
      v 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
        v 0 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := rfl
  have h01 : ⟪(tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (rotLinearMapEuclid3
      (EuclideanSpace.single 0 (1 : ℝ))), euclid3BasisVec x 1⟫_ℝ = -1 := by
    change ⟪rotLinearMapEuclid3 (EuclideanSpace.single 0 (1 : ℝ)),
      EuclideanSpace.single 1 1⟫_ℝ = -1
    rw [hrot]
    simp
  have h10 : ⟪(tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (rotLinearMapEuclid3
      (EuclideanSpace.single 1 (1 : ℝ))), euclid3BasisVec x 0⟫_ℝ = 1 := by
    change ⟪rotLinearMapEuclid3 (EuclideanSpace.single 1 (1 : ℝ)),
      EuclideanSpace.single 0 1⟫_ℝ = 1
    rw [hrot]
    simp
  rw [h01, h10] at hsub; norm_num at hsub

/-- **Dimension-one sharpness**: on `EuclideanSpace ℝ (Fin 1)`, the constant unit field `e₀` is
nonzero, and `semiSymmetricNonMetricConnection` generated by `e₀` is torsion-free yet not
metric-compatible. -/
theorem semiSymmetricNonMetricConnection_const_euclid1_witness :
    constUnitFieldEuclid1 ≠ 0 ∧
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E1) E1 constUnitFieldEuclid1).IsTorsionFree ∧
      ¬ CovariantDerivative.IsMetricCompatible (V := fun x : E1 ↦ TangentSpace 𝓘(ℝ, E1) x)
        (semiSymmetricNonMetricConnection 𝓘(ℝ, E1) E1 constUnitFieldEuclid1) := by
  have hne : constUnitFieldEuclid1 ≠ 0 := by
    intro h0
    have h1 : ⟪constUnitFieldEuclid1 0, constUnitFieldEuclid1 0⟫_ℝ = 1 := by
      change ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), EuclideanSpace.single (0 : Fin 1) 1⟫_ℝ = 1
      rw [EuclideanSpace.inner_single_left]; simp
    rw [h0] at h1; simp at h1
  exact ⟨hne,
    isTorsionFree_semiSymmetricNonMetricConnection_of_finrank_le_one (by simp)
      constUnitFieldEuclid1,
    not_isMetricCompatible_semiSymmetricNonMetricConnection hne⟩

end EuclideanWitnesses

end CovariantDerivative

end
