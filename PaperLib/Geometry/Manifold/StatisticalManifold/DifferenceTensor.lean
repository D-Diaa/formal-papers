module

public import PaperLib.Geometry.AffineDifferentialGeometry.DuallyFlat

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Difference Tensor Symmetries, Kurose–Lauritzen Bijection, and Opozda's Difference-Bracket

This module develops the self-adjointness and symmetry theory of the difference tensor
$K = -\frac{1}{2} A^{g,\nabla}$ on smooth manifolds equipped with a smooth symmetric nondegenerate
metric $g$, establishes the Kurose–Lauritzen characterization of statistical connections as
perturbations $\nabla^{\mathrm{LC}} + K$ of a Levi-Civita connection by symmetric $g$-self-adjoint
$(1, 2)$ tensor fields together with bidirectional $C^\infty$ smoothness bridges, and introduces
Opozda's algebraic difference-bracket tensor
$[K, K]_x(u, v)z = K_x(u, K_x(v, z)) - K_x(v, K_x(u, z))$ along with all four of its Riemann-type
algebraic curvature symmetries.

## Main definitions

- `PaperLib.StatisticalManifold.IsSymmetricDifferenceField`: symmetric $g$-self-adjoint $(1, 2)$
  tensor fields on the tangent bundle.
- `PaperLib.StatisticalManifold.differenceBracket`: Opozda's algebraic difference-bracket tensor
  $[K, K]_x(u, v)z$.

## Main results

- `PaperLib.Manifold.isTorsionFree_addOneForm_iff`,
  `PaperLib.Manifold.contMDiffCovariantDerivative_addOneForm`: torsion-freeness characterization
  and $C^\infty$ regularity preservation under `CovariantDerivative.addOneForm`.
- `PaperLib.StatisticalManifold.apply_differenceTensor_symm`,
  `PaperLib.StatisticalManifold.IsCodazziPair.apply_differenceTensor_symm`,
  `PaperLib.StatisticalManifold.IsCodazziPair.apply_differenceTensor_left_symm`,
  `PaperLib.StatisticalManifold.inner_differenceTensor_symm`: $g$-self-adjointness and Riemannian
  inner-product symmetry of `differenceTensor`.
- `PaperLib.StatisticalManifold.isStatisticalConnection_addOneForm_iff`,
  `PaperLib.StatisticalManifold.differenceTensor_addOneForm`,
  `PaperLib.StatisticalManifold.cubicForm_addOneForm_apply`,
  `PaperLib.StatisticalManifold.conjugateConnection_addOneForm`,
  `PaperLib.StatisticalManifold.contMDiff_differenceTensor_apply`: the Kurose–Lauritzen bijection
  and smoothness of `differenceTensor` on Hausdorff smooth manifolds.
- `PaperLib.StatisticalManifold.differenceBracket_self`,
  `PaperLib.StatisticalManifold.differenceBracket_swap`,
  `PaperLib.StatisticalManifold.apply_differenceBracket_swap_first`,
  `PaperLib.StatisticalManifold.IsCodazziPair.differenceBracket_bianchi`,
  `PaperLib.StatisticalManifold.IsCodazziPair.apply_differenceBracket_swap_last`,
  `PaperLib.StatisticalManifold.IsCodazziPair.apply_differenceBracket_pair_symm`: the four
  algebraic curvature symmetries of Opozda's difference-bracket tensor $[K, K]$.

## References

- S.-i. Amari and H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs 191, AMS, 2007, DOI `10.1090/mmono/191`.
- T. Kurose, *Dual connections and affine geometry*, Math. Z. 203 (1990), 115–121,
  DOI `10.1007/bf02570725`.
- S. L. Lauritzen, *Statistical Manifolds*, IMS Lecture Notes–Monograph Series, 1987,
  DOI `10.1214/lnms/1215467061`.
- B. Opozda, *Bochner's technique for statistical structures*, Ann. Global Anal. Geom. 48 (2015),
  357–395, DOI `10.1007/s10455-015-9475-z`.
- B. Opozda, *A sectional curvature for statistical structures*, Linear Algebra Appl. 497 (2016),
  134–161, DOI `10.1016/j.laa.2016.02.021`.
-/

public section

noncomputable section

open Bundle FiberBundle Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace PaperLib.Manifold

section TorsionFree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Perturbing a torsion-free connection on `TM` by an endomorphism-valued `1`-form `A` yields a
torsion-free connection if and only if `A` is symmetric at every point. -/
theorem isTorsionFree_addOneForm_iff
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree)
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    (cov.addOneForm A).IsTorsionFree ↔
      ∀ (x : M) (u v : TangentSpace I x), A x u v = A x v u := by
  refine ⟨fun htA x u v ↦ ?_, fun hA ↦ CovariantDerivative.isTorsionFree_addOneForm ht hA⟩
  have hU := mdifferentiableAt_extend I E u
  have hV := mdifferentiableAt_extend I E v
  have h1 := (CovariantDerivative.isTorsionFree_iff _).mp htA hV hU
  have h2 := (CovariantDerivative.isTorsionFree_iff _).mp ht hV hU
  simp only [CovariantDerivative.addOneForm_apply, add_apply, extend_apply_self] at h1 h2
  exact sub_eq_zero.mp (by
    calc A x u v - A x v u
      _ = ((cov (extend E u) x v + A x u v) - (cov (extend E v) x u + A x v u)) -
            (cov (extend E u) x v - cov (extend E v) x u) := by abel
      _ = mlieBracket I (extend E v) (extend E u) x -
            mlieBracket I (extend E v) (extend E u) x := by rw [h1, h2]
      _ = 0 := sub_self _)

end TorsionFree

section SmoothAddOneForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Adding an endomorphism-valued `1`-form `K` that sends smooth vector fields to smooth vector
fields preserves `C^∞` regularity of a covariant derivative on the tangent bundle of a Hausdorff
smooth manifold. -/
theorem contMDiffCovariantDerivative_addOneForm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hK : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% (fun x ↦ K x (X x) (Y x)))) :
    CovariantDerivative.ContMDiffCovariantDerivative (cov.addOneForm K) ∞ where
  contMDiff.contMDiff {Z} hZ := by
    let _ : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
    let _ : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
    rw [contMDiffOn_univ] at hZ ⊢
    have hZ' : CMDiff ∞ (T% Z) := by simpa using hZ
    refine (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := E) (V := TangentSpace I)
      (G := E) (W := TangentSpace I) (fun y : M ↦ (cov.addOneForm K) Z y)).2 fun X hX ↦ ?_
    exact (cov.contMDiff_apply hX (by simpa using hZ')).add_section (hK hZ' hX)

end SmoothAddOneForm

end PaperLib.Manifold

namespace PaperLib.StatisticalManifold

open TauCeti.Manifold

section SymmetricDifferenceField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A `(1, 2)` tensor field `K` on `TM` is a symmetric difference field with respect to `g` when
`K_x(u, v) = K_x(v, u)` and `g_x(u, K_x(v, w)) = g_x(v, K_x(u, w))` for all `x : M` and
`u, v, w ∈ T_x M`. -/
def IsSymmetricDifferenceField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  (∀ (x : M) (u v : TangentSpace I x), K x u v = K x v u) ∧
    ∀ (x : M) (u v w : TangentSpace I x), g x u (K x v w) = g x v (K x u w)

/-- Definitional characterization of `IsSymmetricDifferenceField`. -/
theorem isSymmetricDifferenceField_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsSymmetricDifferenceField g K ↔
      (∀ (x : M) (u v : TangentSpace I x), K x u v = K x v u) ∧
        ∀ (x : M) (u v w : TangentSpace I x), g x u (K x v w) = g x v (K x u w) :=
  Iff.rfl

/-- Symmetry of a `g`-symmetric difference field in its two tangent-vector arguments. -/
theorem IsSymmetricDifferenceField.swap
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hK : IsSymmetricDifferenceField g K) (x : M) (u v : TangentSpace I x) :
    K x u v = K x v u :=
  hK.1 x u v

/-- Metric self-adjointness `g_x(u, K_x(v, w)) = g_x(v, K_x(u, w))` of a symmetric difference
field. -/
theorem IsSymmetricDifferenceField.apply_symm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hK : IsSymmetricDifferenceField g K) (x : M) (u v w : TangentSpace I x) :
    g x u (K x v w) = g x v (K x u w) :=
  hK.2 x u v w

/-- Left-slot metric self-adjointness `g_x(K_x(u, v), w) = g_x(v, K_x(u, w))` of a symmetric
difference field. -/
theorem IsSymmetricDifferenceField.apply_left_symm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hK : IsSymmetricDifferenceField g K) (x : M) (u v w : TangentSpace I x) :
    g x (K x u v) w = g x v (K x u w) := by
  rw [g.apply_comm, hK.swap x u v, hK.apply_symm x w v u, hK.swap x w u]

/-- Negating a symmetric difference field preserves `IsSymmetricDifferenceField`. -/
theorem IsSymmetricDifferenceField.neg
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hK : IsSymmetricDifferenceField g K) :
    IsSymmetricDifferenceField g (-K) := by
  refine ⟨fun x u v ↦ ?_, fun x u v w ↦ ?_⟩
  · simp only [Pi.neg_apply, neg_apply, hK.swap x u v]
  · simp only [Pi.neg_apply, neg_apply, map_neg, hK.apply_symm x u v w]

/-- Scaling a symmetric difference field by a real scalar preserves `IsSymmetricDifferenceField`. -/
theorem IsSymmetricDifferenceField.smul
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hK : IsSymmetricDifferenceField g K) (c : ℝ) :
    IsSymmetricDifferenceField g (c • K) := by
  refine ⟨fun x u v ↦ ?_, fun x u v w ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_apply, hK.swap x u v]
  · simp only [Pi.smul_apply, smul_apply, map_smul, hK.apply_symm x u v w]

/-- The zero `(1, 2)` tensor field is a symmetric difference field for any `g`. -/
theorem isSymmetricDifferenceField_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsSymmetricDifferenceField g 0 :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp⟩

end SymmetricDifferenceField

section DifferenceTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Along any fixed differentiation direction `w`, the operator `v ↦ K_x(v, w)` is `g`-self-adjoint:
`g_x(u, K_x(v, w)) = g_x(v, K_x(u, w))`. -/
theorem apply_differenceTensor_symm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v w : TangentSpace I x) :
    g x u (g.differenceTensor cov x v w) = g x v (g.differenceTensor cov x u w) := by
  have h1 := g.neg_two_mul_apply_differenceTensor_eq_cubicForm cov x v w u
  have h2 := g.neg_two_mul_apply_differenceTensor_eq_cubicForm cov x u w v
  rw [g.apply_comm x _ u] at h1
  rw [g.apply_comm x _ v] at h2
  linarith [g.cubicForm_swap_second_third cov x w v u]

/-- For a Codazzi pair `(g, cov)`, the operator `v ↦ K_x(w, v)` is `g`-self-adjoint:
`g_x(u, K_x(w, v)) = g_x(v, K_x(w, u))`. -/
theorem IsCodazziPair.apply_differenceTensor_symm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcod : g.IsCodazziPair cov) (x : M) (w u v : TangentSpace I x) :
    g x u (g.differenceTensor cov x w v) = g x v (g.differenceTensor cov x w u) := by
  rw [hcod.differenceTensor_swap x w v, hcod.differenceTensor_swap x w u,
    StatisticalManifold.apply_differenceTensor_symm g cov x u v w]

/-- For a Codazzi pair `(g, cov)`, `g_x(K_x(u, v), w) = g_x(v, K_x(u, w))` for all
`u, v, w ∈ T_x M`. -/
theorem IsCodazziPair.apply_differenceTensor_left_symm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcod : g.IsCodazziPair cov) (x : M) (u v w : TangentSpace I x) :
    g x (g.differenceTensor cov x u v) w = g x v (g.differenceTensor cov x u w) := by
  rw [g.apply_comm, IsCodazziPair.apply_differenceTensor_symm hcod x u w v]

/-- For a Codazzi pair `(g, cov)`, the difference tensor `g.differenceTensor cov` is a symmetric
difference field with respect to `g`. -/
theorem IsCodazziPair.isSymmetricDifferenceField_differenceTensor
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcod : g.IsCodazziPair cov) :
    IsSymmetricDifferenceField g (g.differenceTensor cov) :=
  ⟨hcod.differenceTensor_swap, StatisticalManifold.apply_differenceTensor_symm g cov⟩

/-- `g.differenceTensor cov` is a symmetric difference field with respect to `g` if and only if
`(g, cov)` is a Codazzi pair. -/
theorem isSymmetricDifferenceField_differenceTensor_iff_isCodazziPair
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    IsSymmetricDifferenceField g (g.differenceTensor cov) ↔ g.IsCodazziPair cov := by
  refine ⟨fun hK ↦ (g.isCodazziPair_def cov).mpr fun x u v w ↦ ?_,
    IsCodazziPair.isSymmetricDifferenceField_differenceTensor⟩
  rw [← g.neg_two_mul_apply_differenceTensor_eq_cubicForm cov x v u w,
    ← g.neg_two_mul_apply_differenceTensor_eq_cubicForm cov x u v w, hK.swap x v u]

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a smooth Riemannian manifold, `⟪u, K_x(v, w)⟫ = ⟪v, K_x(u, w)⟫` for every connection
`cov` on `TM`. -/
theorem inner_differenceTensor_symm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v w : TangentSpace I x) :
    inner ℝ u ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).differenceTensor cov x v w) =
      inner ℝ v
        ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).differenceTensor cov x u w) := by
  simpa only [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
    apply_differenceTensor_symm (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x u v w

/-- On a smooth Riemannian manifold, for a Codazzi pair `(ofRiemannianBundle I M, cov)`,
`⟪K_x(u, v), w⟫ = ⟪v, K_x(u, w)⟫`. -/
theorem IsCodazziPair.inner_differenceTensor_left_symm
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcod : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsCodazziPair cov) (x : M)
    (u v w : TangentSpace I x) :
    inner ℝ ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).differenceTensor cov x u v) w =
      inner ℝ v
        ((ContMDiffNondegenerateMetric.ofRiemannianBundle I M).differenceTensor cov x u w) := by
  simpa only [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
    IsCodazziPair.apply_differenceTensor_left_symm hcod x u v w

end Riemannian

private theorem cubicForm_addOneForm_of_isMetricCompatible
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hmc : g.IsMetricCompatible covLC)
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) (u v w : TangentSpace I x) :
    g.cubicForm (covLC.addOneForm K) x u v w = -g x (K x v u) w - g x v (K x w u) := by
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun z ↦ g z (σ z) (τ z)) x := fun _ _ ↦ g.mdifferentiableAt_apply
  have h0 : covLC.derivBilinearTensor g x v w u = 0 := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero.mp hmc x]
    rfl
  rw [g.cubicForm_apply, (covLC.addOneForm K).derivBilinearTensor_apply_eq_extend hb]
  rw [covLC.derivBilinearTensor_apply_eq_extend hb] at h0
  simp only [CovariantDerivative.addOneForm_apply, add_apply, extend_apply_self, map_add] at h0 ⊢
  linarith

/-- For a `g`-compatible connection `covLC` and a symmetric difference field `K`, the cubic form of
`covLC.addOneForm K` evaluates to `-2 * g_x(K_x(v, w), u)`. -/
theorem cubicForm_addOneForm_apply
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hmc : g.IsMetricCompatible covLC)
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hK : IsSymmetricDifferenceField g K) (x : M) (u v w : TangentSpace I x) :
    g.cubicForm (covLC.addOneForm K) x u v w = -2 * g x (K x v w) u := by
  rw [cubicForm_addOneForm_of_isMetricCompatible hmc K x u v w]
  have h1 : g x (K x v u) w = g x (K x v w) u := by
    rw [hK.apply_left_symm x v u w, g.apply_comm x u, hK.apply_left_symm x v w u, g.apply_comm]
  have h2 : g x v (K x w u) = g x (K x v w) u := by
    rw [hK.swap x w u, ← hK.apply_symm x u v w, g.apply_comm]
  linarith

/-- For a `g`-compatible connection `covLC` and a symmetric difference field `K`, the difference
tensor of `covLC.addOneForm K` recovers `K`. -/
theorem differenceTensor_addOneForm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hmc : g.IsMetricCompatible covLC)
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hK : IsSymmetricDifferenceField g K) (x : M) :
    g.differenceTensor (covLC.addOneForm K) x = K x := by
  ext y u
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun z ↦ ?_
  change g x (g.differenceTensor (covLC.addOneForm K) x y u - K x y u) z = 0
  rw [map_sub, sub_apply]
  have h1 := g.neg_two_mul_apply_differenceTensor_eq_cubicForm (covLC.addOneForm K) x y u z
  rw [cubicForm_addOneForm_apply hmc hK x u y z] at h1
  have h2 : g x (K x y z) u = g x (K x y u) z := by
    rw [hK.apply_left_symm x y z u, g.apply_comm x z, hK.apply_left_symm x y u z, g.apply_comm]
  linarith

/-- For a `g`-compatible connection `covLC` and a symmetric difference field `K`, the `g`-conjugate
connection of `covLC.addOneForm K` is `covLC.addOneForm (-K)`. -/
theorem conjugateConnection_addOneForm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hmc : g.IsMetricCompatible covLC)
    {K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hK : IsSymmetricDifferenceField g K) :
    g.conjugateConnection (covLC.addOneForm K) = covLC.addOneForm (-K) := by
  ext Z x v
  have hsub := g.two_smul_differenceTensor_eq_sub_conjugate (covLC.addOneForm K) Z x v
  rw [differenceTensor_addOneForm hmc hK x] at hsub
  simp only [CovariantDerivative.addOneForm_apply, add_apply, Pi.neg_apply, neg_apply] at hsub ⊢
  calc g.conjugateConnection (covLC.addOneForm K) Z x v
    _ = (covLC Z x v + K x (Z x) v) -
          ((covLC Z x v + K x (Z x) v) - g.conjugateConnection (covLC.addOneForm K) Z x v) := by
        abel
    _ = (covLC Z x v + K x (Z x) v) - (2 : ℝ) • K x (Z x) v := by rw [← hsub]
    _ = covLC Z x v + -K x (Z x) v := by module

/-- **Kurose–Lauritzen characterization**: for any Levi-Civita connection `covLC` of `g`, a
perturbed connection `covLC.addOneForm K` is statistical for `g` if and only if `K` is a symmetric
difference field with respect to `g`. -/
theorem isStatisticalConnection_addOneForm_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hlc : g.IsLeviCivitaConnection covLC)
    (K : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    g.IsStatisticalConnection (covLC.addOneForm K) ↔ IsSymmetricDifferenceField g K := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have htLC : covLC.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero covLC).mpr hlc.torsion
  rw [g.isStatisticalConnection_iff, PaperLib.Manifold.isTorsionFree_addOneForm_iff htLC K,
    g.isCodazziPair_def]
  refine ⟨fun ⟨hsym, hcod⟩ ↦ (isSymmetricDifferenceField_iff g K).mpr ⟨hsym, fun x u v w ↦ ?_⟩,
    fun hK ↦ ⟨hK.swap, fun x u v w ↦ ?_⟩⟩
  · have hc := hcod x u v w
    rw [cubicForm_addOneForm_of_isMetricCompatible hlc.isMetricCompatible K x u v w,
      cubicForm_addOneForm_of_isMetricCompatible hlc.isMetricCompatible K x v u w,
      hsym x v u, hsym x w u, hsym x w v] at hc
    linarith
  · rw [cubicForm_addOneForm_apply hlc.isMetricCompatible hK x u v w,
      cubicForm_addOneForm_apply hlc.isMetricCompatible hK x v u w]
    have h1 : g x (K x v w) u = g x (K x u w) v := by
      rw [g.apply_comm x _ u, hK.apply_symm x u v w, g.apply_comm x v]
    linarith

/-- On a Hausdorff smooth manifold, the difference tensor of any `C^∞` connection sends pairs of
smooth vector fields to smooth vector fields. -/
theorem contMDiff_differenceTensor_apply [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun x ↦ g.differenceTensor cov x (X x) (Y x))) := by
  have h1 : CMDiff ∞ (T% (fun x ↦ cov X x (Y x))) :=
    cov.contMDiff_apply hY (by simpa using hX)
  have h2 : CMDiff ∞ (T% (fun x ↦ g.conjugateConnection cov X x (Y x))) :=
    (g.conjugateConnection cov).contMDiff_apply hY (by simpa using hX)
  have hsub : CMDiff ∞ (T% ((1 / 2 : ℝ) •
      ((fun x ↦ cov X x (Y x)) - fun x ↦ g.conjugateConnection cov X x (Y x)))) :=
    contMDiff_const.smul_section (h1.sub_section h2)
  refine ContMDiff.congr hsub fun x ↦ congrArg (TotalSpace.mk' E x) ?_
  change g.differenceTensor cov x (X x) (Y x) =
    (1 / 2 : ℝ) • (cov X x (Y x) - g.conjugateConnection cov X x (Y x))
  have htwo := g.two_smul_differenceTensor_eq_sub_conjugate cov X x (Y x)
  rw [← htwo]; module

/-! ### Opozda's difference-bracket tensor -/

/-- Opozda's algebraic difference-bracket tensor
`[K, K]_x : T_x M →ₗ[ℝ] T_x M →ₗ[ℝ] T_x M →ₗ[ℝ] T_x M`, defined by
`[K, K]_x(u, v)z = K_x(u, K_x(v, z)) - K_x(v, K_x(u, z))` where `K = g.differenceTensor cov`. -/
def differenceBracket (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.mk₂ ℝ
    (fun u v ↦
      ((g.differenceTensor cov x u).comp (g.differenceTensor cov x v) -
        (g.differenceTensor cov x v).comp (g.differenceTensor cov x u)).toLinearMap)
    (fun u u' v ↦ by ext z; simp [sub_add_sub_comm])
    (fun c u v ↦ by ext z; simp [smul_sub])
    (fun u v v' ↦ by ext z; simp [sub_add_sub_comm])
    (fun c u v ↦ by ext z; simp [smul_sub])

/-- Pointwise evaluation of `differenceBracket` on tangent vectors `(u, v, z)`. -/
@[simp, grind =]
theorem differenceBracket_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v z : TangentSpace I x) :
    differenceBracket g cov x u v z =
      g.differenceTensor cov x u (g.differenceTensor cov x v z) -
        g.differenceTensor cov x v (g.differenceTensor cov x u z) := by
  rw [differenceBracket]; rfl

/-- Conjugating `cov` preserves Opozda's difference-bracket tensor identically. -/
theorem differenceBracket_conjugateConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M) :
    differenceBracket g (g.conjugateConnection cov) x = differenceBracket g cov x := by
  ext u v z; simp

/-- Along Amari's `α`-connection family, `differenceBracket` scales by `α ^ 2`. -/
theorem differenceBracket_alphaConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (α : ℝ) (x : M) :
    differenceBracket g (g.alphaConnection cov α) x = (α ^ 2) • differenceBracket g cov x := by
  ext u v z
  simp only [differenceBracket_apply, ContMDiffNondegenerateMetric.differenceTensor_alphaConnection,
    smul_apply, map_smul, LinearMap.smul_apply]
  module

/-- `differenceBracket` vanishes whenever its first two tangent-vector arguments coincide. -/
theorem differenceBracket_self (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u z : TangentSpace I x) :
    differenceBracket g cov x u u z = 0 := by
  simp

/-- Swapping the first two tangent-vector arguments negates `differenceBracket`. -/
theorem differenceBracket_swap (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v z : TangentSpace I x) :
    differenceBracket g cov x u v z = -differenceBracket g cov x v u z := by
  simp only [differenceBracket_apply, neg_sub]

/-- Metric-lowered skew-symmetry of `differenceBracket` in its first pair of arguments. -/
theorem apply_differenceBracket_swap_first (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v z w : TangentSpace I x) :
    g x (differenceBracket g cov x u v z) w = -g x (differenceBracket g cov x v u z) w := by
  rw [differenceBracket_swap g cov x u v z, map_neg, neg_apply]

/-- **First Bianchi identity for `differenceBracket`**: for a Codazzi pair `(g, cov)`, the cyclic
sum of `differenceBracket` in `(u, v, z)` vanishes. -/
theorem IsCodazziPair.differenceBracket_bianchi
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcod : g.IsCodazziPair cov) (x : M) (u v z : TangentSpace I x) :
    differenceBracket g cov x u v z + differenceBracket g cov x v z u +
      differenceBracket g cov x z u v = 0 := by
  simp only [differenceBracket_apply]
  rw [hcod.differenceTensor_swap x z v, hcod.differenceTensor_swap x z u,
    hcod.differenceTensor_swap x v u]
  abel

/-- **Last-pair skew-symmetry of `differenceBracket`**: for a Codazzi pair `(g, cov)`,
`g_x([K, K]_x(u, v)z, w) = -g_x([K, K]_x(u, v)w, z)`. -/
theorem IsCodazziPair.apply_differenceBracket_swap_last
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcod : g.IsCodazziPair cov) (x : M) (u v z w : TangentSpace I x) :
    g x (differenceBracket g cov x u v z) w = -g x (differenceBracket g cov x u v w) z := by
  simp only [differenceBracket_apply, map_sub, sub_apply]
  have hself (a p q : TangentSpace I x) :
      g x (g.differenceTensor cov x a p) q = g x p (g.differenceTensor cov x a q) := by
    rw [g.apply_comm, IsCodazziPair.apply_differenceTensor_symm hcod x a q p]
  have h1 : g x (g.differenceTensor cov x u (g.differenceTensor cov x v z)) w =
      g x (g.differenceTensor cov x v (g.differenceTensor cov x u w)) z := by
    rw [hself u, hself v, g.apply_comm]
  have h2 : g x (g.differenceTensor cov x v (g.differenceTensor cov x u z)) w =
      g x (g.differenceTensor cov x u (g.differenceTensor cov x v w)) z := by
    rw [hself v, hself u, g.apply_comm]
  linarith

/-- **Pair-interchange symmetry of `differenceBracket`**: for a Codazzi pair `(g, cov)`,
`g_x([K, K]_x(u, v)z, w) = g_x([K, K]_x(z, w)u, v)`. -/
theorem IsCodazziPair.apply_differenceBracket_pair_symm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcod : g.IsCodazziPair cov) (x : M) (u v z w : TangentSpace I x) :
    g x (differenceBracket g cov x u v z) w = g x (differenceBracket g cov x z w u) v := by
  let Q : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ :=
    fun a b c d ↦ g x (differenceBracket g cov x a b c) d
  have hfirst (a b c d : TangentSpace I x) : Q a b c d = -Q b a c d :=
    apply_differenceBracket_swap_first g cov x a b c d
  have hlast (a b c d : TangentSpace I x) : Q a b c d = -Q a b d c :=
    IsCodazziPair.apply_differenceBracket_swap_last hcod x a b c d
  have hbianchi (a b c d : TangentSpace I x) : Q a b c d + Q b c a d + Q c a b d = 0 := by
    simpa only [Q, map_add, add_apply, map_zero, zero_apply] using
      congrArg (fun q ↦ g x q d) (IsCodazziPair.differenceBracket_bianchi hcod x a b c)
  have h₁ := hbianchi u v z w
  have h₂ := hbianchi v u w z
  have h₃ := hbianchi z w u v
  have h₄ := hbianchi v z w u
  rw [hfirst v u w z, hlast u v w z] at h₂
  rw [hlast w u z v, hfirst w u v z, hlast u z w v, hfirst u z v w] at h₃
  rw [hlast v z w u, hlast z w v u, hlast w v z u] at h₄
  dsimp only [Q] at h₁ h₂ h₃ h₄ ⊢
  linarith

end DifferenceTensor

end PaperLib.StatisticalManifold
