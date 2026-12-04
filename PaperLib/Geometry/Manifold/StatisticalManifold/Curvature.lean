module

public import PaperLib.Geometry.Manifold.StatisticalManifold.DifferenceTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Statistical Curvature Tensor and Opozda Sectional Curvatures

This module develops the Furuhata–Hasegawa statistical curvature operator and pointwise `(1, 3)`
statistical curvature tensor $S^{g,\nabla} = \frac{1}{2}(R^\nabla + R^{\nabla^{*,g}})$ on smooth
manifolds equipped with a smooth symmetric nondegenerate metric $g$, proves the Furuhata–Hasegawa
decomposition $S^{g,\nabla} = R^{\nabla^{\mathrm{LC}}} + [K, K]$ and all four Riemann-type
algebraic curvature symmetries of $S^{g,\nabla}$, and defines Opozda's sectional $K$-curvature and
statistical sectional curvature on smooth Riemannian manifolds together with their additive
decomposition and full $\mathrm{GL}_2(\mathbb{R})$ two-plane basis invariance.

## Main definitions

- `PaperLib.StatisticalManifold.statisticalCurvatureOperator`,
  `PaperLib.StatisticalManifold.statisticalCurvatureTensor`: Furuhata–Hasegawa statistical
  curvature operator and pointwise `(1, 3)` statistical curvature tensor.
- `PaperLib.StatisticalManifold.differenceSectionalCurvature`,
  `PaperLib.StatisticalManifold.statisticalSectionalCurvature`: Opozda's sectional $K$-curvature
  and statistical sectional curvature on smooth Riemannian manifolds.

## Main results

Inside `PaperLib.StatisticalManifold`:

- `IsStatisticalConnection.statisticalCurvatureOperator_eq_add`,
  `IsStatisticalConnection.statisticalCurvatureTensor_apply_eq_add`,
  `IsStatisticalConnection.statisticalCurvatureTensor_eq_add`,
  `IsStatisticalConnection.statisticalCurvatureTensor_ofRiemannianBundle_apply`,
  `IsStatisticalConnection.forall_statisticalCurvatureTensor_eq_iff`:
  the Furuhata–Hasegawa decomposition and flatness-difference equivalence.
- `PaperLib.StatisticalManifold.statisticalCurvatureTensor_self`,
  `PaperLib.StatisticalManifold.statisticalCurvatureTensor_swap`,
  `PaperLib.StatisticalManifold.apply_statisticalCurvatureTensor_swap_first`,
  `PaperLib.StatisticalManifold.IsStatisticalConnection.statisticalCurvatureTensor_bianchi`,
  `PaperLib.StatisticalManifold.apply_statisticalCurvatureTensor_swap_last`,
  `PaperLib.StatisticalManifold.IsStatisticalConnection.apply_statisticalCurvatureTensor_pair_symm`:
  all four algebraic Riemann curvature symmetries of $S^{g,\nabla}$.
- `PaperLib.StatisticalManifold.statisticalSectionalCurvature_eq_add`,
  `PaperLib.StatisticalManifold.differenceSectionalCurvature_eq_of_span_eq`,
  `PaperLib.StatisticalManifold.statisticalSectionalCurvature_eq_of_span_eq`: additive
  decomposition and full $\mathrm{GL}_2(\mathbb{R})$ two-plane basis invariance of Opozda's
  sectional curvatures.

## References

- S.-i. Amari and H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs 191, AMS, 2007, DOI `10.1090/mmono/191`.
- H. Furuhata, *Hypersurfaces in statistical manifolds*, Differential Geom. Appl. 27 (2009),
  420–429, DOI `10.1016/j.difgeo.2008.10.019`.
- H. Furuhata and I. Hasegawa, *Submanifold Theory in Holomorphic Statistical Manifolds*,
  Geometry of Cauchy–Riemann Submanifolds, Springer, 2016,
  DOI `10.1007/978-981-10-0916-7_7`.
- B. Opozda, *Bochner's technique for statistical structures*, Ann. Global Anal. Geom. 48 (2015),
  357–395, DOI `10.1007/s10455-015-9475-z`.
- B. Opozda, *A sectional curvature for statistical structures*, Linear Algebra Appl. 497 (2016),
  134–161, DOI `10.1016/j.laa.2016.02.021`.
-/

public section

noncomputable section

open Bundle FiberBundle Set TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace PaperLib.StatisticalManifold

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Furuhata–Hasegawa statistical curvature operator
`S^{g,∇}(X, Y)Z(x) = (1 / 2) • (R^∇(X, Y)Z(x) + R^{∇^{*,g}}(X, Y)Z(x))`. -/
def statisticalCurvatureOperator (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  (1 / 2 : ℝ) • (cov.curvatureOperator X Y Z x +
    (g.conjugateConnection cov).curvatureOperator X Y Z x)

/-- Definitional equality for `statisticalCurvatureOperator`. -/
theorem statisticalCurvatureOperator_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (X Y Z : Π x : M, TangentSpace I x) :
    statisticalCurvatureOperator g cov X Y Z =
      fun x ↦ (1 / 2 : ℝ) • (cov.curvatureOperator X Y Z x +
        (g.conjugateConnection cov).curvatureOperator X Y Z x) := by
  ext x; rw [statisticalCurvatureOperator]

/-- Pointwise evaluation of `statisticalCurvatureOperator`. -/
@[simp, grind =]
theorem statisticalCurvatureOperator_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    statisticalCurvatureOperator g cov X Y Z x =
      (1 / 2 : ℝ) • (cov.curvatureOperator X Y Z x +
        (g.conjugateConnection cov).curvatureOperator X Y Z x) := by
  rw [statisticalCurvatureOperator]

/-- Conjugating `cov` preserves `statisticalCurvatureOperator` identically. -/
theorem statisticalCurvatureOperator_conjugateConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    statisticalCurvatureOperator g (g.conjugateConnection cov) X Y Z x =
      statisticalCurvatureOperator g cov X Y Z x := by
  simp [add_comm]

/-- Swapping the first two vector fields negates `statisticalCurvatureOperator`. -/
theorem statisticalCurvatureOperator_antisymm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    statisticalCurvatureOperator g cov X Y Z x =
      -statisticalCurvatureOperator g cov Y X Z x := by
  simp only [statisticalCurvatureOperator_apply]
  rw [congrFun (cov.curvatureOperator_antisymm X Y Z) x,
    congrFun ((g.conjugateConnection cov).curvatureOperator_antisymm X Y Z) x]
  simp only [Pi.neg_apply]; module

end Operator

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The pointwise `(1, 3)` statistical curvature tensor
`S^{g,∇}_x = (1 / 2) • (R^∇_x + R^{∇^{*,g}}_x)` of a smooth connection `cov` on a Hausdorff smooth
manifold. -/
def statisticalCurvatureTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (1 / 2 : ℝ) • (cov.curvatureTensor x + (g.conjugateConnection cov).curvatureTensor x)

/-- Definitional equality for `statisticalCurvatureTensor`. -/
theorem statisticalCurvatureTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M) :
    statisticalCurvatureTensor g cov x =
      (1 / 2 : ℝ) • (cov.curvatureTensor x + (g.conjugateConnection cov).curvatureTensor x) := by
  rw [statisticalCurvatureTensor]

/-- Pointwise evaluation of `statisticalCurvatureTensor` on tangent vectors `(u, v, z)`. -/
@[simp, grind =]
theorem statisticalCurvatureTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M)
    (u v z : TangentSpace I x) :
    statisticalCurvatureTensor g cov x u v z =
      (1 / 2 : ℝ) • (cov.curvatureTensor x u v z +
        (g.conjugateConnection cov).curvatureTensor x u v z) := by
  rw [statisticalCurvatureTensor]; rfl

/-- On globally smooth vector fields `X, Y, Z`, `statisticalCurvatureTensor` agrees with
`statisticalCurvatureOperator`. -/
theorem statisticalCurvatureTensor_apply_vectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    statisticalCurvatureTensor g cov x (X x) (Y x) (Z x) =
      statisticalCurvatureOperator g cov X Y Z x := by
  rw [statisticalCurvatureTensor_apply, statisticalCurvatureOperator_apply,
    cov.curvatureTensor_apply x hX hY hZ,
    (g.conjugateConnection cov).curvatureTensor_apply x hX hY hZ]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem curvatureOperator_eq_of_forall_contMDiff
    {c₁ c₂ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative c₁ ∞]
    (h : ∀ ⦃σ : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% σ) → ∀ y v, c₁ σ y v = c₂ σ y v)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    c₁.curvatureOperator X Y Z x = c₂.curvatureOperator X Y Z x := by
  have hinner (W : Π y : M, TangentSpace I y) :
      (fun y ↦ c₁ Z y (W y)) = fun y ↦ c₂ Z y (W y) :=
    funext fun y ↦ h hZ y (W y)
  have hYZ : CMDiff ∞ (T% (fun y ↦ c₁ Z y (Y y))) := c₁.contMDiff_apply hY (by simpa using hZ)
  have hXZ : CMDiff ∞ (T% (fun y ↦ c₁ Z y (X y))) := c₁.contMDiff_apply hX (by simpa using hZ)
  rw [CovariantDerivative.curvatureOperator_apply, CovariantDerivative.curvatureOperator_apply,
    ← hinner Y, ← hinner X, h hYZ x (X x), h hXZ x (Y x), h hZ x (mlieBracket I X Y x)]

/-- **Furuhata–Hasegawa decomposition (operator form)**: for a smooth statistical connection `cov`
and a smooth Levi-Civita connection `covLC` of `g` on a Hausdorff smooth manifold,
`S^{g,∇}(X, Y)Z(x) = R^{∇^{LC}}(X, Y)Z(x) + [K, K]_x(X(x), Y(x))Z(x)` on all smooth vector fields
`X, Y, Z`. -/
theorem IsStatisticalConnection.statisticalCurvatureOperator_eq_add
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative covLC ∞]
    (hstat : g.IsStatisticalConnection cov) (hlc : g.IsLeviCivitaConnection covLC)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    statisticalCurvatureOperator g cov X Y Z x =
      covLC.curvatureOperator X Y Z x + differenceBracket g cov x (X x) (Y x) (Z x) := by
  let K := g.differenceTensor cov
  have hcov_eq : ∀ ⦃σ : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% σ) →
      ∀ y v, cov σ y v = (covLC.addOneForm K) σ y v := by
    intro σ hσ y v
    have hsub := hstat.sub_leviCivita_eq_differenceTensor hlc (hσ.mdifferentiable (by simp) y) v
    simp only [CovariantDerivative.addOneForm_apply, add_apply]
    rw [← hsub]; abel
  have hconj_eq : ∀ ⦃σ : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% σ) →
      ∀ y v, g.conjugateConnection cov σ y v = (covLC.addOneForm (-K)) σ y v := by
    intro σ hσ y v
    have hsum := hstat.two_smul_leviCivita_eq_add_conjugate hlc (hσ.mdifferentiable (by simp) y) v
    have hdiff := g.two_smul_differenceTensor_eq_sub_conjugate cov σ y v
    simp only [CovariantDerivative.addOneForm_apply, add_apply, Pi.neg_apply, neg_apply]
    calc g.conjugateConnection cov σ y v
      _ = (1 / 2 : ℝ) • ((cov σ y v + g.conjugateConnection cov σ y v) -
            (cov σ y v - g.conjugateConnection cov σ y v)) := by module
      _ = (1 / 2 : ℝ) • ((2 : ℝ) • covLC σ y v - (2 : ℝ) • K y (σ y) v) := by
          rw [← hsum, ← hdiff]
      _ = covLC σ y v + -K y (σ y) v := by module
  have hR₁ := curvatureOperator_eq_of_forall_contMDiff hcov_eq hX hY hZ x
  have hR₂ := curvatureOperator_eq_of_forall_contMDiff hconj_eq hX hY hZ x
  have hXZ : MDiffAt (T% (fun y ↦ covLC Z y (X y))) x :=
    (covLC.contMDiff_apply hX (by simpa using hZ)).mdifferentiable (by simp) x
  have hYZ : MDiffAt (T% (fun y ↦ covLC Z y (Y y))) x :=
    (covLC.contMDiff_apply hY (by simpa using hZ)).mdifferentiable (by simp) x
  have hKX_smooth : CMDiff ∞ (T% (fun y ↦ K y (Z y) (X y))) :=
    contMDiff_differenceTensor_apply g cov hZ hX
  have hKY_smooth : CMDiff ∞ (T% (fun y ↦ K y (Z y) (Y y))) :=
    contMDiff_differenceTensor_apply g cov hZ hY
  have hKX : MDiffAt (T% (fun y ↦ K y (Z y) (X y))) x := hKX_smooth.mdifferentiable (by simp) x
  have hKY : MDiffAt (T% (fun y ↦ K y (Z y) (Y y))) x := hKY_smooth.mdifferentiable (by simp) x
  have hnKX : MDiffAt (T% (fun y ↦ (-K) y (Z y) (X y))) x :=
    (hKX_smooth.neg_section).mdifferentiable (by simp) x
  have hnKY : MDiffAt (T% (fun y ↦ (-K) y (Z y) (Y y))) x :=
    (hKY_smooth.neg_section).mdifferentiable (by simp) x
  have h0 : covLC (0 : Π y : M, TangentSpace I y) x = 0 := by
    have hsub := covLC.isCovariantDerivativeOnUniv.sub (x := x) hKX hKX
    simpa only [sub_self] using hsub
  have hcancelY : covLC (fun y ↦ K y (Z y) (Y y)) x (X x) +
      covLC (fun y ↦ (-K) y (Z y) (Y y)) x (X x) = 0 := by
    have hadd := congrArg (fun L ↦ L (X x))
      (covLC.isCovariantDerivativeOnUniv.add (x := x) hKY hnKY)
    have hzero : ((fun y ↦ K y (Z y) (Y y)) + fun y ↦ (-K) y (Z y) (Y y)) = 0 := by
      ext y; simp
    rw [hzero, h0, zero_apply, add_apply] at hadd
    exact hadd.symm
  have hcancelX : covLC (fun y ↦ K y (Z y) (X y)) x (Y x) +
      covLC (fun y ↦ (-K) y (Z y) (X y)) x (Y x) = 0 := by
    have hadd := congrArg (fun L ↦ L (Y x))
      (covLC.isCovariantDerivativeOnUniv.add (x := x) hKX hnKX)
    have hzero : ((fun y ↦ K y (Z y) (X y)) + fun y ↦ (-K) y (Z y) (X y)) = 0 := by
      ext y; simp
    rw [hzero, h0, zero_apply, add_apply] at hadd
    exact hadd.symm
  rw [statisticalCurvatureOperator_apply, hR₁, hR₂,
    covLC.curvatureOperator_addOneForm K hXZ hYZ hKX hKY,
    covLC.curvatureOperator_addOneForm (-K) hXZ hYZ hnKX hnKY]
  simp only [Pi.neg_apply, neg_apply, map_neg]
  have hquad : K x (K x (Z x) (Y x)) (X x) - K x (K x (Z x) (X x)) (Y x) =
      differenceBracket g cov x (X x) (Y x) (Z x) := by
    simp only [K, differenceBracket_apply]
    rw [hstat.isCodazziPair.differenceTensor_swap x (Z x) (Y x),
      hstat.isCodazziPair.differenceTensor_swap x (K x (Y x) (Z x)) (X x),
      hstat.isCodazziPair.differenceTensor_swap x (Z x) (X x),
      hstat.isCodazziPair.differenceTensor_swap x (K x (X x) (Z x)) (Y x)]
  have hsum : (covLC.curvatureOperator X Y Z x +
        (covLC (fun y ↦ K y (Z y) (Y y)) x (X x) - covLC (fun y ↦ K y (Z y) (X y)) x (Y x) -
          K x (Z x) (mlieBracket I X Y x)) +
        (K x (covLC Z x (Y x)) (X x) - K x (covLC Z x (X x)) (Y x)) +
        (K x (K x (Z x) (Y x)) (X x) - K x (K x (Z x) (X x)) (Y x))) +
      (covLC.curvatureOperator X Y Z x +
        (covLC (fun y ↦ (-K) y (Z y) (Y y)) x (X x) -
          covLC (fun y ↦ (-K) y (Z y) (X y)) x (Y x) - -K x (Z x) (mlieBracket I X Y x)) +
        (-K x (covLC Z x (Y x)) (X x) - -K x (covLC Z x (X x)) (Y x)) +
        (-(-K x (K x (Z x) (Y x)) (X x)) - -(-K x (K x (Z x) (X x)) (Y x)))) =
      (2 : ℝ) • (covLC.curvatureOperator X Y Z x +
        differenceBracket g cov x (X x) (Y x) (Z x)) := by
    rw [eq_neg_iff_add_eq_zero.mpr hcancelY, eq_neg_iff_add_eq_zero.mpr hcancelX]
    simp only [neg_neg, hquad]; module
  simp only [Pi.neg_apply, neg_apply] at hsum
  rw [hsum]; module

/-- **Furuhata–Hasegawa decomposition (pointwise evaluated tensor form)**: for a smooth statistical
connection `cov` and a smooth Levi-Civita connection `covLC` of `g` on a Hausdorff smooth manifold,
`S^{g,∇}_x(u, v)z = R^{∇^{LC}}_x(u, v)z + [K, K]_x(u, v)z`. -/
theorem IsStatisticalConnection.statisticalCurvatureTensor_apply_eq_add
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative covLC ∞]
    (hstat : g.IsStatisticalConnection cov) (hlc : g.IsLeviCivitaConnection covLC)
    (x : M) (u v z : TangentSpace I x) :
    statisticalCurvatureTensor g cov x u v z =
      covLC.curvatureTensor x u v z + differenceBracket g cov x u v z := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  rw [statisticalCurvatureTensor_apply_vectorField g cov hX hY hZ x,
    covLC.curvatureTensor_apply x hX hY hZ,
    IsStatisticalConnection.statisticalCurvatureOperator_eq_add hstat hlc hX hY hZ x]

/-- **Furuhata–Hasegawa decomposition (bundled pointwise tensor form)**:
`S^{g,∇}_x = R^{∇^{LC}}_x + [K, K]_x`. -/
theorem IsStatisticalConnection.statisticalCurvatureTensor_eq_add
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative covLC ∞]
    (hstat : g.IsStatisticalConnection cov) (hlc : g.IsLeviCivitaConnection covLC) (x : M) :
    statisticalCurvatureTensor g cov x =
      covLC.curvatureTensor x + differenceBracket g cov x := by
  ext u v z
  exact IsStatisticalConnection.statisticalCurvatureTensor_apply_eq_add hstat hlc x u v z

/-- Pointwise equivalence between `S^{g,∇}_x = R^{∇^{LC}}_x` and `[K, K]_x = 0`. -/
theorem IsStatisticalConnection.statisticalCurvatureTensor_eq_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative covLC ∞]
    (hstat : g.IsStatisticalConnection cov) (hlc : g.IsLeviCivitaConnection covLC) (x : M) :
    statisticalCurvatureTensor g cov x = covLC.curvatureTensor x ↔
      differenceBracket g cov x = 0 := by
  rw [IsStatisticalConnection.statisticalCurvatureTensor_eq_add hstat hlc x, add_eq_left]

/-- Global equivalence between `∀ x, S^{g,∇}_x = R^{∇^{LC}}_x` and `∀ x, [K, K]_x = 0`. -/
theorem IsStatisticalConnection.forall_statisticalCurvatureTensor_eq_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covLC : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    [CovariantDerivative.ContMDiffCovariantDerivative covLC ∞]
    (hstat : g.IsStatisticalConnection cov) (hlc : g.IsLeviCivitaConnection covLC) :
    (∀ x : M, statisticalCurvatureTensor g cov x = covLC.curvatureTensor x) ↔
      ∀ x : M, differenceBracket g cov x = 0 :=
  forall_congr' (IsStatisticalConnection.statisticalCurvatureTensor_eq_iff hstat hlc)

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Riemannian Furuhata–Hasegawa decomposition**: on a Hausdorff smooth Riemannian manifold, for
any smooth statistical connection `cov`, the statistical curvature tensor decomposes into the
Riemannian Levi-Civita curvature tensor plus `differenceBracket`. -/
theorem IsStatisticalConnection.statisticalCurvatureTensor_ofRiemannianBundle_apply
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hstat : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsStatisticalConnection cov)
    (x : M) (u v z : TangentSpace I x) :
    statisticalCurvatureTensor (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x u v z =
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v z +
        differenceBracket (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x u v z :=
  IsStatisticalConnection.statisticalCurvatureTensor_apply_eq_add hstat
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I M) x u v z

/-- Bundled tensor form of the Riemannian Furuhata–Hasegawa decomposition. -/
theorem IsStatisticalConnection.statisticalCurvatureTensor_ofRiemannianBundle_eq
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hstat : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsStatisticalConnection cov)
    (x : M) :
    statisticalCurvatureTensor (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x =
      (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x +
        differenceBracket (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x :=
  IsStatisticalConnection.statisticalCurvatureTensor_eq_add hstat
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      I M) x

end Riemannian

/-! ### Four algebraic curvature symmetries of `statisticalCurvatureTensor` -/

/-- `statisticalCurvatureTensor` vanishes whenever its first two tangent-vector arguments
coincide. -/
theorem statisticalCurvatureTensor_self (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M)
    (u z : TangentSpace I x) :
    statisticalCurvatureTensor g cov x u u z = 0 := by
  simp

/-- Swapping the first two tangent-vector arguments negates `statisticalCurvatureTensor`. -/
theorem statisticalCurvatureTensor_swap (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M)
    (u v z : TangentSpace I x) :
    statisticalCurvatureTensor g cov x u v z = -statisticalCurvatureTensor g cov x v u z := by
  rw [statisticalCurvatureTensor_apply, statisticalCurvatureTensor_apply,
    cov.curvatureTensor_antisymm x u v,
    (g.conjugateConnection cov).curvatureTensor_antisymm x u v]
  simp only [LinearMap.neg_apply]; module

/-- Metric-lowered skew-symmetry of `statisticalCurvatureTensor` in its first pair of arguments. -/
theorem apply_statisticalCurvatureTensor_swap_first
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M)
    (u v z w : TangentSpace I x) :
    g x (statisticalCurvatureTensor g cov x u v z) w =
      -g x (statisticalCurvatureTensor g cov x v u z) w := by
  rw [statisticalCurvatureTensor_swap g cov x u v z, map_neg, neg_apply]

/-- **First Bianchi identity for `statisticalCurvatureTensor`**: for a smooth statistical
connection `cov` on a Hausdorff smooth manifold, the cyclic sum of `statisticalCurvatureTensor` in
`(u, v, z)` vanishes. -/
theorem IsStatisticalConnection.statisticalCurvatureTensor_bianchi
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hstat : g.IsStatisticalConnection cov) (x : M) (u v z : TangentSpace I x) :
    statisticalCurvatureTensor g cov x u v z + statisticalCurvatureTensor g cov x v z u +
      statisticalCurvatureTensor g cov x z u v = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have ht₁ : cov.torsion = 0 :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mp hstat.isTorsionFree
  have ht₂ : (g.conjugateConnection cov).torsion = 0 :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mp
      ((g.isStatisticalConnection_conjugateConnection_iff cov).mpr hstat).isTorsionFree
  have hb₁ := cov.curvatureTensor_cyclic_eq_zero ht₁ x u v z
  have hb₂ := (g.conjugateConnection cov).curvatureTensor_cyclic_eq_zero ht₂ x u v z
  simp only [statisticalCurvatureTensor_apply]
  calc (1 / 2 : ℝ) • (cov.curvatureTensor x u v z +
          (g.conjugateConnection cov).curvatureTensor x u v z) +
        (1 / 2 : ℝ) • (cov.curvatureTensor x v z u +
          (g.conjugateConnection cov).curvatureTensor x v z u) +
        (1 / 2 : ℝ) • (cov.curvatureTensor x z u v +
          (g.conjugateConnection cov).curvatureTensor x z u v)
    _ = (1 / 2 : ℝ) • (cov.curvatureTensor x u v z + cov.curvatureTensor x v z u +
          cov.curvatureTensor x z u v) +
        (1 / 2 : ℝ) • ((g.conjugateConnection cov).curvatureTensor x u v z +
          (g.conjugateConnection cov).curvatureTensor x v z u +
          (g.conjugateConnection cov).curvatureTensor x z u v) := by module
    _ = 0 := by rw [hb₁, hb₂]; simp

/-- **Last-pair skew-symmetry of `statisticalCurvatureTensor`**: for every smooth connection `cov`
on a Hausdorff smooth manifold, `g_x(S^{g,∇}_x(u, v)z, w) = -g_x(S^{g,∇}_x(u, v)w, z)`. -/
theorem apply_statisticalCurvatureTensor_swap_last
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M)
    (u v z w : TangentSpace I x) :
    g x (statisticalCurvatureTensor g cov x u v z) w =
      -g x (statisticalCurvatureTensor g cov x u v w) z := by
  have hconj := g.areConjugateConnections_conjugateConnection cov
  have hconj' := (g.areConjugateConnections_comm cov (g.conjugateConnection cov)).mp hconj
  have h₁ := hconj.apply_curvatureTensor_add_eq_zero x u v z w
  have h₂ := hconj'.apply_curvatureTensor_add_eq_zero x u v z w
  simp only [statisticalCurvatureTensor_apply, map_smul, map_add, smul_apply, add_apply,
    smul_eq_mul]
  rw [g.apply_comm x z] at h₁ h₂
  linarith

/-- **Pair-interchange symmetry of `statisticalCurvatureTensor`**: for a smooth statistical
connection `cov` on a Hausdorff smooth manifold,
`g_x(S^{g,∇}_x(u, v)z, w) = g_x(S^{g,∇}_x(z, w)u, v)`. -/
theorem IsStatisticalConnection.apply_statisticalCurvatureTensor_pair_symm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hstat : g.IsStatisticalConnection cov) (x : M) (u v z w : TangentSpace I x) :
    g x (statisticalCurvatureTensor g cov x u v z) w =
      g x (statisticalCurvatureTensor g cov x z w u) v := by
  let Q : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ :=
    fun a b c d ↦ g x (statisticalCurvatureTensor g cov x a b c) d
  have hfirst (a b c d : TangentSpace I x) : Q a b c d = -Q b a c d :=
    apply_statisticalCurvatureTensor_swap_first g cov x a b c d
  have hlast (a b c d : TangentSpace I x) : Q a b c d = -Q a b d c :=
    apply_statisticalCurvatureTensor_swap_last g cov x a b c d
  have hbianchi (a b c d : TangentSpace I x) : Q a b c d + Q b c a d + Q c a b d = 0 := by
    simpa only [Q, map_add, add_apply, map_zero, zero_apply] using
      congrArg (fun q ↦ g x q d)
        (IsStatisticalConnection.statisticalCurvatureTensor_bianchi hstat x a b c)
  have h₁ := hbianchi u v z w
  have h₂ := hbianchi v u w z
  have h₃ := hbianchi z w u v
  have h₄ := hbianchi v z w u
  rw [hfirst v u w z, hlast u v w z] at h₂
  rw [hlast w u z v, hfirst w u v z, hlast u z w v, hfirst u z v w] at h₃
  rw [hlast v z w u, hlast z w v u, hlast w v z u] at h₄
  dsimp only [Q] at h₁ h₂ h₃ h₄ ⊢
  linarith

end Tensor

section Sectional

private theorem plane_quotient_eq_of_span_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (hfirst : ∀ a b c : V, R a b c = -R b a c)
    (hlast : ∀ a b c d : V, inner ℝ (R a b c) d = -inner ℝ (R a b d) c)
    {u v u' v' : V} (huv : LinearIndependent ℝ ![u, v]) (huv' : LinearIndependent ℝ ![u', v'])
    (hspan : Submodule.span ℝ {u, v} = Submodule.span ℝ {u', v'}) :
    inner ℝ (R u' v' v') u' / (Matrix.gram ℝ ![u', v']).det =
      inner ℝ (R u v v) u / (Matrix.gram ℝ ![u, v]).det := by
  have hu' : u' ∈ Submodule.span ℝ {u, v} := hspan ▸ Submodule.subset_span (by simp)
  have hv' : v' ∈ Submodule.span ℝ {u, v} := hspan ▸ Submodule.subset_span (by simp)
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu'
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hv'
  have hself₁ (p r : V) : R p p r = 0 := by
    have h2 : (2 : ℝ) • R p p r = 0 := by
      rw [two_smul]; nth_rw 2 [hfirst p p r]; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hself₂ (p q r : V) : inner ℝ (R p q r) r = 0 := CharZero.eq_neg_self_iff.mp (hlast p q r r)
  have hR₁ (z : V) : R (a • u + b • v) (c • u + d • v) z = (a * d - b * c) • R u v z := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hself₁, smul_zero,
      add_zero, zero_add]
    rw [hfirst v u z, smul_neg]; module
  have hnum : inner ℝ (R (a • u + b • v) (c • u + d • v) (c • u + d • v)) (a • u + b • v) =
      (a * d - b * c) ^ 2 * inner ℝ (R u v v) u := by
    rw [hR₁, real_inner_smul_left]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hself₂, mul_zero, add_zero, zero_add]
    rw [hlast u v u v]; ring
  have hgram : (Matrix.gram ℝ ![a • u + b • v, c • u + d • v]).det =
      (a * d - b * c) ^ 2 * (Matrix.gram ℝ ![u, v]).det := by
    simp only [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq]
    exact TauCeti.sq_sub_inner_sq_smul_add_smul a b c d u v
  have hdet : (Matrix.gram ℝ ![u, v]).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr huv
  have hdet' : (Matrix.gram ℝ ![a • u + b • v, c • u + d • v]).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr huv'
  rw [div_eq_div_iff hdet' hdet, hnum, hgram]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Opozda's sectional `K`-curvature on a smooth Riemannian manifold, evaluated on tangent vectors
`u, v` at `x : M`: `⟪[K, K]_x(u, v)v, u⟫ / det(Gram(u, v))`. -/
def differenceSectionalCurvature
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  inner ℝ
    (differenceBracket (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x u v v) u /
    (Matrix.gram ℝ ![u, v]).det

/-- Pointwise evaluation of `differenceSectionalCurvature`. -/
@[simp, grind =]
theorem differenceSectionalCurvature_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v : TangentSpace I x) :
    differenceSectionalCurvature cov x u v =
      inner ℝ
        (differenceBracket (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x u v v) u /
        (Matrix.gram ℝ ![u, v]).det := by
  rw [differenceSectionalCurvature]

/-- On an orthonormal pair `(u, v)`, `differenceSectionalCurvature` equals
`⟪[K, K]_x(u, v)v, u⟫`. -/
theorem differenceSectionalCurvature_eq_of_orthonormal
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v : TangentSpace I x) (h : Orthonormal ℝ ![u, v]) :
    differenceSectionalCurvature cov x u v =
      inner ℝ (differenceBracket (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
        cov x u v v) u := by
  rw [differenceSectionalCurvature_apply, Matrix.gram_eq_one_iff_orthonormal.mpr h, Matrix.det_one,
    div_one]

/-- **Full `GL₂(ℝ)` two-plane basis invariance of `differenceSectionalCurvature`**: for a Codazzi
pair `(ofRiemannianBundle I M, cov)`, any two linearly independent pairs `(u, v)` and `(u', v')`
spanning the same tangent two-plane at `x` have equal sectional `K`-curvature. -/
theorem differenceSectionalCurvature_eq_of_span_eq
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcod : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsCodazziPair cov)
    {x : M} {u v u' v' : TangentSpace I x}
    (huv : LinearIndependent ℝ ![u, v]) (huv' : LinearIndependent ℝ ![u', v'])
    (hspan : Submodule.span ℝ {u, v} = Submodule.span ℝ {u', v'}) :
    differenceSectionalCurvature cov x u' v' = differenceSectionalCurvature cov x u v := by
  rw [differenceSectionalCurvature_apply, differenceSectionalCurvature_apply]
  refine plane_quotient_eq_of_span_eq
    (differenceBracket (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x)
    (differenceBracket_swap (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x)
    (fun a b c d ↦ ?_) huv huv' hspan
  simpa only [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
    IsCodazziPair.apply_differenceBracket_swap_last hcod x a b c d

/-- Symmetry of `differenceSectionalCurvature` in `(u, v)` for a Codazzi pair. -/
theorem differenceSectionalCurvature_comm
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcod : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsCodazziPair cov)
    (x : M) (u v : TangentSpace I x) :
    differenceSectionalCurvature cov x u v = differenceSectionalCurvature cov x v u := by
  rw [differenceSectionalCurvature_apply, differenceSectionalCurvature_apply,
    Matrix.real_det_gram_fin_two, Matrix.real_det_gram_fin_two,
    differenceBracket_swap (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x v u u,
    inner_neg_left]
  have hlast : inner ℝ
      (differenceBracket (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x u v v) u =
      -inner ℝ
      (differenceBracket (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x u v u) v := by
    simpa only [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply] using
      IsCodazziPair.apply_differenceBracket_swap_last hcod x u v v u
  rw [hlast, real_inner_comm v u]; ring

section Hausdorff

variable [T2Space M]

/-- Opozda's statistical sectional curvature on a Hausdorff smooth Riemannian manifold, evaluated
on tangent vectors `u, v` at `x : M`: `⟪S^{g,∇}_x(u, v)v, u⟫ / det(Gram(u, v))`. -/
def statisticalSectionalCurvature
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M) (u v : TangentSpace I x) :
    ℝ :=
  inner ℝ
    (statisticalCurvatureTensor (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) cov x u v v)
    u / (Matrix.gram ℝ ![u, v]).det

/-- Pointwise evaluation of `statisticalSectionalCurvature`. -/
@[simp, grind =]
theorem statisticalSectionalCurvature_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M) (u v : TangentSpace I x) :
    statisticalSectionalCurvature cov x u v =
      inner ℝ (statisticalCurvatureTensor (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
        cov x u v v) u / (Matrix.gram ℝ ![u, v]).det := by
  rw [statisticalSectionalCurvature]

/-- On an orthonormal pair `(u, v)`, `statisticalSectionalCurvature` equals
`⟪S^{g,∇}_x(u, v)v, u⟫`. -/
theorem statisticalSectionalCurvature_eq_of_orthonormal
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M)
    (u v : TangentSpace I x) (h : Orthonormal ℝ ![u, v]) :
    statisticalSectionalCurvature cov x u v =
      inner ℝ (statisticalCurvatureTensor (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
        cov x u v v) u := by
  rw [statisticalSectionalCurvature_apply, Matrix.gram_eq_one_iff_orthonormal.mpr h, Matrix.det_one,
    div_one]

/-- **Additive decomposition of statistical sectional curvature**: for a smooth statistical
connection `cov` on a Hausdorff smooth Riemannian manifold, `statisticalSectionalCurvature` equals
the Riemannian Levi-Civita sectional curvature plus `differenceSectionalCurvature`. -/
theorem statisticalSectionalCurvature_eq_add
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hstat : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsStatisticalConnection cov)
    (x : M) (u v : TangentSpace I x) :
    statisticalSectionalCurvature cov x u v =
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)) x u v +
        differenceSectionalCurvature cov x u v := by
  rw [statisticalSectionalCurvature_apply, CovariantDerivative.sectionalCurvature_apply,
    differenceSectionalCurvature_apply,
    IsStatisticalConnection.statisticalCurvatureTensor_ofRiemannianBundle_apply hstat x u v v,
    inner_add_left, add_div]

/-- **Full `GL₂(ℝ)` two-plane basis invariance of `statisticalSectionalCurvature`**: for a smooth
statistical connection `cov` on a Hausdorff smooth Riemannian manifold, any two linearly
independent pairs `(u, v)` and `(u', v')` spanning the same tangent two-plane at `x` have equal
statistical sectional curvature. -/
theorem statisticalSectionalCurvature_eq_of_span_eq
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hstat : (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).IsStatisticalConnection cov)
    {x : M} {u v u' v' : TangentSpace I x}
    (huv : LinearIndependent ℝ ![u, v]) (huv' : LinearIndependent ℝ ![u', v'])
    (hspan : Submodule.span ℝ {u, v} = Submodule.span ℝ {u', v'}) :
    statisticalSectionalCurvature cov x u' v' = statisticalSectionalCurvature cov x u v := by
  rw [statisticalSectionalCurvature_eq_add hstat x u' v',
    statisticalSectionalCurvature_eq_add hstat x u v,
    differenceSectionalCurvature_eq_of_span_eq hstat.isCodazziPair huv huv' hspan]
  congr 1
  rw [CovariantDerivative.sectionalCurvature_apply, CovariantDerivative.sectionalCurvature_apply]
  refine plane_quotient_eq_of_span_eq
    ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x)
    (fun a b c ↦ by
      rw [(CovariantDerivative.leviCivitaConnection I M).curvatureTensor_antisymm x a b]; rfl)
    (fun a b c d ↦ ?_) huv huv' hspan
  rw [(CovariantDerivative.isMetricCompatible_leviCivitaConnection I
      (M := M)).inner_curvatureTensor_eq_neg x a b c d,
    real_inner_comm]

end Hausdorff

end Sectional

end PaperLib.StatisticalManifold
