module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Irreducible Torsion Decomposition of Affine Connections

This module develops the classical Cartan–Schouten algebraic and differential decomposition of an
affine connection `cov : CovariantDerivative I E (TangentSpace I : M → Type _)` on the tangent
bundle of a smooth manifold `M` into its torsion-free symmetric part, its totally trace-free
skew-symmetric torsion component, and its vectorial torsion trace one-form, together with the
associated Christoffel symbol formulas and quadratic torsion bilinear forms.

Given an affine connection `∇̂` (`cov`) with torsion tensor
`T(X, Y) = ∇̂_X Y - ∇̂_Y X - [X, Y]`:
* Subtracting the flipped half-torsion one-form `A(y₀, x₀) = -2⁻¹ • T(x₀, y₀)` produces the
  torsion-free **symmetric part** `∇ = cov.symmetricPart`, acting on differentiable vector fields
  by `∇_X Y = 2⁻¹ • (∇̂_X Y + ∇̂_Y X + [X, Y])`. When `cov` is smooth (`C^∞`), `cov.symmetricPart`
  is again smooth.
* Contracting `v ↦ T(u, v)` defines the **torsion trace one-form**
  `cov.torsionTraceForm x : TangentSpace I x →ₗ[ℝ] ℝ` via
  `v ↦ (D - 1)⁻¹ * tr(u ↦ T(v, u))`, where `D = finrank ℝ E`.
* Removing the pure-trace part from `2⁻¹ • T` yields the skew-symmetric, left- and right-traceless
  tensor `cov.tracelessTorsion`, reconstructing the connection unconditionally as
  `cov Y x u = cov.symmetricPart Y x u + cov.tracelessTorsion x u (Y x) +
    2⁻¹ • (cov.torsionTraceForm x u • Y x - cov.torsionTraceForm x (Y x) • u)`.
* For `2 ≤ finrank ℝ E`, the triple
  `(cov.symmetricPart, cov.tracelessTorsion, cov.torsionTraceForm)` is uniquely determined by
  torsion-freeness, skew-symmetry, and trace-freeness; in dimension `1`, the pure-trace term
  vanishes identically for arbitrary linear forms, establishing sharpness of the dimension
  threshold.
* In any chart `(extChartAt I x₀).source`, the Christoffel symbols decompose into the symmetrized
  symbols of `cov.symmetricPart`, the frame components of `cov.tracelessTorsion`, and Kronecker
  delta multiples of `cov.torsionTraceForm`.
* Tracing the composition `w ↦ T(u, T(v, w))` defines the symmetric **Popławski quadratic torsion
  form** `cov.poplawskiTensor` and its traceless counterpart `cov.tracelessPoplawskiTensor`, which
  satisfy the cross-term-free orthogonal identity
  `P(u, v) = 4 * P_traceless(u, v) + (D - 1) * A(u) * A(v)`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `CovariantDerivative.torsion_addOneForm`,
  `CovariantDerivative.torsionCorrectionOneForm`,
  `CovariantDerivative.symmetricPart`,
  `CovariantDerivative.isTorsionFree_symmetricPart`,
  `CovariantDerivative.contMDiffCovariantDerivative_symmetricPart`,
  `CovariantDerivative.instContMDiffCovariantDerivativeSymmetricPart`.
* `CovariantDerivative.torsion_eq_zero_of_finrank_le_one`,
  `CovariantDerivative.isTorsionFree_of_finrank_le_one`.
* `CovariantDerivative.torsionTraceForm`,
  `CovariantDerivative.tracelessTorsion`,
  `CovariantDerivative.trace_tracelessTorsion_left`,
  `CovariantDerivative.trace_tracelessTorsion_right`.
* `CovariantDerivative.eq_symmetricPart_add_tracelessTorsion_add_trace`,
  `CovariantDerivative.irreducible_torsion_decomposition_unique`,
  `CovariantDerivative.exists_ne_zero_pureTrace_eq_zero_euclid1`.
* `CovariantDerivative.localFrameCoeff_torsion_trivializationAt`,
  `CovariantDerivative.christoffelSymbol_symmetricPart`,
  `CovariantDerivative.torsionTraceForm_localFrame_trivializationAt`,
  `CovariantDerivative.christoffelSymbol_eq_symmetricPart_add_torsion`,
  `CovariantDerivative.christoffelSymbol_trivializationAt_decomp`.
* `CovariantDerivative.poplawskiTensor`,
  `CovariantDerivative.poplawskiTensor_isSymm`,
  `CovariantDerivative.tracelessPoplawskiTensor`,
  `CovariantDerivative.tracelessPoplawskiTensor_isSymm`,
  `CovariantDerivative.poplawskiTensor_eq_four_mul_tracelessPoplawskiTensor_add`.
* `CovariantDerivative.mixedEuclid3OneForm`,
  `CovariantDerivative.mixedEuclid3Connection`,
  `CovariantDerivative.torsionTraceForm_mixedEuclid3Connection_ne_zero`,
  `CovariantDerivative.tracelessTorsion_mixedEuclid3Connection_ne_zero`,
  `CovariantDerivative.poplawskiTensor_mixedEuclid3Connection_ne_zero`,
  `CovariantDerivative.tracelessPoplawskiTensor_mixedEuclid3Connection_ne_zero`.

## References

* É. Cartan, *Sur les variétés à connexion affine et la théorie de la relativité généralisée*,
  Ann. Sci. École Norm. Sup. (3) 40 (1923), 325–412.
* L. P. Eisenhart, *Non-Riemannian Geometry*, Amer. Math. Soc. Colloq. Publ., Vol. 8, 1927.
* J. A. Schouten, *Ricci-Calculus: An Introduction to Tensor Analysis and Its Geometrical
  Applications*, 2nd ed., Springer, 1954.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963.
-/

public section

open Bundle FiberBundle Manifold Module TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace CovariantDerivative

/-! ### Section 1: Affine perturbations and the torsion-free symmetric part -/

section SymmetricPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Perturbing an affine connection `cov` by an endomorphism-valued one-form `A` shifts its
torsion tensor by `A x v u - A x u v`. -/
@[simp]
theorem torsion_addOneForm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (x : M) (u v : TangentSpace I x) :
    (cov.addOneForm A).torsion x u v = cov.torsion x u v + A x v u - A x u v := by
  rw [torsion_apply_eq_extend, torsion_apply_eq_extend]
  simp only [addOneForm_apply, add_apply, FiberBundle.extend_apply_self]
  abel

/-- The endomorphism-valued torsion correction one-form `y₀ ↦ x₀ ↦ -(2⁻¹ : ℝ) • T(x₀, y₀)`
(equivalently `(2⁻¹ : ℝ) • T(y₀, x₀)` by skew-symmetry of `T`), whose addition to `cov` cancels
its torsion tensor. Note that in `CovariantDerivative.addOneForm`, the first argument is the
differentiated section value `y₀` and the second is the direction `x₀`. -/
def torsionCorrectionOneForm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (2⁻¹ : ℝ) • cov.torsion x

/-- Unapplied characterization of `torsionCorrectionOneForm` as half the torsion tensor. -/
theorem torsionCorrectionOneForm_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) :
    cov.torsionCorrectionOneForm x = (2⁻¹ : ℝ) • cov.torsion x := by
  rfl

@[simp]
theorem torsionCorrectionOneForm_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (y₀ x₀ : TangentSpace I x) :
    cov.torsionCorrectionOneForm x y₀ x₀ = -(2⁻¹ : ℝ) • cov.torsion x x₀ y₀ := by
  change (2⁻¹ : ℝ) • cov.torsion x y₀ x₀ = -(2⁻¹ : ℝ) • cov.torsion x x₀ y₀
  rw [cov.torsion_antisymm y₀ x₀, smul_neg, neg_smul]

/-- Skew-symmetry of `torsionCorrectionOneForm` under argument swap. -/
theorem torsionCorrectionOneForm_antisymm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (y₀ x₀ : TangentSpace I x) :
    cov.torsionCorrectionOneForm x x₀ y₀ = -cov.torsionCorrectionOneForm x y₀ x₀ := by
  simp only [torsionCorrectionOneForm_apply]
  rw [cov.torsion_antisymm y₀ x₀]
  module

/-- Diagonal vanishing of `torsionCorrectionOneForm`. -/
theorem torsionCorrectionOneForm_self
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    cov.torsionCorrectionOneForm x v v = 0 := by
  simp

/-- The torsion correction one-form of a torsion-free connection vanishes identically. -/
theorem torsionCorrectionOneForm_eq_zero_of_isTorsionFree
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (x : M) :
    cov.torsionCorrectionOneForm x = 0 := by
  have ht0 : cov.torsion = 0 := (cov.isTorsionFree_iff_torsion_eq_zero).mp ht
  ext y₀ x₀
  simp [ht0]

/-- The **torsion-free symmetric part** `∇` of an affine connection `∇̂` (`cov`), defined by
subtracting half the torsion tensor: `∇_X Y = ∇̂_X Y - 2⁻¹ • T(X, Y)`. -/
def symmetricPart (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cov.addOneForm cov.torsionCorrectionOneForm

/-- Unapplied characterization of `symmetricPart` via `addOneForm`. -/
theorem symmetricPart_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.symmetricPart = cov.addOneForm cov.torsionCorrectionOneForm := by
  rfl

@[simp]
theorem symmetricPart_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    cov.symmetricPart Y x v = cov Y x v - (2⁻¹ : ℝ) • cov.torsion x v (Y x) := by
  simp [symmetricPart, addOneForm_apply, sub_eq_add_neg]

/-- On vector fields differentiable at `x`, the symmetric part evaluates to the classical
symmetrization `2⁻¹ • (∇̂_X Y + ∇̂_Y X + [X, Y])`. -/
theorem symmetricPart_apply_of_mdiffAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {X Y : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.symmetricPart Y x (X x) =
      (2⁻¹ : ℝ) • (cov Y x (X x) + cov X x (Y x) + mlieBracket I X Y x) := by
  rw [symmetricPart_apply, cov.torsion_apply hX hY]
  module

/-- The bundled torsion tensor of `cov.symmetricPart` vanishes identically. -/
@[simp]
theorem torsion_symmetricPart (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.symmetricPart.torsion = 0 := by
  ext x u v
  simp only [symmetricPart, torsion_addOneForm, torsionCorrectionOneForm_apply,
    Pi.zero_apply, zero_apply]
  rw [cov.torsion_antisymm v u]
  module

/-- The symmetric part `cov.symmetricPart` of any affine connection is torsion-free. -/
theorem isTorsionFree_symmetricPart
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.symmetricPart.IsTorsionFree :=
  (cov.symmetricPart.isTorsionFree_iff_torsion_eq_zero).mpr cov.torsion_symmetricPart

/-- A torsion-free connection is equal to its own symmetric part. -/
theorem symmetricPart_eq_self_of_isTorsionFree
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree) :
    cov.symmetricPart = cov := by
  have ht0 : cov.torsion = 0 := (cov.isTorsionFree_iff_torsion_eq_zero).mp ht
  ext Y x v
  simp [ht0]

/-- An affine connection equals its symmetric part if and only if it is torsion-free. -/
theorem symmetricPart_eq_self_iff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.symmetricPart = cov ↔ cov.IsTorsionFree := by
  refine ⟨fun h ↦ ?_, symmetricPart_eq_self_of_isTorsionFree⟩
  rw [← h]
  exact cov.isTorsionFree_symmetricPart

/-- Taking the symmetric part of an affine connection is idempotent. -/
@[simp]
theorem symmetricPart_idem (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    cov.symmetricPart.symmetricPart = cov.symmetricPart :=
  symmetricPart_eq_self_of_isTorsionFree cov.isTorsionFree_symmetricPart

/-- In dimension at most one, every affine connection on the tangent bundle has vanishing
torsion tensor. -/
theorem torsion_eq_zero_of_finrank_le_one
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E ≤ 1) :
    cov.torsion = 0 := by
  ext x u v
  simp only [Pi.zero_apply, zero_apply]
  have hdim' : Module.finrank ℝ (TangentSpace I x) ≤ 1 := by
    simpa only [TauCeti.finrank_tangentSpace] using hdim
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim' with h0 | h1
  · have : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp h0
    exact Subsingleton.elim _ _
  · let b := Module.finBasis ℝ (TangentSpace I x)
    let i₀ : Fin (Module.finrank ℝ (TangentSpace I x)) := ⟨0, by omega⟩
    have hrepr (w : TangentSpace I x) : w = b.repr w i₀ • b i₀ := by
      have hs := (b.sum_repr w).symm
      rw [Finset.sum_eq_single i₀] at hs
      · exact hs
      · intro i _ hi
        exact False.elim (hi (Fin.ext (by omega)))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hrepr u, hrepr v]
    simp [torsion_self]

/-- In dimension at most one, every affine connection on the tangent bundle is torsion-free. -/
theorem isTorsionFree_of_finrank_le_one
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E ≤ 1) :
    cov.IsTorsionFree :=
  (cov.isTorsionFree_iff_torsion_eq_zero).mpr (cov.torsion_eq_zero_of_finrank_le_one hdim)

end SymmetricPart

section SymmetricPartSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- If `cov` is a smooth (`C^∞`) covariant derivative on the tangent bundle of a Hausdorff smooth
manifold, then its torsion-free symmetric part `cov.symmetricPart` is also smooth. -/
theorem contMDiffCovariantDerivative_symmetricPart
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivative cov.symmetricPart ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (fun x ↦ cov.symmetricPart σ x)).2 fun X hX ↦ ?_
  have hcov₁ : CMDiff ∞ (T% (fun x ↦ cov σ x (X x))) :=
    cov.contMDiff_apply hX (by simpa using hσ')
  have hcov₂ : CMDiff ∞ (T% (fun x ↦ cov X x (σ x))) :=
    cov.contMDiff_apply hσ' (by simpa using hX)
  have hbr : CMDiff ∞ (T% (mlieBracket I X σ)) :=
    VectorField.contMDiff_mlieBracket hX hσ'
  have hconst : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ (2⁻¹ : ℝ)) := contMDiff_const
  refine (hconst.smul_section ((hcov₁.add_section hcov₂).add_section hbr)).congr fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1
  exact cov.symmetricPart_apply_of_mdiffAt (hX.mdifferentiable (by simp) x)
    (hσ'.mdifferentiable (by simp) x)

/-- Automatic smooth regularity instance for `cov.symmetricPart`. -/
instance instContMDiffCovariantDerivativeSymmetricPart
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivative cov.symmetricPart ∞ :=
  cov.contMDiffCovariantDerivative_symmetricPart

end SymmetricPartSmooth

/-! ### Section 2: Torsion trace one-form and traceless torsion tensor -/

section TraceAndTraceless

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The **torsion trace one-form** `𝒜_x : T_x M →ₗ[ℝ] ℝ` of an affine connection `cov`, defined by
`v ↦ (finrank ℝ E - 1)⁻¹ * tr(u ↦ T_x(v, u))`. For `2 ≤ finrank ℝ E`, `(finrank ℝ E - 1)` is the
exact normalization factor ensuring that `cov.tracelessTorsion` has zero left and right traces; in
dimension `≤ 1`, the torsion tensor itself vanishes so `torsionTraceForm` is `0`. -/
def torsionTraceForm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun v :=
    ((Module.finrank ℝ E : ℝ) - 1)⁻¹ *
      LinearMap.trace ℝ (TangentSpace I x) (cov.torsion x v).toLinearMap
  map_add' u v := by
    have hadd : ((cov.torsion x (u + v)).toLinearMap :
        TangentSpace I x →ₗ[ℝ] TangentSpace I x) =
        (cov.torsion x u).toLinearMap + (cov.torsion x v).toLinearMap := by
      ext w; simp
    rw [hadd, map_add, mul_add]
  map_smul' c v := by
    have hsmul : ((cov.torsion x (c • v)).toLinearMap :
        TangentSpace I x →ₗ[ℝ] TangentSpace I x) =
        c • (cov.torsion x v).toLinearMap := by
      ext w; simp
    rw [hsmul, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem torsionTraceForm_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    cov.torsionTraceForm x v =
      ((Module.finrank ℝ E : ℝ) - 1)⁻¹ *
        LinearMap.trace ℝ (TangentSpace I x) (cov.torsion x v).toLinearMap := by
  rfl

/-- Reformulation of `torsionTraceForm_apply` using the fiber dimension
`Module.finrank ℝ (TangentSpace I x)`. -/
theorem torsionTraceForm_apply_finrank_tangentSpace
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    cov.torsionTraceForm x v =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)⁻¹ *
        LinearMap.trace ℝ (TangentSpace I x) (cov.torsion x v).toLinearMap := by
  rw [TauCeti.finrank_tangentSpace, torsionTraceForm_apply]

/-- The torsion trace one-form of a torsion-free connection vanishes. -/
theorem torsionTraceForm_eq_zero_of_isTorsionFree
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (x : M) :
    cov.torsionTraceForm x = 0 := by
  have ht0 : cov.torsion = 0 := (cov.isTorsionFree_iff_torsion_eq_zero).mp ht
  ext v
  simp [ht0]

/-- In dimension at most one, `torsionTraceForm` vanishes identically. -/
theorem torsionTraceForm_eq_zero_of_finrank_le_one
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E ≤ 1) (x : M) :
    cov.torsionTraceForm x = 0 :=
  torsionTraceForm_eq_zero_of_isTorsionFree (cov.isTorsionFree_of_finrank_le_one hdim) x

@[simp]
theorem torsionTraceForm_symmetricPart
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    cov.symmetricPart.torsionTraceForm x = 0 :=
  torsionTraceForm_eq_zero_of_isTorsionFree cov.isTorsionFree_symmetricPart x

/-- Helper identity: `(D - 1) * cov.torsionTraceForm x u` equals the trace of `v ↦ T_x(u, v)` in
every finite dimension `D = finrank ℝ E` (including `D ≤ 1`, where both sides vanish). -/
private theorem finrank_sub_one_mul_torsionTraceForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u : TangentSpace I x) :
    ((Module.finrank ℝ E : ℝ) - 1) * cov.torsionTraceForm x u =
      LinearMap.trace ℝ (TangentSpace I x) (cov.torsion x u).toLinearMap := by
  by_cases hdim : Module.finrank ℝ E ≤ 1
  · rw [cov.torsion_eq_zero_of_finrank_le_one hdim]
    simp [torsionTraceForm_eq_zero_of_finrank_le_one cov hdim]
  · have hge : 2 ≤ Module.finrank ℝ E := by omega
    have hne : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := by
      have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hge
      linarith
    rw [torsionTraceForm_apply, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- The **traceless torsion tensor** `ℬ_x : T_x M →ₗ[ℝ] T_x M →ₗ[ℝ] T_x M` of an affine
connection `cov`, defined by
`(u, v) ↦ 2⁻¹ • T_x(u, v) - 2⁻¹ • (𝒜_x(u) • v - 𝒜_x(v) • u)`. -/
def tracelessTorsion (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u :=
    (2⁻¹ : ℝ) • (cov.torsion x u).toLinearMap -
      (2⁻¹ : ℝ) •
        (cov.torsionTraceForm x u • LinearMap.id - (cov.torsionTraceForm x).smulRight u)
  map_add' u₁ u₂ := by
    ext v
    simp only [map_add, LinearMap.sub_apply, LinearMap.smul_apply, add_apply,
      ContinuousLinearMap.coe_coe, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.add_apply]
    module
  map_smul' c u := by
    ext v
    simp only [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_apply,
      ContinuousLinearMap.coe_coe, LinearMap.id_apply, LinearMap.smulRight_apply,
      smul_eq_mul, RingHom.id_apply]
    module

@[simp]
theorem tracelessTorsion_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v : TangentSpace I x) :
    cov.tracelessTorsion x u v =
      (2⁻¹ : ℝ) • cov.torsion x u v -
        (2⁻¹ : ℝ) • (cov.torsionTraceForm x u • v - cov.torsionTraceForm x v • u) := by
  rfl

/-- Skew-symmetry of `tracelessTorsion` in its two vector arguments. -/
theorem tracelessTorsion_antisymm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v : TangentSpace I x) :
    cov.tracelessTorsion x u v = -cov.tracelessTorsion x v u := by
  simp only [tracelessTorsion_apply]
  rw [cov.torsion_antisymm u v]
  module

/-- Diagonal vanishing of `tracelessTorsion`. -/
theorem tracelessTorsion_self (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u : TangentSpace I x) :
    cov.tracelessTorsion x u u = 0 := by
  simp

/-- The traceless torsion tensor of a torsion-free connection vanishes. -/
theorem tracelessTorsion_eq_zero_of_isTorsionFree
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (x : M) :
    cov.tracelessTorsion x = 0 := by
  have ht0 : cov.torsion = 0 := (cov.isTorsionFree_iff_torsion_eq_zero).mp ht
  ext u v
  simp [ht0, torsionTraceForm_eq_zero_of_isTorsionFree ht]

/-- In dimension at most one, `tracelessTorsion` vanishes identically. -/
theorem tracelessTorsion_eq_zero_of_finrank_le_one
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E ≤ 1) (x : M) :
    cov.tracelessTorsion x = 0 :=
  tracelessTorsion_eq_zero_of_isTorsionFree (cov.isTorsionFree_of_finrank_le_one hdim) x

@[simp]
theorem tracelessTorsion_symmetricPart
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    cov.symmetricPart.tracelessTorsion x = 0 :=
  tracelessTorsion_eq_zero_of_isTorsionFree cov.isTorsionFree_symmetricPart x

omit [IsManifold I 2 M] in
/-- Trace of the pure-trace endomorphism `v ↦ A u • v - A v • u` equals
`(finrank ℝ E - 1) * A u`. -/
private theorem trace_pureTrace_right (x : M) (A : TangentSpace I x →ₗ[ℝ] ℝ)
    (u : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (A u • LinearMap.id - A.smulRight u) =
      ((Module.finrank ℝ E : ℝ) - 1) * A u := by
  rw [map_sub, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    TauCeti.finrank_tangentSpace, smul_eq_mul]
  ring

/-- **Right trace-freeness**: for every `u`, the endomorphism `v ↦ cov.tracelessTorsion x u v` has
trace zero. -/
@[simp]
theorem trace_tracelessTorsion_right
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (cov.tracelessTorsion x u) = 0 := by
  change LinearMap.trace ℝ (TangentSpace I x)
    ((2⁻¹ : ℝ) • (cov.torsion x u).toLinearMap -
      (2⁻¹ : ℝ) • (cov.torsionTraceForm x u • LinearMap.id -
        (cov.torsionTraceForm x).smulRight u)) = 0
  rw [map_sub, map_smul, map_smul, trace_pureTrace_right,
    finrank_sub_one_mul_torsionTraceForm, sub_self]

/-- **Left trace-freeness**: for every `v`, the endomorphism `u ↦ cov.tracelessTorsion x u v` has
trace zero. -/
@[simp]
theorem trace_tracelessTorsion_left
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) ((cov.tracelessTorsion x).flip v) = 0 := by
  have hflip : (cov.tracelessTorsion x).flip v = -(cov.tracelessTorsion x v) := by
    ext u
    exact cov.tracelessTorsion_antisymm x u v
  rw [hflip, map_neg, cov.trace_tracelessTorsion_right, neg_zero]

/-! ### Section 3: Irreducible decomposition and uniqueness -/

/-- Algebraic splitting of half the torsion tensor into `tracelessTorsion` and the pure-trace
wedge product with the identity. -/
theorem half_torsion_eq_tracelessTorsion_add_trace
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v : TangentSpace I x) :
    (2⁻¹ : ℝ) • cov.torsion x u v =
      cov.tracelessTorsion x u v +
        (2⁻¹ : ℝ) • (cov.torsionTraceForm x u • v - cov.torsionTraceForm x v • u) := by
  rw [tracelessTorsion_apply, sub_add_cancel]

/-- Unscaled algebraic splitting of the torsion tensor `T_x(u, v)` into `2 • tracelessTorsion` and
the pure-trace term `𝒜_x(u) • v - 𝒜_x(v) • u`. -/
theorem torsion_eq_two_smul_tracelessTorsion_add_trace
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v : TangentSpace I x) :
    cov.torsion x u v =
      (2 : ℝ) • cov.tracelessTorsion x u v +
        (cov.torsionTraceForm x u • v - cov.torsionTraceForm x v • u) := by
  rw [tracelessTorsion_apply]
  module

/-- **Irreducible affine connection decomposition**: every affine connection `cov` decomposes
pointwise into its torsion-free symmetric part, its traceless torsion tensor, and its torsion
trace one-form. -/
theorem eq_symmetricPart_add_tracelessTorsion_add_trace
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    cov Y x u =
      cov.symmetricPart Y x u + cov.tracelessTorsion x u (Y x) +
        (2⁻¹ : ℝ) •
          (cov.torsionTraceForm x u • Y x - cov.torsionTraceForm x (Y x) • u) := by
  rw [symmetricPart_apply, tracelessTorsion_apply]
  module

/-- **Uniqueness of the irreducible torsion decomposition** (`2 ≤ finrank ℝ E`): if `cov` is
expressed on differentiable vector fields as the sum of a torsion-free connection `cov'`, a
skew-symmetric left-traceless bilinear tensor field `B'`, and the pure-trace term of a one-form
`A'`, then `A' = cov.torsionTraceForm`, `B' = cov.tracelessTorsion`, and `cov'` agrees with
`cov.symmetricPart` on all differentiable sections. -/
theorem irreducible_torsion_decomposition_unique
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hdim : 2 ≤ Module.finrank ℝ E)
    (ht' : cov'.IsTorsionFree)
    (B' : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hB_anti : ∀ (x : M) (u v : TangentSpace I x), B' x u v = -B' x v u)
    (hB_tr : ∀ (x : M) (v : TangentSpace I x),
      LinearMap.trace ℝ (TangentSpace I x) ((B' x).flip v) = 0)
    (A' : Π x : M, TangentSpace I x →ₗ[ℝ] ℝ)
    (hdecomp : ∀ (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x),
      MDiffAt (T% Y) x →
        cov Y x u = cov' Y x u + B' x u (Y x) + (2⁻¹ : ℝ) • (A' x u • Y x - A' x (Y x) • u)) :
    (∀ x : M, A' x = cov.torsionTraceForm x) ∧
      (∀ x : M, B' x = cov.tracelessTorsion x) ∧
      (∀ (Y : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x),
        MDiffAt (T% Y) x → cov' Y x u = cov.symmetricPart Y x u) := by
  have htors (x : M) (u v : TangentSpace I x) :
      cov.torsion x u v = (2 : ℝ) • B' x u v + (A' x u • v - A' x v • u) := by
    let X := FiberBundle.extend E u
    let Y := FiberBundle.extend E v
    have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
    have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend ..
    have hXu : X x = u := FiberBundle.extend_apply_self ..
    have hYv : Y x = v := FiberBundle.extend_apply_self ..
    have h1 := hdecomp Y x (X x) hY
    have h2 := hdecomp X x (Y x) hX
    have ht0 : cov' Y x (X x) - cov' X x (Y x) = mlieBracket I X Y x :=
      (cov'.isTorsionFree_iff).mp ht' hX hY
    have htrw := cov.torsion_apply hX hY
    rw [hXu, hYv] at h1 h2 htrw
    rw [htrw, h1, h2, ← ht0, hXu, hYv, hB_anti x v u]
    module
  have hA : ∀ x : M, A' x = cov.torsionTraceForm x := by
    intro x
    ext u
    have hlin : (cov.torsion x u).toLinearMap =
        (2 : ℝ) • B' x u + (A' x u • LinearMap.id - (A' x).smulRight u) := by
      ext v
      exact htors x u v
    have htrB : LinearMap.trace ℝ (TangentSpace I x) (B' x u) = 0 := by
      have hflip : B' x u = -((B' x).flip u) := by
        ext v
        rw [LinearMap.neg_apply, LinearMap.flip_apply, hB_anti x u v]
      rw [hflip, map_neg, hB_tr x u, neg_zero]
    have htr := congrArg (LinearMap.trace ℝ (TangentSpace I x)) hlin
    rw [map_add, map_smul, htrB, smul_zero, zero_add, trace_pureTrace_right] at htr
    have hne : ((Module.finrank ℝ E : ℝ) - 1) ≠ 0 := by
      have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
      linarith
    rw [torsionTraceForm_apply, htr, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hB : ∀ x : M, B' x = cov.tracelessTorsion x := by
    intro x
    ext u v
    have h := htors x u v
    rw [hA x] at h
    rw [tracelessTorsion_apply, h]
    module
  refine ⟨hA, hB, fun Y x u hY ↦ ?_⟩
  have hd := hdecomp Y x u hY
  have hc := cov.eq_symmetricPart_add_tracelessTorsion_add_trace Y x u
  rw [hA x, hB x] at hd
  exact add_right_cancel (add_right_cancel (hd.symm.trans hc))

end TraceAndTraceless

/-! ### Section 4: Local-frame and coordinate-frame Christoffel symbol decomposition -/

section Christoffel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {ι : Type*}

/-- In any local frame `e` at `x ∈ e.baseSet`, the Christoffel symbols of `cov` decompose into
those of `cov.symmetricPart`, the frame components of `cov.tracelessTorsion`, and Kronecker delta
multiples of `cov.torsionTraceForm`. -/
theorem christoffelSymbol_eq_symmetricPart_add_torsion [DecidableEq ι]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (b : Basis ι ℝ E)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    {x : M} (hx : x ∈ e.baseSet) (i j k : ι) :
    christoffelSymbol I b e cov i j k x =
      christoffelSymbol I b e cov.symmetricPart i j k x +
        e.localFrameCoeff I b k x
          (cov.tracelessTorsion x (e.localFrame b i x) (e.localFrame b j x)) +
        (2⁻¹ : ℝ) *
          (cov.torsionTraceForm x (e.localFrame b i x) * (if k = j then 1 else 0) -
            cov.torsionTraceForm x (e.localFrame b j x) * (if k = i then 1 else 0)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by rwa [minSmoothness_of_isRCLikeNormedField]
  rw [christoffelSymbol_apply, christoffelSymbol_apply,
    cov.eq_symmetricPart_add_tracelessTorsion_add_trace (e.localFrame b j) x (e.localFrame b i x)]
  simp only [map_add, map_sub, map_smul, smul_eq_mul,
    TauCeti.Manifold.localFrameCoeff_localFrame b hx]

/-- In the coordinate frame of `(extChartAt I x₀).source`, the components of the torsion tensor are
the antisymmetrized Christoffel symbols `Γ̂ᵏᵢⱼ - Γ̂ᵏⱼᵢ`. -/
theorem localFrameCoeff_torsion_trivializationAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (b : Basis ι ℝ E) (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source) (i j k : ι) :
    (trivializationAt E (TangentSpace I) x₀).localFrameCoeff I b k x
        (cov.torsion x
          ((trivializationAt E (TangentSpace I) x₀).localFrame b i x)
          ((trivializationAt E (TangentSpace I) x₀).localFrame b j x)) =
      christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov i j k x -
        christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov j i k x := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by decide)
  have : IsManifold I (minSmoothness ℝ 2) M := by rwa [minSmoothness_of_isRCLikeNormedField]
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have hframe (l : ι) :
      MDiffAt (T% ((trivializationAt E (TangentSpace I) x₀).localFrame b l)) x :=
    (contMDiffAt_localFrame_of_mem 1 _ b l hbase).mdifferentiableAt one_ne_zero
  rw [cov.torsion_apply (hframe i) (hframe j),
    mlieBracket_localFrame_trivializationAt b x₀ hx i j, sub_zero, map_sub,
    christoffelSymbol_apply, christoffelSymbol_apply]

/-- **Coordinate-frame Christoffel symbols of `cov.symmetricPart`**: on `(extChartAt I x₀).source`,
the Christoffel symbols of `cov.symmetricPart` are the symmetrized Christoffel symbols
`2⁻¹ * (Γ̂ᵏᵢⱼ + Γ̂ᵏⱼᵢ)` of `cov`. -/
theorem christoffelSymbol_symmetricPart
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (b : Basis ι ℝ E) (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source) (i j k : ι) :
    christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov.symmetricPart i j k x =
      (2⁻¹ : ℝ) *
        (christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov i j k x +
          christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov j i k x) := by
  rw [christoffelSymbol_apply, symmetricPart_apply, map_sub, map_smul, smul_eq_mul,
    ← christoffelSymbol_apply, cov.localFrameCoeff_torsion_trivializationAt b x₀ hx i j k]
  ring

/-- **Coordinate-frame formula for `torsionTraceForm`**: on `(extChartAt I x₀).source`, evaluating
`cov.torsionTraceForm` on the `i`-th coordinate vector contracts the antisymmetrized Christoffel
symbols over the second and upper indices. -/
theorem torsionTraceForm_localFrame_trivializationAt [Fintype ι]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (b : Basis ι ℝ E) (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source) (i : ι) :
    cov.torsionTraceForm x ((trivializationAt E (TangentSpace I) x₀).localFrame b i x) =
      ((Module.finrank ℝ E : ℝ) - 1)⁻¹ *
        ∑ l : ι,
          (christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov i l l x -
            christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov l i l x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by rwa [minSmoothness_of_isRCLikeNormedField]
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  rw [torsionTraceForm_apply, TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hbase]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact cov.localFrameCoeff_torsion_trivializationAt b x₀ hx i l l

/-- **Holonomic Christoffel symbol decomposition**: on `(extChartAt I x₀).source`, each Christoffel
symbol `Γ̂ᵏᵢⱼ` decomposes into the symmetrized Christoffel symbol `2⁻¹ * (Γ̂ᵏᵢⱼ + Γ̂ᵏⱼᵢ)`, the
coordinate component of `cov.tracelessTorsion`, and the Kronecker delta trace term. -/
theorem christoffelSymbol_trivializationAt_decomp [DecidableEq ι]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (b : Basis ι ℝ E) (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source) (i j k : ι) :
    christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov i j k x =
      (2⁻¹ : ℝ) *
        (christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov i j k x +
          christoffelSymbol I b (trivializationAt E (TangentSpace I) x₀) cov j i k x) +
      (trivializationAt E (TangentSpace I) x₀).localFrameCoeff I b k x
        (cov.tracelessTorsion x
          ((trivializationAt E (TangentSpace I) x₀).localFrame b i x)
          ((trivializationAt E (TangentSpace I) x₀).localFrame b j x)) +
      (2⁻¹ : ℝ) *
        (cov.torsionTraceForm x ((trivializationAt E (TangentSpace I) x₀).localFrame b i x) *
            (if k = j then 1 else 0) -
          cov.torsionTraceForm x ((trivializationAt E (TangentSpace I) x₀).localFrame b j x) *
            (if k = i then 1 else 0)) := by
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have h1 := cov.christoffelSymbol_eq_symmetricPart_add_torsion b _ hbase i j k
  rw [cov.christoffelSymbol_symmetricPart b x₀ hx i j k] at h1
  exact h1

end Christoffel

/-! ### Section 5: Quadratic torsion bilinear forms (Popławski tensors) -/

section Poplawski

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- The **Popławski quadratic torsion bilinear form** on `TangentSpace I x`, defined
coordinate-freely as `(u, v) ↦ tr(w ↦ T_x(u, T_x(v, w)))`, whose components in a frame `e_λ` are
`T_μ^λ_ρ T_ν^ρ_λ`. -/
def poplawskiTensor (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) where
  toFun u :=
    { toFun := fun v ↦
        LinearMap.trace ℝ (TangentSpace I x)
          ((cov.torsion x u).toLinearMap.comp (cov.torsion x v).toLinearMap)
      map_add' := fun v₁ v₂ ↦ by
        have hc : (cov.torsion x u).toLinearMap.comp (cov.torsion x (v₁ + v₂)).toLinearMap =
            (cov.torsion x u).toLinearMap.comp (cov.torsion x v₁).toLinearMap +
              (cov.torsion x u).toLinearMap.comp (cov.torsion x v₂).toLinearMap := by
          ext w; simp
        rw [hc, map_add]
      map_smul' := fun c v ↦ by
        have hc : (cov.torsion x u).toLinearMap.comp (cov.torsion x (c • v)).toLinearMap =
            c • ((cov.torsion x u).toLinearMap.comp (cov.torsion x v).toLinearMap) := by
          ext w; simp
        rw [hc, map_smul, RingHom.id_apply] }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have hc : (cov.torsion x (u₁ + u₂)).toLinearMap.comp (cov.torsion x v).toLinearMap =
        (cov.torsion x u₁).toLinearMap.comp (cov.torsion x v).toLinearMap +
          (cov.torsion x u₂).toLinearMap.comp (cov.torsion x v).toLinearMap := by
      ext w; simp
    rw [hc, map_add]
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    have hc : (cov.torsion x (c • u)).toLinearMap.comp (cov.torsion x v).toLinearMap =
        c • ((cov.torsion x u).toLinearMap.comp (cov.torsion x v).toLinearMap) := by
      ext w; simp
    rw [hc, map_smul]

@[simp]
theorem poplawskiTensor_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v : TangentSpace I x) :
    cov.poplawskiTensor x u v =
      LinearMap.trace ℝ (TangentSpace I x)
        ((cov.torsion x u).toLinearMap.comp (cov.torsion x v).toLinearMap) := by
  rfl

/-- Symmetry of the Popławski quadratic torsion tensor in its two tangent arguments. -/
theorem poplawskiTensor_comm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v : TangentSpace I x) :
    cov.poplawskiTensor x u v = cov.poplawskiTensor x v u :=
  LinearMap.trace_comp_comm' (cov.torsion x v).toLinearMap (cov.torsion x u).toLinearMap

/-- `cov.poplawskiTensor x` is a symmetric bilinear form (`LinearMap.BilinForm.IsSymm`). -/
theorem poplawskiTensor_isSymm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) :
    (cov.poplawskiTensor x).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr (cov.poplawskiTensor_comm x)

/-- The Popławski quadratic torsion form of a torsion-free connection vanishes. -/
theorem poplawskiTensor_eq_zero_of_isTorsionFree
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (x : M) :
    cov.poplawskiTensor x = 0 := by
  have ht0 : cov.torsion = 0 := (cov.isTorsionFree_iff_torsion_eq_zero).mp ht
  ext u v
  simp [ht0]

@[simp]
theorem poplawskiTensor_symmetricPart
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    cov.symmetricPart.poplawskiTensor x = 0 :=
  poplawskiTensor_eq_zero_of_isTorsionFree cov.isTorsionFree_symmetricPart x

/-- Local-frame expansion of `poplawskiTensor` as a single trace sum over frame vectors. -/
theorem poplawskiTensor_eq_sum_localFrameCoeff {ι : Type*} [Fintype ι]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (b : Basis ι ℝ E)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    {x : M} (hx : x ∈ e.baseSet) (u v : TangentSpace I x) :
    cov.poplawskiTensor x u v =
      ∑ l : ι,
        e.localFrameCoeff I b l x (cov.torsion x u (cov.torsion x v (e.localFrame b l x))) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by rwa [minSmoothness_of_isRCLikeNormedField]
  exact TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hx
    ((cov.torsion x u).toLinearMap.comp (cov.torsion x v).toLinearMap)

/-- Full double-index basis expansion `∑_{l, r} T(v, e_l)^r * T(u, e_r)^l` of `poplawskiTensor` in
a local frame `e`. -/
theorem poplawskiTensor_localFrame_eq_sum {ι : Type*} [Fintype ι]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (b : Basis ι ℝ E)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    {x : M} (hx : x ∈ e.baseSet) (u v : TangentSpace I x) :
    cov.poplawskiTensor x u v =
      ∑ l : ι, ∑ r : ι,
        e.localFrameCoeff I b r x (cov.torsion x v (e.localFrame b l x)) *
          e.localFrameCoeff I b l x (cov.torsion x u (e.localFrame b r x)) := by
  rw [cov.poplawskiTensor_eq_sum_localFrameCoeff b e hx]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hexp : cov.torsion x v (e.localFrame b l x) =
      ∑ r : ι, e.localFrameCoeff I b r x (cov.torsion x v (e.localFrame b l x)) •
        e.localFrame b r x := by
    let w := cov.torsion x v (e.localFrame b l x)
    refine ((e.basisAt b hx).sum_repr w).symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    have hc := e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hx (FiberBundle.extend E w) r
    rw [FiberBundle.extend_apply_self] at hc
    rw [← hc, ← e.localFrame_apply_of_mem_baseSet b hx]
  conv_lhs => rw [hexp]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The **traceless Popławski quadratic torsion form** on `TangentSpace I x`, defined by
`(u, v) ↦ tr(w ↦ ℬ_x(u, ℬ_x(v, w)))` using `cov.tracelessTorsion`. -/
def tracelessPoplawskiTensor (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) where
  toFun u :=
    { toFun := fun v ↦
        LinearMap.trace ℝ (TangentSpace I x)
          ((cov.tracelessTorsion x u).comp (cov.tracelessTorsion x v))
      map_add' := fun v₁ v₂ ↦ by
        simp only [map_add, LinearMap.comp_add]
      map_smul' := fun c v ↦ by
        simp only [map_smul, LinearMap.comp_smul, RingHom.id_apply] }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_comp, LinearMap.add_apply]
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_comp,
      LinearMap.smul_apply, RingHom.id_apply]

@[simp]
theorem tracelessPoplawskiTensor_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v : TangentSpace I x) :
    cov.tracelessPoplawskiTensor x u v =
      LinearMap.trace ℝ (TangentSpace I x)
        ((cov.tracelessTorsion x u).comp (cov.tracelessTorsion x v)) := by
  rfl

/-- Symmetry of `tracelessPoplawskiTensor` in its two tangent arguments. -/
theorem tracelessPoplawskiTensor_comm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v : TangentSpace I x) :
    cov.tracelessPoplawskiTensor x u v = cov.tracelessPoplawskiTensor x v u :=
  LinearMap.trace_comp_comm' (cov.tracelessTorsion x v) (cov.tracelessTorsion x u)

/-- `cov.tracelessPoplawskiTensor x` is a symmetric bilinear form (`LinearMap.BilinForm.IsSymm`). -/
theorem tracelessPoplawskiTensor_isSymm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    (cov.tracelessPoplawskiTensor x).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr (cov.tracelessPoplawskiTensor_comm x)

/-- `tracelessPoplawskiTensor` vanishes for any torsion-free connection. -/
theorem tracelessPoplawskiTensor_eq_zero_of_isTorsionFree
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (x : M) :
    cov.tracelessPoplawskiTensor x = 0 := by
  ext u v
  simp [tracelessTorsion_eq_zero_of_isTorsionFree ht]

@[simp]
theorem tracelessPoplawskiTensor_symmetricPart
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    cov.symmetricPart.tracelessPoplawskiTensor x = 0 :=
  tracelessPoplawskiTensor_eq_zero_of_isTorsionFree cov.isTorsionFree_symmetricPart x

/-- Local-frame expansion of `tracelessPoplawskiTensor`. -/
theorem tracelessPoplawskiTensor_eq_sum_localFrameCoeff {ι : Type*} [Fintype ι]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (b : Basis ι ℝ E)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    {x : M} (hx : x ∈ e.baseSet) (u v : TangentSpace I x) :
    cov.tracelessPoplawskiTensor x u v =
      ∑ l : ι, e.localFrameCoeff I b l x
        (cov.tracelessTorsion x u (cov.tracelessTorsion x v (e.localFrame b l x))) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by rwa [minSmoothness_of_isRCLikeNormedField]
  exact TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hx
    ((cov.tracelessTorsion x u).comp (cov.tracelessTorsion x v))

/-- **Orthogonal trace–traceless splitting of the Popławski quadratic torsion form**: the cross
terms between `tracelessTorsion` and `torsionTraceForm` cancel identically, leaving
`P(u, v) = 4 * P_traceless(u, v) + (finrank ℝ E - 1) * 𝒜(u) * 𝒜(v)`. -/
theorem poplawskiTensor_eq_four_mul_tracelessPoplawskiTensor_add
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (u v : TangentSpace I x) :
    cov.poplawskiTensor x u v =
      4 * cov.tracelessPoplawskiTensor x u v +
        ((Module.finrank ℝ E : ℝ) - 1) *
          (cov.torsionTraceForm x u * cov.torsionTraceForm x v) := by
  have hT (z : TangentSpace I x) :
      (cov.torsion x z).toLinearMap =
        (2 : ℝ) • cov.tracelessTorsion x z +
          (cov.torsionTraceForm x z • LinearMap.id - (cov.torsionTraceForm x).smulRight z) := by
    ext w
    exact cov.torsion_eq_two_smul_tracelessTorsion_add_trace x z w
  have hexp :
      (cov.torsion x u).toLinearMap.comp (cov.torsion x v).toLinearMap =
        (4 : ℝ) • ((cov.tracelessTorsion x u).comp (cov.tracelessTorsion x v)) +
        (2 * cov.torsionTraceForm x v) • cov.tracelessTorsion x u +
        (2 * cov.torsionTraceForm x u) • cov.tracelessTorsion x v -
        (2 : ℝ) • (cov.torsionTraceForm x).smulRight (cov.tracelessTorsion x u v) -
        (2 : ℝ) •
          ((cov.torsionTraceForm x).comp (cov.tracelessTorsion x v)).smulRight u +
        (cov.torsionTraceForm x u * cov.torsionTraceForm x v) • LinearMap.id -
        cov.torsionTraceForm x u • (cov.torsionTraceForm x).smulRight v -
        cov.torsionTraceForm x v • (cov.torsionTraceForm x).smulRight u +
        (cov.torsionTraceForm x).smulRight (cov.torsionTraceForm x v • u) := by
    rw [hT u, hT v]
    ext w
    simp only [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.smul_comp,
      LinearMap.comp_add, LinearMap.comp_sub, LinearMap.comp_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.id_apply, LinearMap.smulRight_apply, map_smul]
    module
  rw [poplawskiTensor_apply, hexp]
  simp only [map_add, map_sub, map_smul, smul_eq_mul,
    cov.trace_tracelessTorsion_right, LinearMap.trace_smulRight,
    LinearMap.trace_id, TauCeti.finrank_tangentSpace, LinearMap.comp_apply]
  rw [← tracelessPoplawskiTensor_apply]
  have hanti : cov.torsionTraceForm x (cov.tracelessTorsion x v u) =
      -cov.torsionTraceForm x (cov.tracelessTorsion x u v) := by
    rw [cov.tracelessTorsion_antisymm x v u, map_neg]
  rw [hanti]
  ring

end Poplawski

/-! ### Section 6: Concrete smooth witnesses on `ℝ³` and `ℝ¹` sharpness -/

section Witnesses

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E1" => EuclideanSpace ℝ (Fin 1)

private def modelMixedBilinEuclid3 : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight
      ((EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) -
        (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight
      ((EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))

/-- Smooth constant-coefficient endomorphism-valued one-form on `EuclideanSpace ℝ (Fin 3)` acting
by `(y, x) ↦ y₀ (x₁ - x₂) e₁ + y₁ x₂ e₀`, combining both pure-trace and cyclic traceless torsion
sectors. -/
def mixedEuclid3OneForm (x : E3) :
    TangentSpace 𝓘(ℝ, E3) x →L[ℝ] TangentSpace 𝓘(ℝ, E3) x →L[ℝ] TangentSpace 𝓘(ℝ, E3) x :=
  ((ContinuousLinearMap.compL ℝ (TangentSpace 𝓘(ℝ, E3) x) E3 (TangentSpace 𝓘(ℝ, E3) x)
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ (TangentSpace 𝓘(ℝ, E3) x) E3 (E3 →L[ℝ] E3)
        modelMixedBilinEuclid3)
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).toContinuousLinearMap)).flip.comp
    (tangentSpaceCastModel 𝓘(ℝ, E3) x).toContinuousLinearMap |>.flip

private def euclid3Vec (x : E3) (i : Fin 3) : TangentSpace 𝓘(ℝ, E3) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm (EuclideanSpace.single i (1 : ℝ))

private theorem mixedEuclid3OneForm_apply (x : E3) (y₀ x₀ : TangentSpace 𝓘(ℝ, E3) x) :
    mixedEuclid3OneForm x y₀ x₀ =
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm
        (modelMixedBilinEuclid3 (tangentSpaceCastModel 𝓘(ℝ, E3) x y₀)
          (tangentSpaceCastModel 𝓘(ℝ, E3) x x₀)) :=
  rfl

/-- Concrete smooth affine connection on `EuclideanSpace ℝ (Fin 3)` obtained by perturbing the
Euclidean Levi-Civita connection by `mixedEuclid3OneForm`, exhibiting simultaneously nonvanishing
`torsionTraceForm`, `tracelessTorsion`, `poplawskiTensor`, and `tracelessPoplawskiTensor`. -/
def mixedEuclid3Connection :
    CovariantDerivative 𝓘(ℝ, E3) E3 (TangentSpace 𝓘(ℝ, E3) : E3 → Type _) :=
  (leviCivitaConnection 𝓘(ℝ, E3) E3).addOneForm mixedEuclid3OneForm

@[simp]
theorem mixedEuclid3Connection_apply (Y : Π x : E3, TangentSpace 𝓘(ℝ, E3) x) (x : E3)
    (v : TangentSpace 𝓘(ℝ, E3) x) :
    mixedEuclid3Connection Y x v =
      leviCivitaConnection 𝓘(ℝ, E3) E3 Y x v + mixedEuclid3OneForm x (Y x) v := by
  simp [mixedEuclid3Connection, addOneForm_apply]

/-- Smoothness (`C^∞`) of the concrete torsionful connection `mixedEuclid3Connection` on `ℝ³`. -/
instance instContMDiffCovariantDerivativeMixedEuclid3 :
    ContMDiffCovariantDerivative mixedEuclid3Connection ∞ := by
  have hLC_on : ContMDiffCovariantDerivativeOn E3 ∞
      (leviCivitaConnection 𝓘(ℝ, E3) E3).toFun Set.univ :=
    contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞) (n := ∞)
      isOpen_univ (by simp) (by simp)
  have : ContMDiffCovariantDerivative (leviCivitaConnection 𝓘(ℝ, E3) E3) ∞ :=
    contMDiffCovariantDerivativeOn_univ_iff.mp hLC_on
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (fun x ↦ mixedEuclid3Connection σ x)).2 fun X hX ↦ ?_
  have hLC : CMDiff ∞ (T% (fun x ↦ leviCivitaConnection 𝓘(ℝ, E3) E3 σ x (X x))) :=
    (leviCivitaConnection 𝓘(ℝ, E3) E3).contMDiff_apply hX (by simpa using hσ')
  have hσ_cd : ContDiff ℝ ∞ (σ : E3 → E3) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hσ'
  have hX_cd : ContDiff ℝ ∞ (X : E3 → E3) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX
  have hA_cd : ContDiff ℝ ∞
      (fun x : E3 ↦ (mixedEuclid3OneForm x (σ x) (X x) : TangentSpace 𝓘(ℝ, E3) x)) :=
    (modelMixedBilinEuclid3.contDiff.comp hσ_cd).clm_apply hX_cd
  have hA : CMDiff ∞ (T% (fun x ↦ mixedEuclid3OneForm x (σ x) (X x))) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 hA_cd
  refine (hLC.add_section hA).congr fun x ↦ ?_
  congr 1

private theorem mixedEuclid3Connection_torsion (x : E3) (u v : TangentSpace 𝓘(ℝ, E3) x) :
    mixedEuclid3Connection.torsion x u v =
      mixedEuclid3OneForm x v u - mixedEuclid3OneForm x u v := by
  rw [mixedEuclid3Connection, torsion_addOneForm, torsion_leviCivitaConnection_eq_zero]
  simp

private def euclid3BasisAt (x : E3) : Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) x) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
    (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm.toLinearEquiv

private theorem euclid3BasisAt_apply (x : E3) (i : Fin 3) :
    euclid3BasisAt x i = euclid3Vec x i := by
  simp [euclid3BasisAt, euclid3Vec, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

private theorem repr_euclid3BasisAt (x : E3) (w : TangentSpace 𝓘(ℝ, E3) x) (i : Fin 3) :
    (euclid3BasisAt x).repr w i = (tangentSpaceCastModel 𝓘(ℝ, E3) x w).ofLp i := by
  simp [euclid3BasisAt, EuclideanSpace.basisFun_repr]

private theorem trace_eq_sum_euclid3 (x : E3)
    (L : TangentSpace 𝓘(ℝ, E3) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E3) x) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, E3) x) L =
      ∑ i : Fin 3, (tangentSpaceCastModel 𝓘(ℝ, E3) x (L (euclid3Vec x i))).ofLp i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (euclid3BasisAt x) L, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, euclid3BasisAt_apply, repr_euclid3BasisAt]

private theorem finrank_euclid3 : Module.finrank ℝ E3 = 3 := by simp

private theorem torsionTraceForm_mixedEuclid3Connection_eval (x : E3) (i : Fin 3) :
    mixedEuclid3Connection.torsionTraceForm x (euclid3Vec x i) =
      if i = 0 then -(2⁻¹ : ℝ) else 0 := by
  rw [torsionTraceForm_apply, finrank_euclid3, trace_eq_sum_euclid3, Fin.sum_univ_three]
  fin_cases i <;>
    simp [mixedEuclid3Connection_torsion, mixedEuclid3OneForm_apply, modelMixedBilinEuclid3,
      euclid3Vec];
    norm_num

/-- At every point `x ∈ ℝ³`, `mixedEuclid3Connection` has a nonzero torsion trace one-form. -/
theorem torsionTraceForm_mixedEuclid3Connection_ne_zero (x : E3) :
    mixedEuclid3Connection.torsionTraceForm x ≠ 0 := by
  intro h0
  have h := congr($h0 (euclid3Vec x 0))
  rw [torsionTraceForm_mixedEuclid3Connection_eval] at h
  norm_num at h

/-- At every point `x ∈ ℝ³`, `mixedEuclid3Connection` has a nonzero traceless torsion tensor. -/
theorem tracelessTorsion_mixedEuclid3Connection_ne_zero (x : E3) :
    mixedEuclid3Connection.tracelessTorsion x ≠ 0 := by
  intro h0
  have h := congrArg
    (fun L : TangentSpace 𝓘(ℝ, E3) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E3) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, E3) x ↦
      (tangentSpaceCastModel 𝓘(ℝ, E3) x (L (euclid3Vec x 1) (euclid3Vec x 2))).ofLp 0) h0
  have heval : (tangentSpaceCastModel 𝓘(ℝ, E3) x
      (mixedEuclid3Connection.tracelessTorsion x (euclid3Vec x 1) (euclid3Vec x 2))).ofLp 0 =
      -(2⁻¹ : ℝ) := by
    rw [tracelessTorsion_apply, torsionTraceForm_mixedEuclid3Connection_eval,
      torsionTraceForm_mixedEuclid3Connection_eval, mixedEuclid3Connection_torsion]
    simp [mixedEuclid3OneForm_apply, modelMixedBilinEuclid3, euclid3Vec]
  rw [heval] at h
  simp at h

private theorem tracelessPoplawski_mixedEuclid3_two (x : E3) :
    mixedEuclid3Connection.tracelessPoplawskiTensor x (euclid3Vec x 2) (euclid3Vec x 2) =
      -(2⁻¹ : ℝ) := by
  rw [tracelessPoplawskiTensor_apply, trace_eq_sum_euclid3, Fin.sum_univ_three]
  have hB (u v : TangentSpace 𝓘(ℝ, E3) x) :
      mixedEuclid3Connection.tracelessTorsion x u v =
        (2⁻¹ : ℝ) • (mixedEuclid3OneForm x v u - mixedEuclid3OneForm x u v) -
          (2⁻¹ : ℝ) •
            (mixedEuclid3Connection.torsionTraceForm x u • v -
              mixedEuclid3Connection.torsionTraceForm x v • u) := by
    rw [tracelessTorsion_apply, mixedEuclid3Connection_torsion]
  have hA (w : TangentSpace 𝓘(ℝ, E3) x) :
      mixedEuclid3Connection.torsionTraceForm x w =
        -(2⁻¹ : ℝ) * (tangentSpaceCastModel 𝓘(ℝ, E3) x w).ofLp 0 := by
    have hw := ((euclid3BasisAt x).sum_repr w).symm
    conv_lhs => rw [hw]
    rw [map_sum, Fin.sum_univ_three]
    simp only [map_smul, smul_eq_mul, euclid3BasisAt_apply, repr_euclid3BasisAt,
      torsionTraceForm_mixedEuclid3Connection_eval]
    norm_num
    ring
  simp only [LinearMap.comp_apply, hB, hA]
  simp [mixedEuclid3OneForm_apply, modelMixedBilinEuclid3, euclid3Vec]
  norm_num

/-- At every point `x ∈ ℝ³`, `mixedEuclid3Connection` has a nonzero traceless Popławski
quadratic torsion form. -/
theorem tracelessPoplawskiTensor_mixedEuclid3Connection_ne_zero (x : E3) :
    mixedEuclid3Connection.tracelessPoplawskiTensor x ≠ 0 := by
  intro h0
  have h := congr($h0 (euclid3Vec x 2) (euclid3Vec x 2))
  rw [tracelessPoplawski_mixedEuclid3_two] at h
  simp at h

/-- At every point `x ∈ ℝ³`, `mixedEuclid3Connection` has a nonzero Popławski quadratic torsion
form. -/
theorem poplawskiTensor_mixedEuclid3Connection_ne_zero (x : E3) :
    mixedEuclid3Connection.poplawskiTensor x ≠ 0 := by
  intro h0
  have h := congr($h0 (euclid3Vec x 2) (euclid3Vec x 2))
  rw [poplawskiTensor_eq_four_mul_tracelessPoplawskiTensor_add,
    tracelessPoplawski_mixedEuclid3_two, torsionTraceForm_mixedEuclid3Connection_eval] at h
  simp at h

/-- **Sharpness of `2 ≤ finrank ℝ E` in dimension one**: on `EuclideanSpace ℝ (Fin 1)`, there
exists a nonzero linear form `A'` whose pure-trace operator `u, v ↦ A'(u) • v - A'(v) • u`
vanishes identically, showing that the one-form component in the irreducible decomposition is not
uniquely determined without `2 ≤ finrank ℝ E`. -/
theorem exists_ne_zero_pureTrace_eq_zero_euclid1 (x : E1) :
    ∃ A' : TangentSpace 𝓘(ℝ, E1) x →ₗ[ℝ] ℝ,
      A' ≠ 0 ∧ ∀ u v : TangentSpace 𝓘(ℝ, E1) x, A' u • v - A' v • u = 0 := by
  let A' : TangentSpace 𝓘(ℝ, E1) x →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).toLinearMap.comp
      (tangentSpaceCastModel 𝓘(ℝ, E1) x).toLinearEquiv.toLinearMap
  refine ⟨A', ?_, fun u v ↦ ?_⟩
  · intro h0
    let e₀ : TangentSpace 𝓘(ℝ, E1) x :=
      (tangentSpaceCastModel 𝓘(ℝ, E1) x).symm (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have h1 : A' e₀ = 1 := by simp [A', e₀]
    rw [h0] at h1
    simp at h1
  · apply (tangentSpaceCastModel 𝓘(ℝ, E1) x).injective
    ext i
    fin_cases i
    simp [A']
    ring

end Witnesses

end CovariantDerivative

end
