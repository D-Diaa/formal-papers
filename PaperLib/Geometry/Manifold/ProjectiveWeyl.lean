module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Projective Weyl Curvature Tensor and Projective Invariance

For a smooth connection `∇` on the tangent bundle of a finite-dimensional real manifold `M` with
curvature convention `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z` and Ricci contraction
`Ric(u, v) = tr(w ↦ R(w, u) v)`, this module develops the classical invariants of projective
differential geometry under standard Lean axioms:

1. **Homothetic (segmental) curvature**: the skew-symmetric bilinear form
   `homotheticCurvature cov x u v = tr(w ↦ R_x(u, v) w)`, its basis expansion, and its relation
   `homotheticCurvature cov x u v = Ric_x(v, u) - Ric_x(u, v)` to the skew-symmetric part of the
   Ricci tensor when `∇` is torsion-free.
2. **Projective Schouten and Weyl curvature tensors**: the projective Schouten `(0, 2)`-tensor
   `L_x(v, w) = ((dim T_x M)² - 1)⁻¹ * ((dim T_x M) * Ric_x(v, w) + Ric_x(w, v))`, the canonical
   affine projective Weyl `(1, 3)`-tensor
   `W_x(u, v) w = R_x(u, v) w - (L_x(v, w) • u - L_x(u, w) • v) - (L_x(v, u) - L_x(u, v)) • w`,
   the symmetric-Ricci simplification, skew-symmetry, coordinate formula in an arbitrary basis,
   vanishing of its first and second traces in dimension at least `2`, identity
   `tr(w ↦ W_x(u, v) w) = H_x(u, v) - (Ric_x(v, u) - Ric_x(u, v))` for its third trace (hence
   vanishing for every torsion-free connection), and identical vanishing in dimension at most `2`.
3. **Projective change of connection and projective invariance**: the symmetric `(1, 2)`-tensor
   `projectiveOneForm α` sending `(y₀, x₀) ↦ α(x₀) y₀ + α(y₀) x₀`, the projectively changed
   connection `projectiveChange cov α = cov + projectiveOneForm α`, preservation of
   torsion-freeness, characterization of `C^∞` regularity, transformation of the curvature, Ricci,
   projective Schouten, and homothetic curvature tensors under arbitrary smooth `1`-forms `α` via
   `projectiveDeformation`, and unconditional projective invariance of `W` (including the closed
   and exact `α = dφ` specializations).
4. **Three-dimensional non-vanishing**: in contrast to the Riemannian conformal Weyl tensor (which
   vanishes identically in dimension `3`), an explicit smooth torsion-free Ricci-flat affine
   connection on `EuclideanSpace ℝ (Fin 3)` has non-zero projective Weyl curvature tensor.

## Main declarations

* `PaperLib.CovariantDerivative.homotheticCurvature`: homothetic (segmental) curvature `2`-form
  of `∇`.
* `PaperLib.CovariantDerivative.projectiveSchouten`: projective Schouten `(0, 2)`-tensor `L`.
* `PaperLib.CovariantDerivative.projectiveWeylTensor`: canonical projective Weyl `(1, 3)`
  curvature tensor `W` of `∇`.
* `PaperLib.CovariantDerivative.projectiveWeylTensor_eq_of_ricciTensor_symm`: simplified formula
  for `W` when `Ric` is symmetric.
* `PaperLib.CovariantDerivative.trace_projectiveWeylTensor_first`,
  `PaperLib.CovariantDerivative.trace_projectiveWeylTensor_second`,
  `PaperLib.CovariantDerivative.trace_projectiveWeylTensor_third`,
  `PaperLib.CovariantDerivative.trace_projectiveWeylTensor_third_of_isTorsionFree`: trace
  identities for `W`.
* `PaperLib.CovariantDerivative.repr_projectiveWeylTensor_basis`: coordinate component formula.
* `PaperLib.CovariantDerivative.projectiveWeylTensor_eq_zero_of_finrank_le_two`: vanishing of `W`
  in dimension at most `2`.
* `PaperLib.CovariantDerivative.projectiveOneForm`,
  `PaperLib.CovariantDerivative.projectiveChange`,
  `PaperLib.CovariantDerivative.projectiveDeformation`: projective change of connection and its
  deformation bilinear form.
* `PaperLib.CovariantDerivative.curvatureTensor_projectiveChange_apply`,
  `PaperLib.CovariantDerivative.ricciTensor_projectiveChange_apply`,
  `PaperLib.CovariantDerivative.projectiveSchouten_projectiveChange`,
  `PaperLib.CovariantDerivative.homotheticCurvature_projectiveChange`,
  `PaperLib.CovariantDerivative.projectiveWeylTensor_projectiveChange`,
  `PaperLib.CovariantDerivative.projectiveWeylTensor_projectiveChange_mvfderiv`: curvature
  transformation and projective invariance of `W` for arbitrary smooth `1`-forms `α`.
* `PaperLib.CovariantDerivative.nonflatProjectiveConnection3D`,
  `PaperLib.CovariantDerivative.exists_isTorsionFree_projectiveWeylTensor_ne_zero_dim_three`:
  explicit `3`-D torsion-free connection with non-zero projective Weyl curvature.

## References

* L. P. Eisenhart, *Non-Riemannian Geometry*, Amer. Math. Soc. Colloq. Publ. 8 (1927), Chapter III.
* J. A. Schouten, *Ricci-Calculus*, 2nd ed., Springer (1954), Chapter VI, §5.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience (1963),
  Note 9.
* K. Nomizu and T. Sasaki, *Affine Differential Geometry*, Cambridge Univ. Press (1994),
  Chapter I, §4 and Chapter II, §2.
-/

public section

open Bundle FiberBundle VectorField _root_.CovariantDerivative
open scoped ContDiff Manifold Topology

noncomputable section

namespace PaperLib.CovariantDerivative

/-! ### 1. Homothetic (segmental) curvature -/

section HomotheticCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The homothetic (or segmental) curvature `2`-form of a smooth tangent-bundle connection at `x`,
defined by `homotheticCurvature cov x u v = tr(w ↦ R_x(u, v) w)`. -/
def homotheticCurvature (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (cov.curvatureTensor x).compr₂ (LinearMap.trace ℝ (TangentSpace I x))

/-- Unapplied trace characterization of `homotheticCurvature`. -/
theorem homotheticCurvature_def (x : M) :
    homotheticCurvature cov x =
      (cov.curvatureTensor x).compr₂ (LinearMap.trace ℝ (TangentSpace I x)) :=
  (rfl)

/-- The homothetic curvature `2`-form vanishes on repeated tangent arguments. -/
@[simp]
theorem homotheticCurvature_self (x : M) (u : TangentSpace I x) :
    homotheticCurvature cov x u u = 0 := by
  change LinearMap.trace ℝ (TangentSpace I x) (cov.curvatureTensor x u u) = 0
  simp

/-- Pointwise evaluation of `homotheticCurvature` as the trace of the curvature endomorphism. -/
@[simp, grind =]
theorem homotheticCurvature_apply (x : M) (u v : TangentSpace I x) :
    homotheticCurvature cov x u v =
      LinearMap.trace ℝ (TangentSpace I x) (cov.curvatureTensor x u v) :=
  (rfl)

/-- The homothetic curvature `2`-form is skew-symmetric in its two tangent arguments. -/
theorem homotheticCurvature_antisymm (x : M) (u v : TangentSpace I x) :
    homotheticCurvature cov x u v = -homotheticCurvature cov x v u := by
  rw [homotheticCurvature_apply, homotheticCurvature_apply, cov.curvatureTensor_antisymm x u v,
    map_neg]

/-- In any finite basis of `T_x M`, the homothetic curvature sums the diagonal entries of
`w ↦ R_x(u, v) w`. -/
theorem homotheticCurvature_eq_sum {ι : Type*} [Fintype ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    homotheticCurvature cov x u v =
      ∑ i, b.repr (cov.curvatureTensor x u v (b i)) i := by
  classical
  rw [homotheticCurvature_apply, LinearMap.trace_eq_matrix_trace ℝ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- A point with vanishing curvature tensor has vanishing homothetic curvature. -/
theorem homotheticCurvature_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : homotheticCurvature cov x = 0 := by
  ext u v
  simp [h]

/-- Contracting the first Bianchi identity of a torsion-free connection identifies the homothetic
curvature with the skew-symmetric part `Ric(v, u) - Ric(u, v)` of the Ricci tensor. -/
theorem homotheticCurvature_eq_sub_ricciTensor (ht : cov.IsTorsionFree) (x : M)
    (u v : TangentSpace I x) :
    homotheticCurvature cov x u v = cov.ricciTensor x v u - cov.ricciTensor x u v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  have ht0 : cov.torsion = 0 := (cov.isTorsionFree_iff_torsion_eq_zero).mp ht
  rw [homotheticCurvature_eq_sum cov x b u v, cov.ricciTensor_eq_sum x b v u,
    cov.ricciTensor_eq_sum x b u v, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcyc := congrArg (fun z ↦ b.repr z i) (cov.curvatureTensor_cyclic_eq_zero ht0 x u v (b i))
  have hanti : b.repr (cov.curvatureTensor x v (b i) u) i =
      -b.repr (cov.curvatureTensor x (b i) v u) i := by
    rw [cov.curvatureTensor_antisymm x v (b i), LinearMap.neg_apply, map_neg, Finsupp.neg_apply]
  simp only [map_add, map_zero, Finsupp.add_apply, Finsupp.zero_apply, hanti] at hcyc
  linarith

end HomotheticCurvature

/-! ### 2. Projective Schouten and Weyl curvature tensors -/

section ProjectiveWeylTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The projective Schouten `(0, 2)`-tensor of a smooth tangent-bundle connection at `x`, defined
by `L_x(v, w) = ((dim T_x M)² - 1)⁻¹ * ((dim T_x M) * Ric_x(v, w) + Ric_x(w, v))`. -/
def projectiveSchouten (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 - 1)⁻¹) •
    ((Module.finrank ℝ (TangentSpace I x) : ℝ) • cov.ricciTensor x + (cov.ricciTensor x).flip)

/-- Unapplied characterization of `projectiveSchouten`. -/
theorem projectiveSchouten_def (x : M) :
    projectiveSchouten cov x =
      (((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 - 1)⁻¹) •
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) • cov.ricciTensor x +
          (cov.ricciTensor x).flip) :=
  (rfl)

/-- Pointwise evaluation of `projectiveSchouten`. -/
@[simp, grind =]
theorem projectiveSchouten_apply (x : M) (v w : TangentSpace I x) :
    projectiveSchouten cov x v w =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 - 1)⁻¹ *
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) * cov.ricciTensor x v w +
          cov.ricciTensor x w v) :=
  (rfl)

/-- When the Ricci tensor at `x` is symmetric, the projective Schouten tensor simplifies to
`(dim T_x M - 1)⁻¹ * Ric_x(v, w)`. -/
theorem projectiveSchouten_eq_of_ricciTensor_symm (x : M)
    (hsymm : ∀ a b : TangentSpace I x, cov.ricciTensor x a b = cov.ricciTensor x b a)
    (v w : TangentSpace I x) :
    projectiveSchouten cov x v w =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)⁻¹ * cov.ricciTensor x v w := by
  rw [projectiveSchouten_apply, hsymm w v]
  set n : ℕ := Module.finrank ℝ (TangentSpace I x)
  by_cases hn1 : n = 1
  · simp [hn1]
  · have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsq : ((n : ℝ) ^ 2 - 1) = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
    rw [hsq, mul_inv, show (n : ℝ) * cov.ricciTensor x v w + cov.ricciTensor x v w =
      ((n : ℝ) + 1) * cov.ricciTensor x v w by ring]
    calc
      (((n : ℝ) - 1)⁻¹ * ((n : ℝ) + 1)⁻¹) * (((n : ℝ) + 1) * cov.ricciTensor x v w) =
          ((n : ℝ) - 1)⁻¹ * (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)) * cov.ricciTensor x v w := by ring
      _ = ((n : ℝ) - 1)⁻¹ * cov.ricciTensor x v w := by rw [inv_mul_cancel₀ hne, mul_one]

/-- Skew-symmetric part of the projective Schouten tensor in dimension at least `2`. -/
theorem projectiveSchouten_sub_flip (hdim : 2 ≤ Module.finrank ℝ E) (x : M)
    (u v : TangentSpace I x) :
    projectiveSchouten cov x v u - projectiveSchouten cov x u v =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) + 1)⁻¹ *
        (cov.ricciTensor x v u - cov.ricciTensor x u v) := by
  have hdim' : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    simpa only [TauCeti.finrank_tangentSpace] using hdim
  have hne : ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) ≠ 0 := by
    have hcast : (2 : ℝ) ≤ (Module.finrank ℝ (TangentSpace I x) : ℝ) := Nat.ofNat_le_cast.mpr hdim'
    linarith
  have hsq : ((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 - 1) =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1) *
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) + 1) := by ring
  rw [projectiveSchouten_apply, projectiveSchouten_apply, hsq, mul_inv]
  calc
    ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)⁻¹ *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) + 1)⁻¹ *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) * cov.ricciTensor x v u +
            cov.ricciTensor x u v) -
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)⁻¹ *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) + 1)⁻¹ *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) * cov.ricciTensor x u v +
            cov.ricciTensor x v u) =
      (((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)⁻¹ *
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) *
        (((Module.finrank ℝ (TangentSpace I x) : ℝ) + 1)⁻¹ *
          (cov.ricciTensor x v u - cov.ricciTensor x u v)) := by ring
    _ = ((Module.finrank ℝ (TangentSpace I x) : ℝ) + 1)⁻¹ *
        (cov.ricciTensor x v u - cov.ricciTensor x u v) := by
      rw [inv_mul_cancel₀ hne, one_mul]

/-- A point with vanishing curvature tensor has vanishing projective Schouten tensor. -/
theorem projectiveSchouten_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : projectiveSchouten cov x = 0 := by
  ext v w
  simp [h]

/-- The canonical affine projective Weyl curvature tensor of a smooth tangent-bundle connection at
`x`, defined as the `(1, 3)`-tensor
`W_x(u, v) w = R_x(u, v) w - (L_x(v, w) • u - L_x(u, w) • v) - (L_x(v, u) - L_x(u, v)) • w`,
where `L = projectiveSchouten cov` is the projective Schouten tensor. -/
def projectiveWeylTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  let L := projectiveSchouten cov x
  LinearMap.mk₂ ℝ
    (fun u v ↦ cov.curvatureTensor x u v -
      ((L v).smulRight u - (L u).smulRight v) -
      (L v u - L u v) • LinearMap.id)
    (fun u u' v ↦ by
      ext w
      simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, LinearMap.id_apply]
      module)
    (fun c u v ↦ by
      ext w
      simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
        LinearMap.id_apply, smul_eq_mul]
      module)
    (fun u v v' ↦ by
      ext w
      simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, LinearMap.id_apply]
      module)
    (fun c u v ↦ by
      ext w
      simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smulRight_apply,
        LinearMap.id_apply, smul_eq_mul]
      module)

/-- Endomorphism-level characterization of `projectiveWeylTensor`. -/
theorem projectiveWeylTensor_def (x : M) (u v : TangentSpace I x) :
    projectiveWeylTensor cov x u v =
      cov.curvatureTensor x u v -
        ((projectiveSchouten cov x v).smulRight u -
          (projectiveSchouten cov x u).smulRight v) -
        (projectiveSchouten cov x v u - projectiveSchouten cov x u v) • LinearMap.id :=
  (rfl)

/-- Pointwise evaluation of `projectiveWeylTensor`. -/
@[simp, grind =]
theorem projectiveWeylTensor_apply (x : M) (u v w : TangentSpace I x) :
    projectiveWeylTensor cov x u v w =
      cov.curvatureTensor x u v w -
        (projectiveSchouten cov x v w • u - projectiveSchouten cov x u w • v) -
        (projectiveSchouten cov x v u - projectiveSchouten cov x u v) • w :=
  (rfl)

/-- When the Ricci tensor at `x` is symmetric, the projective Weyl curvature tensor reduces to the
classical equiaffine formula
`R_x(u, v) w - (dim T_x M - 1)⁻¹ • (Ric_x(v, w) • u - Ric_x(u, w) • v)`. -/
theorem projectiveWeylTensor_eq_of_ricciTensor_symm (x : M)
    (hsymm : ∀ a b : TangentSpace I x, cov.ricciTensor x a b = cov.ricciTensor x b a)
    (u v w : TangentSpace I x) :
    projectiveWeylTensor cov x u v w =
      cov.curvatureTensor x u v w -
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)⁻¹ •
          (cov.ricciTensor x v w • u - cov.ricciTensor x u w • v) := by
  have h1 := projectiveSchouten_eq_of_ricciTensor_symm cov x hsymm v w
  have h2 := projectiveSchouten_eq_of_ricciTensor_symm cov x hsymm u w
  have h3 := projectiveSchouten_eq_of_ricciTensor_symm cov x hsymm v u
  have h4 := projectiveSchouten_eq_of_ricciTensor_symm cov x hsymm u v
  rw [projectiveWeylTensor_apply, h1, h2, h3, h4, hsymm v u, sub_self, zero_smul, sub_zero]
  simp [smul_sub, smul_smul]

/-- Swapping the first two tangent arguments negates the projective Weyl endomorphism. -/
theorem projectiveWeylTensor_antisymm (x : M) (u v : TangentSpace I x) :
    projectiveWeylTensor cov x u v = -projectiveWeylTensor cov x v u := by
  ext w
  simp only [projectiveWeylTensor_apply, LinearMap.neg_apply]
  rw [cov.curvatureTensor_antisymm x u v, LinearMap.neg_apply]
  module

/-- The projective Weyl endomorphism vanishes when its first two tangent arguments coincide. -/
@[simp]
theorem projectiveWeylTensor_self (x : M) (u : TangentSpace I x) :
    projectiveWeylTensor cov x u u = 0 := by
  ext w
  simp

/-- In dimension at least `2`, the first contraction `tr(u ↦ W_x(u, v) w)` of the projective Weyl
tensor vanishes identically. -/
theorem trace_projectiveWeylTensor_first (hdim : 2 ≤ Module.finrank ℝ E) (x : M)
    (v w : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x)
      (((projectiveWeylTensor cov x).flip v).flip w) = 0 := by
  let L := projectiveSchouten cov x
  have hmap : (((projectiveWeylTensor cov x).flip v).flip w) =
      (((cov.curvatureTensor x).flip v).flip w) -
        (L v w • LinearMap.id - (L.flip w).smulRight v) -
        ((L v).smulRight w - (L.flip v).smulRight w) := by
    ext u
    simp [L, sub_smul]
  have hdim' : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    simpa only [TauCeti.finrank_tangentSpace] using hdim
  have hne : ((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 - 1) ≠ 0 := by
    have hcast : (2 : ℝ) ≤ (Module.finrank ℝ (TangentSpace I x) : ℝ) := Nat.ofNat_le_cast.mpr hdim'
    nlinarith
  rw [hmap, map_sub, map_sub, map_sub, map_smul, map_sub, LinearMap.trace_id,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight, LinearMap.trace_smulRight,
    ← cov.ricciTensor_apply]
  simp only [LinearMap.flip_apply, smul_eq_mul, L, projectiveSchouten_apply]
  set n : ℝ := (Module.finrank ℝ (TangentSpace I x) : ℝ)
  calc
    cov.ricciTensor x v w -
        ((n ^ 2 - 1)⁻¹ * (n * cov.ricciTensor x v w + cov.ricciTensor x w v) * n -
          (n ^ 2 - 1)⁻¹ * (n * cov.ricciTensor x v w + cov.ricciTensor x w v)) -
        ((n ^ 2 - 1)⁻¹ * (n * cov.ricciTensor x v w + cov.ricciTensor x w v) -
          (n ^ 2 - 1)⁻¹ * (n * cov.ricciTensor x w v + cov.ricciTensor x v w)) =
      cov.ricciTensor x v w -
        ((n ^ 2 - 1)⁻¹ * (n ^ 2 - 1)) * cov.ricciTensor x v w := by ring
    _ = 0 := by rw [inv_mul_cancel₀ hne, one_mul, sub_self]

/-- In dimension at least `2`, the second contraction `tr(v ↦ W_x(u, v) w)` of the projective Weyl
tensor vanishes identically. -/
theorem trace_projectiveWeylTensor_second (hdim : 2 ≤ Module.finrank ℝ E) (x : M)
    (u w : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) ((projectiveWeylTensor cov x u).flip w) = 0 := by
  have hneg : (projectiveWeylTensor cov x u).flip w =
      -(((projectiveWeylTensor cov x).flip u).flip w) := by
    ext v
    simp only [LinearMap.flip_apply, LinearMap.neg_apply]
    rw [projectiveWeylTensor_antisymm cov x u v, LinearMap.neg_apply]
  rw [hneg, map_neg, trace_projectiveWeylTensor_first cov hdim x u w, neg_zero]

/-- The third contraction `tr(w ↦ W_x(u, v) w)` equals `H_x(u, v) - (Ric_x(v, u) - Ric_x(u, v))`,
and therefore vanishes identically whenever `cov` is torsion-free. -/
theorem trace_projectiveWeylTensor_third (x : M) (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (projectiveWeylTensor cov x u v) =
      homotheticCurvature cov x u v - (cov.ricciTensor x v u - cov.ricciTensor x u v) := by
  rw [projectiveWeylTensor_def, map_sub, map_sub, map_sub, map_smul, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight, LinearMap.trace_id, ← homotheticCurvature_apply]
  simp only [smul_eq_mul, projectiveSchouten_apply]
  by_cases hdim : Module.finrank ℝ (TangentSpace I x) ≤ 1
  · have hcurv : cov.curvatureTensor x = 0 := cov.curvatureTensor_eq_zero_of_finrank_le_one x hdim
    simp [hcurv]
  · have h2 : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by omega
    have hne : ((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 - 1) ≠ 0 := by
      have hcast : (2 : ℝ) ≤ (Module.finrank ℝ (TangentSpace I x) : ℝ) := Nat.ofNat_le_cast.mpr h2
      nlinarith
    set n : ℝ := (Module.finrank ℝ (TangentSpace I x) : ℝ)
    calc
      homotheticCurvature cov x u v -
          ((n ^ 2 - 1)⁻¹ * (n * cov.ricciTensor x v u + cov.ricciTensor x u v) -
            (n ^ 2 - 1)⁻¹ * (n * cov.ricciTensor x u v + cov.ricciTensor x v u)) -
          ((n ^ 2 - 1)⁻¹ * (n * cov.ricciTensor x v u + cov.ricciTensor x u v) -
            (n ^ 2 - 1)⁻¹ * (n * cov.ricciTensor x u v + cov.ricciTensor x v u)) * n =
        homotheticCurvature cov x u v -
          ((n ^ 2 - 1)⁻¹ * (n ^ 2 - 1)) * (cov.ricciTensor x v u - cov.ricciTensor x u v) := by
        ring
      _ = homotheticCurvature cov x u v - (cov.ricciTensor x v u - cov.ricciTensor x u v) := by
        rw [inv_mul_cancel₀ hne, one_mul]

/-- For every torsion-free smooth connection, the third contraction `tr(w ↦ W_x(u, v) w)` of the
projective Weyl curvature tensor vanishes identically. -/
theorem trace_projectiveWeylTensor_third_of_isTorsionFree (ht : cov.IsTorsionFree) (x : M)
    (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (projectiveWeylTensor cov x u v) = 0 := by
  rw [trace_projectiveWeylTensor_third, homotheticCurvature_eq_sub_ricciTensor cov ht x u v,
    sub_self]

/-- Coordinate component formula for the projective Weyl tensor in an arbitrary finite basis of
`T_x M`. -/
theorem repr_projectiveWeylTensor_basis {ι : Type*} [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (mu nu rho lam : ι) :
    b.repr (projectiveWeylTensor cov x (b mu) (b nu) (b rho)) lam =
      b.repr (cov.curvatureTensor x (b mu) (b nu) (b rho)) lam -
        (projectiveSchouten cov x (b nu) (b rho) * (if lam = mu then 1 else 0) -
          projectiveSchouten cov x (b mu) (b rho) * (if lam = nu then 1 else 0)) -
        (projectiveSchouten cov x (b nu) (b mu) - projectiveSchouten cov x (b mu) (b nu)) *
          (if lam = rho then 1 else 0) := by
  rw [projectiveWeylTensor_apply, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul,
    @eq_comm _ mu lam, @eq_comm _ nu lam, @eq_comm _ rho lam]

/-- A point with vanishing curvature tensor has vanishing projective Weyl tensor. -/
theorem projectiveWeylTensor_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : projectiveWeylTensor cov x = 0 := by
  ext u v w
  simp [h]

/-- In dimension at most `1`, the projective Weyl tensor vanishes identically. -/
theorem projectiveWeylTensor_eq_zero_of_finrank_le_one (hdim : Module.finrank ℝ E ≤ 1) (x : M) :
    projectiveWeylTensor cov x = 0 :=
  projectiveWeylTensor_eq_zero_of_curvatureTensor_eq_zero cov x
    (cov.curvatureTensor_eq_zero_of_finrank_le_one x
      (by simpa only [TauCeti.finrank_tangentSpace] using hdim))

/-- In dimension at most `2`, the projective Weyl tensor of every smooth connection vanishes
identically. -/
theorem projectiveWeylTensor_eq_zero_of_finrank_le_two (hdim : Module.finrank ℝ E ≤ 2) (x : M) :
    projectiveWeylTensor cov x = 0 := by
  rcases le_or_gt (Module.finrank ℝ E) 1 with h1 | hgt
  · exact projectiveWeylTensor_eq_zero_of_finrank_le_one cov h1 x
  have h2 : Module.finrank ℝ E = 2 := by omega
  have h2x : Module.finrank ℝ (TangentSpace I x) = 2 := by
    simpa only [TauCeti.finrank_tangentSpace] using h2
  let b : Module.Basis (Fin 2) ℝ (TangentSpace I x) :=
    (Module.finBasis ℝ (TangentSpace I x)).reindex (finCongr h2x)
  have h01 (w : TangentSpace I x) : projectiveWeylTensor cov x (b 0) (b 1) w = 0 := by
    apply b.repr.injective
    ext i
    fin_cases i
    · have ht1 := trace_projectiveWeylTensor_first cov (by omega) x (b 1) w
      rw [LinearMap.trace_eq_matrix_trace ℝ b] at ht1
      simp only [Matrix.trace, LinearMap.toMatrix_apply, Fin.sum_univ_two, LinearMap.flip_apply,
        projectiveWeylTensor_self, LinearMap.zero_apply, map_zero, Finsupp.zero_apply,
        add_zero, Matrix.diag_apply] at ht1
      simpa using ht1
    · have ht2 := trace_projectiveWeylTensor_second cov (by omega) x (b 0) w
      rw [LinearMap.trace_eq_matrix_trace ℝ b] at ht2
      simp only [Matrix.trace, LinearMap.toMatrix_apply, Fin.sum_univ_two, LinearMap.flip_apply,
        projectiveWeylTensor_self, LinearMap.zero_apply, map_zero, Finsupp.zero_apply,
        zero_add, Matrix.diag_apply] at ht2
      simpa using ht2
  refine b.ext fun i ↦ b.ext fun j ↦ LinearMap.ext fun w ↦ ?_
  fin_cases i <;> fin_cases j
  · simp
  · simpa using h01 w
  · simp [projectiveWeylTensor_antisymm cov x (b 1) (b 0), h01 w]
  · simp

/-- Projective-deformation curvature `R_x(u, v) w = (B(v, w) • u - B(u, w) • v) +
(B(v, u) - B(u, v)) • w` has vanishing projective Weyl tensor in dimension at least `2`. -/
theorem projectiveWeylTensor_eq_zero_of_curvatureTensor_eq_projective
    (hdim : 2 ≤ Module.finrank ℝ E) (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (h : ∀ u v w,
      cov.curvatureTensor x u v w = (B v w • u - B u w • v) + (B v u - B u v) • w) :
    projectiveWeylTensor cov x = 0 := by
  have hdim' : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    simpa only [TauCeti.finrank_tangentSpace] using hdim
  have hne : ((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 - 1) ≠ 0 := by
    have hcast : (2 : ℝ) ≤ (Module.finrank ℝ (TangentSpace I x) : ℝ) := Nat.ofNat_le_cast.mpr hdim'
    nlinarith
  have hric (v w : TangentSpace I x) :
      cov.ricciTensor x v w =
        (Module.finrank ℝ (TangentSpace I x) : ℝ) * B v w - B w v := by
    have hmap : (((cov.curvatureTensor x).flip v).flip w) =
        B v w • LinearMap.id - (B.flip w).smulRight v +
          ((B v).smulRight w - (B.flip v).smulRight w) := by
      ext u
      simp [h u v w, sub_smul]
    rw [cov.ricciTensor_apply, hmap, map_add, map_sub, map_sub, map_smul, LinearMap.trace_id,
      LinearMap.trace_smulRight, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
    simp only [LinearMap.flip_apply, smul_eq_mul]
    ring
  have hL (v w : TangentSpace I x) : projectiveSchouten cov x v w = B v w := by
    rw [projectiveSchouten_apply, hric v w, hric w v]
    set n : ℝ := (Module.finrank ℝ (TangentSpace I x) : ℝ)
    calc
      (n ^ 2 - 1)⁻¹ * (n * (n * B v w - B w v) + (n * B w v - B v w)) =
          ((n ^ 2 - 1)⁻¹ * (n ^ 2 - 1)) * B v w := by ring
      _ = B v w := by rw [inv_mul_cancel₀ hne, one_mul]
  ext u v w
  rw [projectiveWeylTensor_apply, h u v w, hL v w, hL u w, hL v u, hL u v]
  simp

/-- Symmetric pure-Ricci curvature `R_x(u, v) w = B(v, w) • u - B(u, w) • v` with symmetric `B`
has vanishing projective Weyl tensor in dimension at least `2`. -/
theorem projectiveWeylTensor_eq_zero_of_curvatureTensor_eq_smul_sub
    (hdim : 2 ≤ Module.finrank ℝ E) (x : M)
    (B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (hB : ∀ a b, B a b = B b a)
    (h : ∀ u v w, cov.curvatureTensor x u v w = B v w • u - B u w • v) :
    projectiveWeylTensor cov x = 0 :=
  projectiveWeylTensor_eq_zero_of_curvatureTensor_eq_projective cov hdim x B fun u v w ↦ by
    rw [h u v w, hB v u, sub_self, zero_smul, add_zero]

end ProjectiveWeylTensor

/-! ### 3. Projective change of connection and projective invariance -/

section ProjectiveChangeBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The symmetric `(1, 2)`-tensor associated with a `1`-form `α`, sending `(y₀, x₀)` to
`α_x(x₀) • y₀ + α_x(y₀) • x₀`. -/
def projectiveOneForm (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  ((α x).smulRight (ContinuousLinearMap.id ℝ (TangentSpace I x))).flip +
    (α x).smulRight (ContinuousLinearMap.id ℝ (TangentSpace I x))

/-- Unapplied characterization of `projectiveOneForm`. -/
theorem projectiveOneForm_def (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    projectiveOneForm α x =
      let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
      ((α x).smulRight (ContinuousLinearMap.id ℝ (TangentSpace I x))).flip +
        (α x).smulRight (ContinuousLinearMap.id ℝ (TangentSpace I x)) :=
  (rfl)

/-- Pointwise evaluation of `projectiveOneForm`. -/
@[simp, grind =]
theorem projectiveOneForm_apply (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M)
    (y₀ x₀ : TangentSpace I x) :
    projectiveOneForm α x y₀ x₀ = α x x₀ • y₀ + α x y₀ • x₀ := by
  rw [projectiveOneForm_def]
  simp

/-- `projectiveOneForm α` is symmetric in its two tangent arguments. -/
theorem projectiveOneForm_comm (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M)
    (y₀ x₀ : TangentSpace I x) :
    projectiveOneForm α x y₀ x₀ = projectiveOneForm α x x₀ y₀ := by
  rw [projectiveOneForm_apply, projectiveOneForm_apply, add_comm]

/-- The projective change `∇ + projectiveOneForm α` of a tangent-bundle connection `∇` by a
`1`-form `α`, sharing the same unparametrized geodesics. -/
def projectiveChange (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cov.addOneForm (projectiveOneForm α)

/-- Unapplied characterization of `projectiveChange`. -/
theorem projectiveChange_def (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    projectiveChange cov α = cov.addOneForm (projectiveOneForm α) :=
  (rfl)

/-- Pointwise evaluation of a projectively changed connection on a vector field and tangent
direction. -/
@[simp, grind =]
theorem projectiveChange_apply (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (Y : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    projectiveChange cov α Y x v = cov Y x v + (α x v • Y x + α x (Y x) • v) := by
  rw [projectiveChange_def]
  simp

/-- A projective change of a torsion-free connection remains torsion-free. -/
theorem isTorsionFree_projectiveChange
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (ht : cov.IsTorsionFree)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    (projectiveChange cov α).IsTorsionFree :=
  cov.isTorsionFree_addOneForm ht (projectiveOneForm_comm α)

end ProjectiveChangeBasic

section ProjectiveDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The pointwise projective deformation `(0, 2)`-tensor `P_x(u, w) = α_x(u) α_x(w) - (∇_u α)(w)`
associated with a `1`-form `α` and a tangent-bundle connection `∇`. -/
def projectiveDeformation (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (α x).toLinearMap.smulRight (α x).toLinearMap -
    (ContinuousLinearMap.coeLM ℝ).comp
      (cov.hom (_root_.CovariantDerivative.trivial ℝ) α x).toLinearMap

/-- Unapplied characterization of `projectiveDeformation`. -/
theorem projectiveDeformation_def (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) :
    projectiveDeformation cov α x =
      (α x).toLinearMap.smulRight (α x).toLinearMap -
        (ContinuousLinearMap.coeLM ℝ).comp
          (cov.hom (_root_.CovariantDerivative.trivial ℝ) α x).toLinearMap :=
  (rfl)

/-- Pointwise evaluation of `projectiveDeformation`. -/
@[simp, grind =]
theorem projectiveDeformation_apply (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) (x : M)
    (u w : TangentSpace I x) :
    projectiveDeformation cov α x u w =
      α x u * α x w - cov.hom (_root_.CovariantDerivative.trivial ℝ) α x u w :=
  (rfl)

/-- For a torsion-free connection `∇` and a smooth scalar function `φ : M → ℝ`, the exact `1`-form
`dφ` has symmetric covariant derivative (`∇(dφ)` is the symmetric Hessian). -/
theorem mvfderiv_mvfderiv_sub_covariantDerivative_comm (ht : cov.IsTorsionFree)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x (X x) - mvfderiv I φ x (cov Y x (X x)) =
      mvfderiv I (fun y ↦ mvfderiv I φ y (X y)) x (Y x) - mvfderiv I φ x (cov X x (Y x)) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hX' : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hY' : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hbr := mvfderiv_mlieBracket (I := I) (𝕜 := ℝ) (F := ℝ) (n := ∞)
    hφ.contMDiffAt (by simp) hX' hY'
  have htor : mvfderiv I φ x (mlieBracket I X Y x) =
      mvfderiv I φ x (cov Y x (X x)) - mvfderiv I φ x (cov X x (Y x)) := by
    rw [← (cov.isTorsionFree_iff).mp ht hX' hY', map_sub]
  linarith

end ProjectiveDeformation

section ProjectiveInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- A `1`-form `α` yields a `C^∞` projectively changed connection `projectiveChange cov α` when
`α` evaluates smoothly on every smooth vector field. -/
theorem contMDiffCovariantDerivative_projectiveChange
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hα : ∀ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) →
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ α x (X x))) :
    ContMDiffCovariantDerivative (projectiveChange cov α) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    have hσ' : CMDiff ∞ (T% σ) := hσ.of_le le_self_add
    refine (TauCeti.Manifold.contMDiff_hom_iff _).mpr fun X hX ↦ ?_
    have hcov : CMDiff ∞ (T% (fun x ↦ cov σ x (X x))) := cov.contMDiff_apply hX hσ
    have h1 : CMDiff ∞ (T% (fun x ↦ α x (X x) • σ x)) := (hα X hX).smul_section hσ'
    have h2 : CMDiff ∞ (T% (fun x ↦ α x (σ x) • X x)) := (hα σ hσ').smul_section hX
    exact (hcov.add_section (h1.add_section h2)).congr fun x ↦ by simp

/-- `projectiveChange cov α` is a `C^∞` connection if and only if `α` pairs every smooth vector
field to a smooth real-valued function. -/
theorem contMDiffCovariantDerivative_projectiveChange_iff
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    ContMDiffCovariantDerivative (projectiveChange cov α) ∞ ↔
      ∀ X : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) →
        ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ α x (X x)) := by
  refine ⟨fun h X hX x₀ ↦ ?_, contMDiffCovariantDerivative_projectiveChange cov⟩
  let e := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (e.open_baseSet.mem_nhds hx₀)).mem_iff.mp
      (e.open_baseSet.mem_nhds hx₀)
  let b := Module.finBasis ℝ E
  let E_loc (i : Fin (Module.finrank ℝ E)) : Π y : M, TangentSpace I y :=
    (ρ : M → ℝ) • e.localFrame b i
  have hE (i : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% (E_loc i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ
      (e.contMDiffOn_localFrame_baseSet ∞ b i)
  let S (i : Fin (Module.finrank ℝ E)) : Π y : M, TangentSpace I y :=
    fun y ↦ (projectiveChange cov α) (E_loc i) y (X y) - cov (E_loc i) y (X y)
  have hS (i : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% (S i)) :=
    ((projectiveChange cov α).contMDiff_apply hX (by simpa using hE i)).sub_section
      (cov.contMDiff_apply hX (by simpa using hE i))
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ e.localFrameCoeff I b i y (S i y)) x₀ :=
    contMDiffAt_localFrameCoeff b hx₀ ((hS i) x₀) i
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ i : Fin (Module.finrank ℝ E), e.localFrameCoeff I b i y (S i y)) x₀ := by
    simpa [Finset.sum_apply] using
      ContMDiffAt.sum (t := Finset.univ) fun i _ ↦ hcoord i
  have hne : ((Module.finrank ℝ E : ℝ) + 1) ≠ 0 := by positivity
  refine ((contMDiffAt_const (c := ((Module.finrank ℝ E : ℝ) + 1)⁻¹)).mul
    hsum).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀, ρ.eventuallyEq_one] with y hy hρy
  have hEy (i : Fin (Module.finrank ℝ E)) : E_loc i y = e.localFrame b i y := by
    simp [E_loc, hρy]
  have hSy (i : Fin (Module.finrank ℝ E)) :
      S i y = projectiveOneForm α y (e.localFrame b i y) (X y) := by
    simp [S, hEy i]
  have htr : ∑ i : Fin (Module.finrank ℝ E), e.localFrameCoeff I b i y (S i y) =
      LinearMap.trace ℝ (TangentSpace I y)
        (α y (X y) • LinearMap.id + (α y).toLinearMap.smulRight (X y)) := by
    rw [TauCeti.Manifold.trace_eq_sum_localFrameCoeff (I := I) (b := b) hy]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (e.localFrameCoeff I b i y) ?_
    simp [hSy i]
  simp only [Pi.mul_apply]
  rw [htr, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul, TauCeti.finrank_tangentSpace]
  symm
  calc
    ((Module.finrank ℝ E : ℝ) + 1)⁻¹ * (α y (X y) * (Module.finrank ℝ E : ℝ) + α y (X y)) =
        (((Module.finrank ℝ E : ℝ) + 1)⁻¹ * ((Module.finrank ℝ E : ℝ) + 1)) * α y (X y) := by ring
    _ = α y (X y) := by rw [inv_mul_cancel₀ hne, one_mul]

private theorem contMDiff_hom_oneForm_of_projectiveChange
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    [ContMDiffCovariantDerivative (projectiveChange cov α) ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y) x (α x)) := by
  have hα := (contMDiffCovariantDerivative_projectiveChange_iff cov α).mp inferInstance
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (W := Bundle.Trivial M ℝ) (G := ℝ) α).mpr fun X hX x ↦ ?_
  rw [contMDiffAt_section_iff]
  simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply] using
    (hα X hX) x

/-- On smooth vector fields, `projectiveDeformation` evaluates as
`α_x(u) α_x(Z x) - (d(α(Z))_x(u) - α_x(∇_u Z))`. -/
theorem projectiveDeformation_apply_section {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    [ContMDiffCovariantDerivative (projectiveChange cov α) ∞]
    {Z : Π x : M, TangentSpace I x} (hZ : CMDiff ∞ (T% Z)) (x : M) (u : TangentSpace I x) :
    projectiveDeformation cov α x u (Z x) =
      α x u * α x (Z x) - (mvfderiv I (fun y ↦ α y (Z y)) x u - α x (cov Z x u)) := by
  have hA :=
    (contMDiff_hom_oneForm_of_projectiveChange cov (α := α) x).mdifferentiableAt (by simp)
  have hhom := cov.hom_apply (_root_.CovariantDerivative.trivial ℝ) hA
    (hZ.mdifferentiableAt (by simp)) u
  rw [projectiveDeformation_apply]
  simpa using congrArg (α x u * α x (Z x) - ·) hhom

/-- **Curvature transformation under an arbitrary smooth projective change.** When `∇` is
torsion-free and `α` is any smooth `1`-form, the curvature tensor of `projectiveChange cov α`
satisfies `R^{\tilde ∇}_x(u, v) w = R^∇_x(u, v) w + (P_x(v, w) • u - P_x(u, w) • v) +
(P_x(v, u) - P_x(u, v)) • w`, where `P = projectiveDeformation cov α`. -/
theorem curvatureTensor_projectiveChange_apply
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    [ContMDiffCovariantDerivative (projectiveChange cov α) ∞]
    (ht : cov.IsTorsionFree) (x : M) (u v w : TangentSpace I x) :
    (projectiveChange cov α).curvatureTensor x u v w =
      cov.curvatureTensor x u v w +
        (projectiveDeformation cov α x v w • u - projectiveDeformation cov α x u w • v) +
        (projectiveDeformation cov α x v u - projectiveDeformation cov α x u v) • w := by
  have hα := (contMDiffCovariantDerivative_projectiveChange_iff cov α).mp inferInstance
  have ht0 : cov.torsion = 0 := (cov.isTorsionFree_iff_torsion_eq_zero).mp ht
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [(projectiveChange cov α).curvatureTensor_apply x hX hY hZ,
    cov.curvatureTensor_apply x hX hY hZ,
    projectiveDeformation_apply_section cov hZ x (Y x),
    projectiveDeformation_apply_section cov hZ x (X x),
    projectiveDeformation_apply_section cov hX x (Y x),
    projectiveDeformation_apply_section cov hY x (X x)]
  have hA {U V : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
      MDiffAt (T% (fun y ↦ projectiveOneForm α y (U y) (V y))) x :=
    ((((hα V hV).smul_section hU).add_section ((hα U hU).smul_section hV)).congr
      fun y ↦ by simp).mdifferentiableAt (by simp)
  have hcovZ {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) :
      MDiffAt (T% (fun y ↦ cov Z y (U y))) x :=
    (cov.contMDiff_apply hU (by simpa using hZ)).mdifferentiableAt (by simp)
  rw [projectiveChange_def,
    cov.curvatureOperator_addOneForm_of_torsion_eq_zero ht0 (projectiveOneForm α)
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
      (hcovZ hX) (hcovZ hY) (hA hZ hX) (hA hZ hY)]
  have hleib {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (z : TangentSpace I x) :
      cov (fun y ↦ projectiveOneForm α y (Z y) (U y)) x z =
        mvfderiv I (fun y ↦ α y (U y)) x z • Z x + α x (U x) • cov Z x z +
          mvfderiv I (fun y ↦ α y (Z y)) x z • U x + α x (Z x) • cov U x z := by
    have hfun : (fun y ↦ projectiveOneForm α y (Z y) (U y)) =
        (fun y ↦ α y (U y)) • Z + (fun y ↦ α y (Z y)) • U := by
      funext y; simp
    have hdU : MDiffAt (fun y ↦ α y (U y)) x := (hα U hU).mdifferentiableAt (by simp)
    have hdZ : MDiffAt (fun y ↦ α y (Z y)) x := (hα Z hZ).mdifferentiableAt (by simp)
    have hZx : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
    have hUx : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
    rw [hfun, cov.isCovariantDerivativeOnUniv.add (hdU.smul_section hZx) (hdZ.smul_section hUx),
      add_apply,
      cov.covariantDerivative_smul_section_apply hdU hZx z,
      cov.covariantDerivative_smul_section_apply hdZ hUx z]
    abel
  rw [hleib hY (X x), hleib hX (Y x)]
  have hα_smul (c : ℝ) (z : TangentSpace I x) : α x (c • z) = c * α x z := by
    simpa only [ContinuousLinearMap.coe_coe, smul_eq_mul] using (α x).toLinearMap.map_smul c z
  have hquad :
      projectiveOneForm α x (projectiveOneForm α x (Z x) (Y x)) (X x) -
        projectiveOneForm α x (projectiveOneForm α x (Z x) (X x)) (Y x) =
      (α x (Y x) * α x (Z x)) • X x - (α x (X x) * α x (Z x)) • Y x := by
    rw [projectiveOneForm_apply, projectiveOneForm_apply, projectiveOneForm_apply,
      projectiveOneForm_apply, (α x).map_add, (α x).map_add,
      hα_smul, hα_smul, hα_smul, hα_smul]
    module
  rw [hquad]
  simp only [projectiveOneForm_apply]
  module

/-- **Ricci transformation under an arbitrary smooth projective change.** When `∇` is torsion-free
and `α` is any smooth `1`-form, the Ricci tensor transforms by
`Ric^{\tilde ∇}_x(v, w) = Ric^∇_x(v, w) + (dim T_x M) * P_x(v, w) - P_x(w, v)`. -/
theorem ricciTensor_projectiveChange_apply
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    [ContMDiffCovariantDerivative (projectiveChange cov α) ∞]
    (ht : cov.IsTorsionFree) (x : M) (v w : TangentSpace I x) :
    (projectiveChange cov α).ricciTensor x v w =
      cov.ricciTensor x v w +
        (Module.finrank ℝ (TangentSpace I x) : ℝ) * projectiveDeformation cov α x v w -
        projectiveDeformation cov α x w v := by
  let P := projectiveDeformation cov α x
  have hmap : (((projectiveChange cov α).curvatureTensor x).flip v).flip w =
      (((cov.curvatureTensor x).flip v).flip w) +
        (P v w • LinearMap.id - (P.flip w).smulRight v) +
        ((P v).smulRight w - (P.flip v).smulRight w) := by
    ext u
    simp [curvatureTensor_projectiveChange_apply cov (α := α) ht x u v w, P, sub_smul]
  rw [ricciTensor_apply, hmap, map_add, map_add, map_sub, map_sub, map_smul, LinearMap.trace_id,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight, LinearMap.trace_smulRight,
    ← cov.ricciTensor_apply]
  simp only [LinearMap.flip_apply, smul_eq_mul, P]
  ring

/-- **Projective Schouten transformation.** For any torsion-free smooth connection `∇` in dimension
at least `2` and any smooth `1`-form `α`, the projective Schouten tensor transforms additively by
the projective deformation tensor: `L^{\tilde ∇}_x = L^∇_x + P_x`. -/
theorem projectiveSchouten_projectiveChange
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    [ContMDiffCovariantDerivative (projectiveChange cov α) ∞]
    (ht : cov.IsTorsionFree) (hdim : 2 ≤ Module.finrank ℝ E) (x : M) :
    projectiveSchouten (projectiveChange cov α) x =
      projectiveSchouten cov x + projectiveDeformation cov α x := by
  have hdim' : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    simpa only [TauCeti.finrank_tangentSpace] using hdim
  have hne : ((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 - 1) ≠ 0 := by
    have hcast : (2 : ℝ) ≤ (Module.finrank ℝ (TangentSpace I x) : ℝ) := Nat.ofNat_le_cast.mpr hdim'
    nlinarith
  ext v w
  simp only [LinearMap.add_apply, projectiveSchouten_apply]
  rw [ricciTensor_projectiveChange_apply cov ht x v w,
    ricciTensor_projectiveChange_apply cov ht x w v]
  set n : ℝ := (Module.finrank ℝ (TangentSpace I x) : ℝ)
  set P := projectiveDeformation cov α x
  calc
    (n ^ 2 - 1)⁻¹ *
          (n * (cov.ricciTensor x v w + n * P v w - P w v) +
            (cov.ricciTensor x w v + n * P w v - P v w)) =
        (n ^ 2 - 1)⁻¹ * (n * cov.ricciTensor x v w + cov.ricciTensor x w v) +
          ((n ^ 2 - 1)⁻¹ * (n ^ 2 - 1)) * P v w := by ring
    _ = (n ^ 2 - 1)⁻¹ * (n * cov.ricciTensor x v w + cov.ricciTensor x w v) + P v w := by
        rw [inv_mul_cancel₀ hne, one_mul]

/-- **Homothetic curvature transformation.** Under an arbitrary smooth projective change of a
torsion-free connection, the homothetic curvature shifts by
`(dim T_x M + 1) * (P_x(v, u) - P_x(u, v))`. -/
theorem homotheticCurvature_projectiveChange
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    [ContMDiffCovariantDerivative (projectiveChange cov α) ∞]
    (ht : cov.IsTorsionFree) (x : M) (u v : TangentSpace I x) :
    homotheticCurvature (projectiveChange cov α) x u v =
      homotheticCurvature cov x u v +
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) + 1) *
          (projectiveDeformation cov α x v u - projectiveDeformation cov α x u v) := by
  let P := projectiveDeformation cov α x
  have hmap : (projectiveChange cov α).curvatureTensor x u v =
      cov.curvatureTensor x u v + ((P v).smulRight u - (P u).smulRight v) +
        (P v u - P u v) • LinearMap.id := by
    ext w
    exact curvatureTensor_projectiveChange_apply cov ht x u v w
  rw [homotheticCurvature_apply, hmap, map_add, map_add, map_sub, map_smul,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight, LinearMap.trace_id,
    ← homotheticCurvature_apply]
  simp only [smul_eq_mul, P]
  ring

/-- Under a closed projective change (`dα = 0`) of a torsion-free connection, the homothetic
curvature `2`-form is preserved. -/
theorem homotheticCurvature_projectiveChange_of_closed
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    [ContMDiffCovariantDerivative (projectiveChange cov α) ∞]
    (ht : cov.IsTorsionFree)
    (hdα : ∀ (X Y : Π x : M, TangentSpace I x) (x : M),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
        mvfderiv I (fun y ↦ α y (Y y)) x (X x) - α x (cov Y x (X x)) =
          mvfderiv I (fun y ↦ α y (X y)) x (Y x) - α x (cov X x (Y x)))
    (x : M) :
    homotheticCurvature (projectiveChange cov α) x = homotheticCurvature cov x := by
  ext u v
  have hP_symm : projectiveDeformation cov α x u v = projectiveDeformation cov α x v u := by
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    rw [projectiveDeformation_apply_section cov hY x (X x),
      projectiveDeformation_apply_section cov hX x (Y x), hdα X Y x hX hY]
    ring
  rw [homotheticCurvature_projectiveChange cov ht x u v, hP_symm, sub_self, mul_zero, add_zero]

/-- **Projective invariance of the projective Weyl curvature tensor.** For a torsion-free smooth
connection `∇` in dimension at least `2` and any smooth `1`-form `α`, the projective Weyl tensor
of `projectiveChange cov α` equals that of `cov`. -/
theorem projectiveWeylTensor_projectiveChange
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    [ContMDiffCovariantDerivative (projectiveChange cov α) ∞]
    (ht : cov.IsTorsionFree) (hdim : 2 ≤ Module.finrank ℝ E) (x : M) :
    projectiveWeylTensor (projectiveChange cov α) x = projectiveWeylTensor cov x := by
  ext u v w
  rw [projectiveWeylTensor_apply, projectiveWeylTensor_apply,
    curvatureTensor_projectiveChange_apply cov ht x u v w,
    projectiveSchouten_projectiveChange cov ht hdim x]
  simp only [LinearMap.add_apply]
  module

/-- **Exact projective invariance.** For a smooth scalar function `φ : M → ℝ` and a torsion-free
connection `∇` in dimension at least `2`, the projectively changed connection
`projectiveChange cov (mvfderiv I φ)` is `C^∞` and has the same projective Weyl tensor as
`cov`. -/
theorem projectiveWeylTensor_projectiveChange_mvfderiv
    (ht : cov.IsTorsionFree) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hdim : 2 ≤ Module.finrank ℝ E) (x : M) :
    have : ContMDiffCovariantDerivative (projectiveChange cov (mvfderiv I φ)) ∞ :=
      contMDiffCovariantDerivative_projectiveChange cov fun X hX ↦ hφ.mvfderiv hX (by simp)
    projectiveWeylTensor (projectiveChange cov (mvfderiv I φ)) x =
      projectiveWeylTensor cov x := by
  let _ : ContMDiffCovariantDerivative (projectiveChange cov (mvfderiv I φ)) ∞ :=
    contMDiffCovariantDerivative_projectiveChange cov fun X hX ↦ hφ.mvfderiv hX (by simp)
  exact projectiveWeylTensor_projectiveChange cov ht hdim x

end ProjectiveInvariance

/-! ### 4. Three-dimensional non-vanishing theorem -/

section DimThreeNonvanishing

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def tangentProj3D (i : Fin 3) (x : E3) : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp (NormedSpace.fromTangentSpace x).toContinuousLinearMap

private def tangentBasisVec3D (i : Fin 3) (x : E3) : TangentSpace 𝓘(ℝ, E3) x :=
  (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single i (1 : ℝ))

private def nilpotentSymmForm3D (x : E3) :
    TangentSpace 𝓘(ℝ, E3) x →L[ℝ] TangentSpace 𝓘(ℝ, E3) x →L[ℝ] TangentSpace 𝓘(ℝ, E3) x :=
  (tangentProj3D 0 x).smulRight ((tangentProj3D 0 x).smulRight (tangentBasisVec3D 1 x)) +
    (tangentProj3D 1 x).smulRight ((tangentProj3D 1 x).smulRight (tangentBasisVec3D 2 x))

private lemma nilpotentSymmForm3D_apply (x : E3) (v w : TangentSpace 𝓘(ℝ, E3) x) :
    nilpotentSymmForm3D x v w =
      ((NormedSpace.fromTangentSpace x v).ofLp 0 *
          (NormedSpace.fromTangentSpace x w).ofLp 0) • tangentBasisVec3D 1 x +
        ((NormedSpace.fromTangentSpace x v).ofLp 1 *
          (NormedSpace.fromTangentSpace x w).ofLp 1) • tangentBasisVec3D 2 x := by
  simp only [nilpotentSymmForm3D, tangentProj3D, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, smul_smul]
  rfl

private lemma nilpotentSymmForm3D_comm (x : E3) (v w : TangentSpace 𝓘(ℝ, E3) x) :
    nilpotentSymmForm3D x v w = nilpotentSymmForm3D x w v := by
  rw [nilpotentSymmForm3D_apply, nilpotentSymmForm3D_apply,
    mul_comm ((NormedSpace.fromTangentSpace x v).ofLp 0),
    mul_comm ((NormedSpace.fromTangentSpace x v).ofLp 1)]

/-- Explicit smooth torsion-free affine connection on `EuclideanSpace ℝ (Fin 3)` defined by adding
the constant symmetric bilinear form `(y, x) ↦ (y₀ x₀) e₁ + (y₁ x₁) e₂` to the flat Euclidean
Levi-Civita connection. -/
def nonflatProjectiveConnection3D :
    CovariantDerivative 𝓘(ℝ, E3) E3 (TangentSpace 𝓘(ℝ, E3) : E3 → Type _) :=
  (leviCivitaConnection 𝓘(ℝ, E3) E3).addOneForm nilpotentSymmForm3D

/-- `nonflatProjectiveConnection3D` is a `C^∞` connection on `EuclideanSpace ℝ (Fin 3)`. -/
instance instContMDiffCovariantDerivativeNonflatProjectiveConnection3D :
    ContMDiffCovariantDerivative nonflatProjectiveConnection3D ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    have hσ' : ContDiff ℝ ∞ σ :=
      contMDiff_vectorSpace_iff_contDiff.mp (hσ.of_le le_self_add)
    refine (TauCeti.Manifold.contMDiff_hom_iff _).mpr fun X hX ↦ ?_
    have hX' : ContDiff ℝ ∞ X := contMDiff_vectorSpace_iff_contDiff.mp hX
    have hcov := (leviCivitaConnection 𝓘(ℝ, E3) E3).contMDiff_apply hX hσ
    let Bsec : Π x : E3, TangentSpace 𝓘(ℝ, E3) x := fun x ↦ nilpotentSymmForm3D x (σ x) (X x)
    have hB : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent ∞ (T% Bsec) := by
      rw [contMDiff_vectorSpace_iff_contDiff]
      have hBeq : (Bsec : E3 → E3) = fun x : E3 ↦
          ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) (σ x) *
              (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) (X x)) • EuclideanSpace.single 1 (1 : ℝ) +
            ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) (σ x) *
              (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) (X x)) • EuclideanSpace.single 2 (1 : ℝ) := by
        funext x
        exact nilpotentSymmForm3D_apply x (σ x) (X x)
      rw [hBeq]
      have hp0σ := (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.comp hσ'
      have hp0X := (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.comp hX'
      have hp1σ := (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp hσ'
      have hp1X := (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp hX'
      exact ((hp0σ.mul hp0X).smul contDiff_const).add ((hp1σ.mul hp1X).smul contDiff_const)
    exact (hcov.add_section hB).congr fun _ ↦ rfl

/-- `nonflatProjectiveConnection3D` is torsion-free. -/
theorem isTorsionFree_nonflatProjectiveConnection3D :
    nonflatProjectiveConnection3D.IsTorsionFree := by
  refine isTorsionFree_addOneForm ?_ nilpotentSymmForm3D_comm
  exact ((leviCivitaConnection 𝓘(ℝ, E3) E3).isTorsionFree_iff_torsion_eq_zero).mpr
    (torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E3))

private lemma curvatureTensor_nonflatProjectiveConnection3D_apply (x : E3)
    (u v w : TangentSpace 𝓘(ℝ, E3) x) :
    nonflatProjectiveConnection3D.curvatureTensor x u v w =
      ((NormedSpace.fromTangentSpace x w).ofLp 0 *
          ((NormedSpace.fromTangentSpace x u).ofLp 1 *
              (NormedSpace.fromTangentSpace x v).ofLp 0 -
            (NormedSpace.fromTangentSpace x v).ofLp 1 *
              (NormedSpace.fromTangentSpace x u).ofLp 0)) •
        tangentBasisVec3D 2 x := by
  let u' : E3 := NormedSpace.fromTangentSpace x u
  let v' : E3 := NormedSpace.fromTangentSpace x v
  let w' : E3 := NormedSpace.fromTangentSpace x w
  let C (a : E3) : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun y ↦
    (NormedSpace.fromTangentSpace y).symm a
  have hC (a : E3) : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3).tangent ∞ (T% (C a)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have happly (a b : E3) (y : E3) :
      nonflatProjectiveConnection3D (C b) y (C a y) =
        C ((b.ofLp 0 * a.ofLp 0) • EuclideanSpace.single 1 (1 : ℝ) +
          (b.ofLp 1 * a.ofLp 1) • EuclideanSpace.single 2 (1 : ℝ)) y := by
    rw [nonflatProjectiveConnection3D, addOneForm_apply, add_apply]
    have h0 : leviCivitaConnection 𝓘(ℝ, E3) E3 (C b) y (C a y) = 0 := by
      change leviCivitaConnection 𝓘(ℝ, E3) E3 (fun _ : E3 ↦ b) y a = 0
      rw [TauCeti.Manifold.leviCivitaConnection_const_model_space]
      rfl
    rw [h0, zero_add, nilpotentSymmForm3D_apply]
    simp [C, tangentBasisVec3D]
  have hcurv := nonflatProjectiveConnection3D.curvatureTensor_apply x (hC u') (hC v') (hC w')
  have hu : C u' x = u := ContinuousLinearEquiv.symm_apply_apply _ u
  have hv : C v' x = v := ContinuousLinearEquiv.symm_apply_apply _ v
  have hw : C w' x = w := ContinuousLinearEquiv.symm_apply_apply _ w
  rw [← hu, ← hv, ← hw, hcurv, curvatureOperator_apply]
  rw [funext (happly v' w'), funext (happly u' w'),
    happly u' _ x, happly v' _ x]
  have hbr : mlieBracket 𝓘(ℝ, E3) (C u') (C v') x = 0 :=
    VectorField.mlieBracket_const_model_space u' v' x
  rw [hbr, map_zero, sub_zero]
  apply (NormedSpace.fromTangentSpace x).injective
  simp only [map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply, C, tangentBasisVec3D]
  ext i
  (fin_cases i <;> simp); ring

/-- `nonflatProjectiveConnection3D` is Ricci-flat at every point of `EuclideanSpace ℝ (Fin 3)`. -/
theorem ricciTensor_nonflatProjectiveConnection3D (x : E3) :
    nonflatProjectiveConnection3D.ricciTensor x = 0 := by
  ext v w
  let b : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) x) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
      (NormedSpace.fromTangentSpace x).symm.toLinearEquiv
  rw [nonflatProjectiveConnection3D.ricciTensor_eq_sum x b v w]
  have hterm (i : Fin 3) :
      b.repr (nonflatProjectiveConnection3D.curvatureTensor x (b i) v w) i = 0 := by
    rw [curvatureTensor_nonflatProjectiveConnection3D_apply]
    fin_cases i <;>
      simp [b, tangentBasisVec3D, EuclideanSpace.basisFun_apply]
  simp [hterm]

/-- **Three-dimensional non-vanishing of the projective Weyl curvature tensor.** Unlike the
Riemannian conformal Weyl tensor (which vanishes identically in dimension `3`), there exists a
smooth torsion-free (and Ricci-flat) connection on `EuclideanSpace ℝ (Fin 3)` whose projective Weyl
curvature tensor is non-zero. -/
theorem exists_isTorsionFree_projectiveWeylTensor_ne_zero_dim_three :
    ∃ (cov : CovariantDerivative 𝓘(ℝ, E3) E3 (TangentSpace 𝓘(ℝ, E3) : E3 → Type _))
      (_ : ContMDiffCovariantDerivative cov ∞)
      (x : E3)
      (u v w : TangentSpace 𝓘(ℝ, E3) x),
      cov.IsTorsionFree ∧ projectiveWeylTensor cov x u v w ≠ 0 := by
  let x₀ : E3 := 0
  let e₀ : TangentSpace 𝓘(ℝ, E3) x₀ := tangentBasisVec3D 0 x₀
  let e₁ : TangentSpace 𝓘(ℝ, E3) x₀ := tangentBasisVec3D 1 x₀
  refine ⟨nonflatProjectiveConnection3D, inferInstance, x₀, e₁, e₀, e₀,
    isTorsionFree_nonflatProjectiveConnection3D, ?_⟩
  rw [projectiveWeylTensor_apply, curvatureTensor_nonflatProjectiveConnection3D_apply]
  simp only [projectiveSchouten_apply, ricciTensor_nonflatProjectiveConnection3D,
    LinearMap.zero_apply, mul_zero, add_zero, sub_self, zero_smul, sub_zero]
  intro h
  have h2 := congrArg (fun z ↦ (NormedSpace.fromTangentSpace x₀ z).ofLp 2) h
  simp [e₀, e₁, tangentBasisVec3D] at h2

end DimThreeNonvanishing

end PaperLib.CovariantDerivative
