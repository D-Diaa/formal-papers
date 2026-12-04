module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Induced
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The Open Probability Simplex and Its Fisher–Rao Riemannian Geometry

This module constructs the open probability simplex `PaperLib.InformationTheory.PositiveSimplex X`
over a nonempty finite sample space `X` as a real analytic manifold modeled on the zero-sum tangent
subspace `PaperLib.InformationTheory.SimplexTangent X`, equips it with the Fisher–Rao Riemannian
metric via the square-root embedding into `EuclideanSpace ℝ X`, and develops intrinsic Riemannian
submanifold gradients for embedded statistical models.

## Main definitions

* `PaperLib.InformationTheory.SimplexTangent`: the linear subspace `{ A : X → ℝ | ∑ x, A x = 0 }`.
* `PaperLib.InformationTheory.simplexModel`: the model with corners `𝓘(ℝ, SimplexTangent X)`.
* `PaperLib.InformationTheory.positiveSimplexOpens`, `PaperLib.InformationTheory.PositiveSimplex`:
  the open probability simplex as an open submanifold of `SimplexTangent X` centered at the uniform
  distribution `PaperLib.InformationTheory.PositiveSimplex.uniform`.
* `PaperLib.InformationTheory.PositiveSimplex.sqrtEmbedding`: the smooth embedding
  `p ↦ (2 √(p x))_{x ∈ X}` into `EuclideanSpace ℝ X`.
* `PaperLib.InformationTheory.PositiveSimplex.fisherRaoMetric`: the induced analytic Fisher–Rao
  Riemannian metric `⟪A, B⟫_p = ∑ x, A x * B x / p x`.
* `PaperLib.InformationTheory.PositiveSimplex.IsNonsingularAt`,
  `PaperLib.InformationTheory.PositiveSimplex.modelTangent`,
  `PaperLib.InformationTheory.PositiveSimplex.modelProj`,
  `PaperLib.InformationTheory.PositiveSimplex.HasModelGradientAt`,
  `PaperLib.InformationTheory.PositiveSimplex.DifferentiableAtModel`,
  `PaperLib.InformationTheory.PositiveSimplex.modelGradient`: intrinsic tangent spaces, orthogonal
  projections, and submanifold Fisher–Rao gradients on locally embedded statistical models.

## Main results

* `PaperLib.InformationTheory.PositiveSimplex.inner_def`,
  `PaperLib.InformationTheory.PositiveSimplex.norm_sq_def`: closed-form Fisher–Rao inner product
  and squared norm formulas.
* `PaperLib.InformationTheory.PositiveSimplex.HasModelGradientAt.unique`,
  `PaperLib.InformationTheory.PositiveSimplex.modelGradient_restrict_eq_modelProj`,
  `PositiveSimplex.exists_ambient_mdifferentiableAt_eq_of_differentiableAtModel`,
  `PaperLib.InformationTheory.PositiveSimplex.modelGradient_univ`,
  `PaperLib.InformationTheory.PositiveSimplex.isNonsingularAt_of_smoothParam`: well-definedness,
  orthogonal-projection law, ambient extension, full-simplex specialization, and smooth-chart
  nonsingularity criterion for embedded statistical models.

## References

* S. Amari and H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs, vol. 191, American Mathematical Society, 2007 (DOI: 10.1090/mmono/191).
* S. Amari, *Information Geometry and Its Applications*, Applied Mathematical Sciences, vol. 194,
  Springer, 2016 (DOI: 10.1007/978-4-431-55978-8).
* N. Ay, J. Jost, H. V. Lê, and L. J. Schwachhöfer, *Information Geometry*, Ergebnisse der
  Mathematik und ihrer Grenzgebiete, vol. 64, Springer, 2017 (DOI: 10.1007/978-3-319-56478-4).
* C. R. Rao, *Information and the accuracy attainable in the estimation of statistical parameters*,
  Bull. Calcutta Math. Soc. 37 (1945), 81–91; reprinted in *Breakthroughs in Statistics*, Springer,
  1992 (DOI: 10.1007/978-1-4612-0919-5_16).
* M. Bauer, M. Bruveris, and P. W. Michor, *Uniqueness of the Fisher–Rao metric on the space of
  smooth densities*, Bull. London Math. Soc. 48 (2016), 499–506 (DOI: 10.1112/blms/bdw020).
-/

public section

open Bundle Function Manifold Set TopologicalSpace
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace PaperLib.InformationTheory

/-! ### Tangent model space -/

section TangentModel

/-- The tangent model space of the probability simplex over `X`: real-valued functions on `X`
whose entries sum to zero. -/
@[expose] def SimplexTangent (X : Type*) [Fintype X] : Submodule ℝ (X → ℝ) where
  carrier := { A : X → ℝ | ∑ x : X, A x = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at ha ⊢
    rw [ha, mul_zero]

/-- Characterization of the carrier of `SimplexTangent X`. -/
theorem simplexTangent_def (X : Type*) [Fintype X] :
    (SimplexTangent X : Set (X → ℝ)) = { A : X → ℝ | ∑ x : X, A x = 0 } :=
  rfl

@[simp, grind =]
theorem mem_simplexTangent_iff {X : Type*} [Fintype X] {A : X → ℝ} :
    A ∈ SimplexTangent X ↔ ∑ x : X, A x = 0 :=
  Iff.rfl

@[ext]
theorem simplexTangent_ext {X : Type*} [Fintype X] {A B : SimplexTangent X}
    (h : ∀ x : X, A.1 x = B.1 x) : A = B :=
  Subtype.ext (funext h)

/-- The model with corners on the zero-sum tangent space `SimplexTangent X`. -/
abbrev simplexModel (X : Type*) [Fintype X] := 𝓘(ℝ, SimplexTangent X)

/-- Construct an element of `SimplexTangent X` from a function whose entries sum to zero. -/
@[expose] def simplexTangentMk {X : Type*} [Fintype X] (f : X → ℝ) (hf : ∑ x : X, f x = 0) :
    SimplexTangent X :=
  ⟨f, hf⟩

@[simp]
theorem coe_simplexTangentMk {X : Type*} [Fintype X] (f : X → ℝ) (hf : ∑ x : X, f x = 0) :
    (simplexTangentMk f hf : X → ℝ) = f :=
  rfl

end TangentModel

/-! ### Open probability simplex -/

section OpenSimplex

/-- The open subset of `SimplexTangent X` corresponding to strictly positive probability
distributions via `v ↦ (|X|⁻¹ + v x)_{x ∈ X}`. -/
@[expose] def positiveSimplexOpens (X : Type*) [Fintype X] [Nonempty X] :
    TopologicalSpace.Opens (SimplexTangent X) where
  carrier := { v : SimplexTangent X | Nonempty X ∧ ∀ x : X, 0 < (Fintype.card X : ℝ)⁻¹ + v.1 x }
  is_open' := by
    have heq : { v : SimplexTangent X |
        Nonempty X ∧ ∀ x : X, 0 < (Fintype.card X : ℝ)⁻¹ + v.1 x } =
        ⋂ x : X, { v : SimplexTangent X | 0 < (Fintype.card X : ℝ)⁻¹ + v.1 x } := by
      ext v
      simp [‹Nonempty X›]
    rw [heq]
    refine isOpen_iInter_of_finite fun x ↦ isOpen_lt continuous_const ?_
    exact continuous_const.add ((continuous_apply x).comp continuous_subtype_val)

@[simp]
theorem mem_positiveSimplexOpens {X : Type*} [Fintype X] [hX : Nonempty X]
    {v : SimplexTangent X} :
    v ∈ positiveSimplexOpens X ↔ ∀ x : X, 0 < (Fintype.card X : ℝ)⁻¹ + v.1 x :=
  and_iff_right hX

/-- The open probability simplex of strictly positive probability distributions on a nonempty
finite sample space `X`, modeled as an open submanifold of `SimplexTangent X`. -/
@[expose] def PositiveSimplex (X : Type*) [Fintype X] [Nonempty X] : Type _ :=
  positiveSimplexOpens X

namespace PositiveSimplex

section Basic

variable {X : Type*} [Fintype X] [Nonempty X]

instance : TopologicalSpace (PositiveSimplex X) :=
  inferInstanceAs (TopologicalSpace (positiveSimplexOpens X))

instance : ChartedSpace (SimplexTangent X) (PositiveSimplex X) :=
  inferInstanceAs (ChartedSpace (SimplexTangent X) (positiveSimplexOpens X))

instance : T2Space (PositiveSimplex X) :=
  inferInstanceAs (T2Space (positiveSimplexOpens X))

instance : T3Space (PositiveSimplex X) :=
  inferInstanceAs (T3Space (positiveSimplexOpens X))

instance : SecondCountableTopology (PositiveSimplex X) :=
  inferInstanceAs (SecondCountableTopology (positiveSimplexOpens X))

instance : IsManifold (simplexModel X) ω (PositiveSimplex X) :=
  inferInstanceAs (IsManifold (simplexModel X) ω (positiveSimplexOpens X))

instance : IsManifold (simplexModel X) 1 (PositiveSimplex X) :=
  IsManifold.of_le le_top

instance : ContractibleSpace (PositiveSimplex X) := by
  have hconv : Convex ℝ (positiveSimplexOpens X : Set (SimplexTangent X)) := by
    intro v hv w hw a b ha hb hab
    refine ⟨‹Nonempty X›, fun x ↦ ?_⟩
    change 0 < (Fintype.card X : ℝ)⁻¹ + (a * v.1 x + b * w.1 x)
    have hvx : 0 < (Fintype.card X : ℝ)⁻¹ + v.1 x := hv.2 x
    have hwx : 0 < (Fintype.card X : ℝ)⁻¹ + w.1 x := hw.2 x
    have hcomb : 0 < a * ((Fintype.card X : ℝ)⁻¹ + v.1 x) +
        b * ((Fintype.card X : ℝ)⁻¹ + w.1 x) := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab
        rw [hab, zero_mul, zero_add, one_mul]
        exact hwx
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hvx) (mul_nonneg hb hwx.le)
    have hid : (Fintype.card X : ℝ)⁻¹ + (a * v.1 x + b * w.1 x) =
        a * ((Fintype.card X : ℝ)⁻¹ + v.1 x) + b * ((Fintype.card X : ℝ)⁻¹ + w.1 x) := by
      calc (Fintype.card X : ℝ)⁻¹ + (a * v.1 x + b * w.1 x)
          = (a + b) * (Fintype.card X : ℝ)⁻¹ + (a * v.1 x + b * w.1 x) := by
              rw [hab, one_mul]
        _ = a * ((Fintype.card X : ℝ)⁻¹ + v.1 x) + b * ((Fintype.card X : ℝ)⁻¹ + w.1 x) := by
              ring
    rw [hid]
    exact hcomb
  have h0 : (0 : SimplexTangent X) ∈ positiveSimplexOpens X :=
    ⟨‹Nonempty X›, fun x ↦ by simp [inv_pos, Nat.cast_pos, Fintype.card_pos]⟩
  let _ : ContractibleSpace (positiveSimplexOpens X) := hconv.contractibleSpace ⟨0, h0⟩
  exact inferInstanceAs (ContractibleSpace (positiveSimplexOpens X))

/-- The underlying point of `SimplexTangent X` representing `p : PositiveSimplex X`. -/
private def val (p : PositiveSimplex X) : SimplexTangent X :=
  (show positiveSimplexOpens X from p).1

/-- The probability assigned to `x : X` by `p : PositiveSimplex X`. -/
@[expose] def prob (p : PositiveSimplex X) (x : X) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ + (show positiveSimplexOpens X from p).1.1 x

instance : CoeFun (PositiveSimplex X) (fun _ ↦ X → ℝ) := ⟨prob⟩

/-- Every coordinate of `p : PositiveSimplex X` is strictly positive. -/
theorem pos (p : PositiveSimplex X) (x : X) : 0 < p x :=
  (show positiveSimplexOpens X from p).2.2 x

/-- The probabilities of `p : PositiveSimplex X` sum to `1`. -/
theorem sum_eq_one (p : PositiveSimplex X) : ∑ x : X, p x = 1 := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [prob, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : ∑ x : X, (show positiveSimplexOpens X from p).1.1 x = 0 :=
    (show positiveSimplexOpens X from p).1.2
  rw [hsum, add_zero, mul_inv_cancel₀ hcard]

/-- Construct a point of `PositiveSimplex X` from a strictly positive function summing to `1`. -/
@[expose] def mk (f : X → ℝ) (hpos : ∀ x : X, 0 < f x) (hsum : ∑ x : X, f x = 1) :
    PositiveSimplex X :=
  (⟨⟨fun x ↦ f x - (Fintype.card X : ℝ)⁻¹, by
    have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [mem_simplexTangent_iff, Finset.sum_sub_distrib, hsum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard, sub_self]⟩,
    ⟨‹Nonempty X›, fun x ↦ by simp [hpos x]⟩⟩ : positiveSimplexOpens X)

@[simp]
theorem coe_mk (f : X → ℝ) (hpos : ∀ x : X, 0 < f x) (hsum : ∑ x : X, f x = 1) :
    (mk f hpos hsum : X → ℝ) = f := by
  ext x
  simp [mk, prob]

@[ext]
theorem ext {p q : PositiveSimplex X} (h : ∀ x : X, p x = q x) : p = q := by
  refine Subtype.ext (simplexTangent_ext fun x ↦ ?_)
  have hx := h x
  simp only [prob, add_right_inj] at hx
  exact hx

variable (X) in
/-- The uniform distribution on `X` as a point of `PositiveSimplex X`. -/
@[expose] def uniform : PositiveSimplex X :=
  mk (fun _ ↦ (Fintype.card X : ℝ)⁻¹)
    (fun _ ↦ inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
    (by simp)

@[simp]
theorem coe_uniform : (uniform X : X → ℝ) = fun _ ↦ (Fintype.card X : ℝ)⁻¹ := by
  ext x
  simp [uniform]

instance : Inhabited (PositiveSimplex X) := ⟨uniform X⟩

/-- Convert `p : PositiveSimplex X` into a probability mass function `PMF X`. -/
@[expose] def toPMF (p : PositiveSimplex X) : PMF X :=
  ⟨fun x ↦ ENNReal.ofReal (p x), by
    convert hasSum_fintype (fun x ↦ ENNReal.ofReal (p x))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (p.pos x).le), p.sum_eq_one,
      ENNReal.ofReal_one]⟩

@[simp]
theorem toPMF_apply (p : PositiveSimplex X) (x : X) : p.toPMF x = ENNReal.ofReal (p x) :=
  rfl

/-- Convert `p : PositiveSimplex X` into a probability measure on `X`. -/
@[expose] def toMeasure [MeasurableSpace X] (p : PositiveSimplex X) : MeasureTheory.Measure X :=
  p.toPMF.toMeasure

end Basic

/-! ### Smoothness and derivatives of coordinate maps -/

section Coordinates

private def coordEval {X : Type*} [Fintype X] (x : X) : SimplexTangent X →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) x).comp (SimplexTangent X).subtypeL

@[simp]
private theorem coordEval_apply {X : Type*} [Fintype X] (x : X) (v : SimplexTangent X) :
    coordEval x v = v.1 x :=
  rfl

variable {X : Type*} [Fintype X] [Nonempty X]

private theorem contMDiff_val :
    ContMDiff (simplexModel X) (simplexModel X) ω (val : PositiveSimplex X → SimplexTangent X) :=
  contMDiff_subtype_val (U := positiveSimplexOpens X)

private theorem mfderiv_val_apply (p : PositiveSimplex X) (A : TangentSpace (simplexModel X) p) :
    (mfderiv (simplexModel X) (simplexModel X) val p A).1 = A.1 := by
  have h : mvfderiv (simplexModel X) val p A = A :=
    TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt Filter.EventuallyEq.rfl A
  rw [mvfderiv_apply_eq_mfderiv_apply] at h
  exact congrArg Subtype.val h

private theorem contMDiff_val_comp_iff
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {n : ℕ∞ω} {f : M → PositiveSimplex X} :
    ContMDiff I (simplexModel X) n (val ∘ f) ↔ ContMDiff I (simplexModel X) n f :=
  TauCeti.ContMDiff.subtypeVal_comp_iff (positiveSimplexOpens X)
    (f : M → positiveSimplexOpens X)

/-- Each coordinate evaluation `p ↦ p x` on `PositiveSimplex X` is real analytic. -/
theorem contMDiff_apply (x : X) :
    ContMDiff (simplexModel X) 𝓘(ℝ) ω (fun p : PositiveSimplex X ↦ p x) := by
  have hlin : ContMDiff (simplexModel X) 𝓘(ℝ) ω
      (fun v : SimplexTangent X ↦ (Fintype.card X : ℝ)⁻¹ + coordEval x v) :=
    (contDiff_const.add (coordEval x).contDiff).contMDiff
  exact hlin.comp contMDiff_val

/-- The differential of the coordinate map `p ↦ p x` at `p` evaluates a tangent vector at `x`. -/
theorem mfderiv_apply (p : PositiveSimplex X) (x : X) (A : TangentSpace (simplexModel X) p) :
    mfderiv (simplexModel X) 𝓘(ℝ) (fun q : PositiveSimplex X ↦ q x) p A = A.1 x := by
  let g : SimplexTangent X → ℝ := fun v ↦ (Fintype.card X : ℝ)⁻¹ + coordEval x v
  have hg : HasFDerivAt g (coordEval x) (val p) := by
    simpa [g, Pi.add_def] using (hasFDerivAt_const ((Fintype.card X : ℝ)⁻¹) (val p)).add
      (coordEval x).hasFDerivAt
  change (mfderiv (simplexModel X) 𝓘(ℝ) (g ∘ val) p) A = A.1 x
  rw [_root_.mfderiv_comp_apply p hg.differentiableAt.mdifferentiableAt
    (contMDiff_val.mdifferentiableAt (by simp)) A, hg.hasMFDerivAt.mfderiv]
  exact congrArg (fun f : X → ℝ ↦ f x) (mfderiv_val_apply p A)

/-- A map into `PositiveSimplex X` is `C^n` if and only if each coordinate function is `C^n`. -/
theorem contMDiff_iff_forall_apply
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {n : ℕ∞ω} {f : M → PositiveSimplex X} :
    ContMDiff I (simplexModel X) n f ↔ ∀ x : X, ContMDiff I 𝓘(ℝ) n (fun m ↦ f m x) := by
  refine ⟨fun hf x ↦ ((contMDiff_apply x).of_le le_top).comp hf, fun hf ↦ ?_⟩
  rw [← contMDiff_val_comp_iff]
  obtain ⟨N, hN⟩ := (SimplexTangent X).exists_isCompl
  let proj : (X → ℝ) →L[ℝ] SimplexTangent X :=
    ((SimplexTangent X).projectionOnto N hN).toContinuousLinearMap
  have hproj : ∀ v : SimplexTangent X, proj v.1 = v :=
    (SimplexTangent X).projectionOnto_apply_left hN
  have hg : ContMDiff I 𝓘(ℝ, X → ℝ) n (fun m ↦ (val (f m)).1) := by
    rw [contMDiff_pi_module_iff]
    intro x
    have hsub : (fun m ↦ (val (f m)).1 x) = fun m ↦ f m x - (Fintype.card X : ℝ)⁻¹ := by
      ext m
      simp [val, prob]
    rw [hsub]
    exact (hf x).sub contMDiff_const
  have hcomp : val ∘ f = proj ∘ (fun m ↦ (val (f m)).1) := by
    ext m x
    simp [hproj]
  rw [hcomp]
  exact proj.contDiff.contMDiff.comp hg

/-- The differential of a differentiable map `f : M → PositiveSimplex X` acts componentwise on
coordinates. -/
theorem mfderiv_comp_apply
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {f : M → PositiveSimplex X} {m : M} (hf : MDifferentiableAt I (simplexModel X) f m)
    (v : TangentSpace I m) (x : X) :
    (mfderiv I (simplexModel X) f m v).1 x = mfderiv I 𝓘(ℝ) (fun m' ↦ f m' x) m v := by
  have hcomp : (fun m' ↦ f m' x) = (fun q : PositiveSimplex X ↦ q x) ∘ f := rfl
  rw [hcomp, mfderiv_comp m ((contMDiff_apply x).mdifferentiableAt (by simp)) hf,
    ContinuousLinearMap.comp_apply, mfderiv_apply]

end Coordinates

/-! ### Fisher–Rao Riemannian metric -/

section FisherRaoMetric

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The square-root embedding `p ↦ (2 √(p x))_{x ∈ X}` from `PositiveSimplex X` into
`EuclideanSpace ℝ X`. -/
@[expose] def sqrtEmbedding (p : PositiveSimplex X) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 (fun x : X ↦ 2 * Real.sqrt (p x))

private theorem contMDiff_sqrtFun :
    ContMDiff (simplexModel X) 𝓘(ℝ, X → ℝ) ω
      (fun q : PositiveSimplex X ↦ fun x : X ↦ 2 * Real.sqrt (q x)) := by
  rw [contMDiff_pi_module_iff]
  intro x q
  have hsqrt : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ω (fun t : ℝ ↦ 2 * Real.sqrt t) (q x) :=
    (contDiffAt_const.mul (Real.contDiffAt_sqrt (q.pos x).ne')).contMDiffAt
  exact ContMDiffAt.comp (g := fun t : ℝ ↦ 2 * Real.sqrt t)
    (f := fun p : PositiveSimplex X ↦ p x) q hsqrt (contMDiff_apply x q)

/-- The square-root embedding is real analytic. -/
theorem contMDiff_sqrtEmbedding :
    ContMDiff (simplexModel X) 𝓘(ℝ, EuclideanSpace ℝ X) ω (sqrtEmbedding (X := X)) := by
  let e : (X → ℝ) →L[ℝ] EuclideanSpace ℝ X :=
    ((WithLp.linearEquiv 2 ℝ (X → ℝ)).symm :
      (X → ℝ) →ₗ[ℝ] EuclideanSpace ℝ X).toContinuousLinearMap
  exact e.contDiff.contMDiff.comp contMDiff_sqrtFun

/-- The differential of `sqrtEmbedding` at `p` sends `A` to `(A x / √(p x))_{x ∈ X}`. -/
theorem mfderiv_sqrtEmbedding_apply (p : PositiveSimplex X)
    (A : TangentSpace (simplexModel X) p) :
    mfderiv (simplexModel X) 𝓘(ℝ, EuclideanSpace ℝ X) sqrtEmbedding p A =
      WithLp.toLp 2 (fun x : X ↦ A.1 x / Real.sqrt (p x)) := by
  let e : (X → ℝ) →L[ℝ] EuclideanSpace ℝ X :=
    ((WithLp.linearEquiv 2 ℝ (X → ℝ)).symm :
      (X → ℝ) →ₗ[ℝ] EuclideanSpace ℝ X).toContinuousLinearMap
  let g : PositiveSimplex X → (X → ℝ) := fun q x ↦ 2 * Real.sqrt (q x)
  have hg_coord : ∀ x : X, HasMFDerivAt (simplexModel X) 𝓘(ℝ)
      (fun q : PositiveSimplex X ↦ g q x) p
      ((Real.sqrt (p x))⁻¹ •
        mfderiv (simplexModel X) 𝓘(ℝ) (fun q : PositiveSimplex X ↦ q x) p) := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt t) (Real.sqrt (p x))⁻¹ (p x) := by
      have hraw := (Real.hasDerivAt_sqrt (p.pos x).ne').const_mul 2
      have hcoef : 2 * (1 / (2 * Real.sqrt (p x))) = (Real.sqrt (p x))⁻¹ := by
        field_simp
      rwa [hcoef] at hraw
    have h2 : HasMFDerivAt (simplexModel X) 𝓘(ℝ) (fun q : PositiveSimplex X ↦ q x) p
        (mfderiv (simplexModel X) 𝓘(ℝ) (fun q : PositiveSimplex X ↦ q x) p) :=
      ((contMDiff_apply x).mdifferentiableAt (by simp)).hasMFDerivAt
    refine (h1.hasFDerivAt.hasMFDerivAt.comp p h2).congr_mfderiv ?_
    ext v
    let w : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (p x)
      (mfderiv (simplexModel X) 𝓘(ℝ) (fun q : PositiveSimplex X ↦ q x) p v)
    change (ContinuousLinearMap.toSpanSingleton ℝ (Real.sqrt (p x))⁻¹) w =
      (Real.sqrt (p x))⁻¹ • w
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hg_md : MDifferentiableAt (simplexModel X) 𝓘(ℝ, X → ℝ) g p :=
    contMDiff_sqrtFun.mdifferentiableAt (by simp)
  have hsqrt_eq : sqrtEmbedding = e ∘ g := rfl
  rw [hsqrt_eq, mfderiv_comp p e.differentiableAt.mdifferentiableAt hg_md,
    ContinuousLinearMap.comp_apply, e.mfderiv_eq]
  change WithLp.toLp 2 (fun x : X ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) x
      (mfderiv (simplexModel X) 𝓘(ℝ, X → ℝ) g p A)) =
    WithLp.toLp 2 (fun x : X ↦ A.1 x / Real.sqrt (p x))
  refine congrArg (WithLp.toLp 2) (funext fun x ↦ ?_)
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) x).hasMFDerivAt.comp p
    hg_md.hasMFDerivAt
  have huniq := hasMFDerivAt_unique hproj (hg_coord x)
  have happ := DFunLike.congr_fun huniq A
  let rhs : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (p x)
    (mfderiv (simplexModel X) 𝓘(ℝ) (fun q : PositiveSimplex X ↦ q x) p A)
  change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) x)
      ((mfderiv (simplexModel X) 𝓘(ℝ, X → ℝ) g p) A) =
    (Real.sqrt (p x))⁻¹ * rhs at happ
  have hrhs : rhs = A.1 x := mfderiv_apply p x A
  rw [happ, hrhs, div_eq_inv_mul]

/-- The vector-valued differential of `sqrtEmbedding` is injective at every point. -/
theorem injective_mvfderiv_sqrtEmbedding (p : PositiveSimplex X) :
    Function.Injective (mvfderiv (simplexModel X) sqrtEmbedding p) := by
  rw [TauCeti.injective_mvfderiv_iff]
  intro A B hAB
  rw [mfderiv_sqrtEmbedding_apply, mfderiv_sqrtEmbedding_apply] at hAB
  have hfun : (fun x : X ↦ A.1 x / Real.sqrt (p x)) = fun x : X ↦ B.1 x / Real.sqrt (p x) :=
    congrArg WithLp.ofLp hAB
  refine Subtype.ext (funext fun x ↦ ?_)
  exact (div_left_inj₀ (Real.sqrt_ne_zero'.mpr (p.pos x))).1 (congrFun hfun x)

variable (X) in
/-- The analytic Fisher–Rao Riemannian metric on `PositiveSimplex X`, induced by `sqrtEmbedding`. -/
def fisherRaoMetric :
    Bundle.ContMDiffRiemannianMetric (simplexModel X) ω (SimplexTangent X)
      (fun p : PositiveSimplex X ↦ TangentSpace (simplexModel X) p) :=
  TauCeti.inducedRiemannianMetric sqrtEmbedding (contMDiff_sqrtEmbedding.of_le (by simp))
    injective_mvfderiv_sqrtEmbedding

instance : RiemannianBundle (fun p : PositiveSimplex X ↦ TangentSpace (simplexModel X) p) :=
  ⟨(fisherRaoMetric X).toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle (simplexModel X) ω (SimplexTangent X)
    (fun p : PositiveSimplex X ↦ TangentSpace (simplexModel X) p) :=
  Bundle.instIsContMDiffRiemannianBundle (fisherRaoMetric X)

instance : IsContinuousRiemannianBundle (SimplexTangent X)
    (fun p : PositiveSimplex X ↦ TangentSpace (simplexModel X) p) :=
  Bundle.instIsContinuousRiemannianBundle (fisherRaoMetric X).toContinuousRiemannianMetric

instance (p : PositiveSimplex X) : FiniteDimensional ℝ (TangentSpace (simplexModel X) p) :=
  inferInstanceAs (FiniteDimensional ℝ (SimplexTangent X))

/-- The Fisher–Rao inner product of tangent vectors `A, B` at `p` is `∑ x, A x * B x / p x`. -/
theorem inner_def (p : PositiveSimplex X) (A B : TangentSpace (simplexModel X) p) :
    inner ℝ A B = ∑ x : X, A.1 x * B.1 x / p x := by
  change (fisherRaoMetric X).inner p A B = _
  rw [fisherRaoMetric, TauCeti.inducedRiemannianMetric_inner,
    mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_sqrtEmbedding_apply, mfderiv_sqrtEmbedding_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  have hsqrt : Real.sqrt (p x) * Real.sqrt (p x) = p x := Real.mul_self_sqrt (p.pos x).le
  calc (B.1 x / Real.sqrt (p x)) * (A.1 x / Real.sqrt (p x))
      = (A.1 x * B.1 x) / (Real.sqrt (p x) * Real.sqrt (p x)) := by ring
    _ = A.1 x * B.1 x / p x := by rw [hsqrt]

/-- The squared Fisher–Rao norm of a tangent vector `A` at `p` is `∑ x, A x ^ 2 / p x`. -/
theorem norm_sq_def (p : PositiveSimplex X) (A : TangentSpace (simplexModel X) p) :
    ‖A‖ ^ 2 = ∑ x : X, A.1 x ^ 2 / p x := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sq]

end FisherRaoMetric

/-! ### Embedded submanifolds, tangent subspaces, and submanifold gradients -/

section SubmanifoldGradient

variable {X : Type*} [Fintype X] [Nonempty X]

/-- A subset `M ⊆ PositiveSimplex X` is nonsingular at `p` if `p ∈ M` and near `p`, `M` is a
`C^1` embedded submanifold of some dimension `d`. -/
@[expose] def IsNonsingularAt (M : Set (PositiveSimplex X)) (p : PositiveSimplex X) : Prop :=
  p ∈ M ∧ ∃ (d : ℕ) (U : TopologicalSpace.Opens (PositiveSimplex X)),
    p ∈ U ∧ Manifold.IsEmbeddedSubmanifold (simplexModel X) 1 d (M ∩ U)

/-- The intrinsic tangent subspace of `M ⊆ PositiveSimplex X` at `p`. -/
@[expose] def modelTangent (M : Set (PositiveSimplex X)) (p : PositiveSimplex X) :
    Submodule ℝ (TangentSpace (simplexModel X) p) :=
  Manifold.submanifoldTangentSubspace (simplexModel X) M p

/-- Orthogonal projection from `T_p(PositiveSimplex X)` onto `modelTangent M p` with respect to
the Fisher–Rao metric. -/
@[expose] def modelProj (M : Set (PositiveSimplex X)) (p : PositiveSimplex X) :
    TangentSpace (simplexModel X) p →L[ℝ] modelTangent M p :=
  (modelTangent M p).orthogonalProjectionOnto

/-- Intersecting with an open neighborhood does not change `modelTangent`. -/
theorem modelTangent_inter_isOpen (M : Set (PositiveSimplex X))
    (U : TopologicalSpace.Opens (PositiveSimplex X)) {p : PositiveSimplex X} (hpU : p ∈ U) :
    modelTangent (M ∩ U) p = modelTangent M p :=
  Manifold.submanifoldTangentSubspace_inter_isOpen U.isOpen hpU

/-- Nonsingularity is preserved under intersection with an open neighborhood of `p`. -/
theorem IsNonsingularAt.inter_isOpen {M : Set (PositiveSimplex X)} {p : PositiveSimplex X}
    (hM : IsNonsingularAt M p) (U : TopologicalSpace.Opens (PositiveSimplex X)) (hpU : p ∈ U) :
    IsNonsingularAt (M ∩ U) p := by
  obtain ⟨hpM, d, V, hpV, hZV⟩ := hM
  refine ⟨⟨hpM, hpU⟩, d, U ⊓ V, ⟨hpU, hpV⟩, ?_⟩
  have heq : ((M ∩ U) ∩ (U ⊓ V : TopologicalSpace.Opens (PositiveSimplex X)) :
      Set (PositiveSimplex X)) = (M ∩ V) ∩ U := by
    ext q
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe]
    tauto
  rw [heq]
  exact Manifold.isEmbeddedSubmanifold_inter_isOpen hZV U.isOpen

variable (X) in
/-- Pullback of the Fisher–Rao metric to a `C^1` smoothly embedded submanifold. -/
@[expose] def fisherRaoPullbackMetric
    {d : ℕ} {Z : Set (PositiveSimplex X)}
    [ChartedSpace (Fin d → ℝ) Z] [IsManifold 𝓘(ℝ, Fin d → ℝ) 1 Z]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1
      (Subtype.val : Z → PositiveSimplex X)) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℝ) 0 (Fin d → ℝ)
      (fun z : Z ↦ TangentSpace 𝓘(ℝ, Fin d → ℝ) z) :=
  ({ fisherRaoMetric X with
      contMDiff := (fisherRaoMetric X).contMDiff.of_le le_top } :
    Bundle.ContMDiffRiemannianMetric (simplexModel X) 0 (SimplexTangent X)
      (fun p : PositiveSimplex X ↦ TangentSpace (simplexModel X) p)).pullback
    Subtype.val (hEmb.contMDiff.of_le (by simp))
    (fun z ↦ hEmb.isImmersion.mfderiv_injective one_ne_zero z)

/-- `G ∈ T_p(PositiveSimplex X)` is the Fisher–Rao submanifold gradient of `f : M → ℝ` at `p` if
`M` is nonsingular at `p`, `G ∈ modelTangent M p`, and in some local `C^1` embedded-submanifold
chart around `p`, `f` is differentiable and `G` is the pushforward of its intrinsic Riemannian
gradient. -/
@[expose] def HasModelGradientAt (M : Set (PositiveSimplex X)) (f : M → ℝ) (p : PositiveSimplex X)
    (G : TangentSpace (simplexModel X) p) : Prop :=
  ∃ (hM : IsNonsingularAt M p), G ∈ modelTangent M p ∧
    ∃ (d : ℕ) (U : TopologicalSpace.Opens (PositiveSimplex X)) (hpU : p ∈ U)
      (hZU : Manifold.IsEmbeddedSubmanifold (simplexModel X) 1 d (M ∩ U)),
      let C := hZU.exists_inducedManifold_smoothEmbedding.choose
      let _ := C
      let _ := hZU.exists_inducedManifold_smoothEmbedding.choose_spec.1
      let gZ := fisherRaoPullbackMetric X
        hZU.exists_inducedManifold_smoothEmbedding.choose_spec.2
      let xW := TauCeti.WithMetric.toWithMetric gZ ⟨p, ⟨hM.1, hpU⟩⟩
      MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ)
        (fun z : TauCeti.WithMetric gZ ↦ f ⟨z.ofWithMetric.1, z.ofWithMetric.2.1⟩) xW ∧
      G = mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X)
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) xW
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
          (fun z : TauCeti.WithMetric gZ ↦ f ⟨z.ofWithMetric.1, z.ofWithMetric.2.1⟩) xW)

/-- `f : M → ℝ` is differentiable at `p` in the submanifold sense if it admits a Fisher–Rao
submanifold gradient at `p`. -/
@[expose] def DifferentiableAtModel (M : Set (PositiveSimplex X)) (f : M → ℝ)
    (p : PositiveSimplex X) : Prop :=
  ∃ G : TangentSpace (simplexModel X) p, HasModelGradientAt M f p G

/-- The Fisher–Rao submanifold gradient of `f : M → ℝ` at `p`, returning `0` if `f` is not
differentiable at `p`. -/
@[expose] def modelGradient (M : Set (PositiveSimplex X)) (f : M → ℝ)
    (p : PositiveSimplex X) : TangentSpace (simplexModel X) p :=
  let _ := Classical.propDecidable (DifferentiableAtModel M f p)
  if h : DifferentiableAtModel M f p then Classical.choose h else 0

/-- If `HasModelGradientAt M f p G`, then `DifferentiableAtModel M f p`. -/
theorem HasModelGradientAt.differentiableAtModel {M : Set (PositiveSimplex X)} {f : M → ℝ}
    {p : PositiveSimplex X} {G : TangentSpace (simplexModel X) p}
    (h : HasModelGradientAt M f p G) : DifferentiableAtModel M f p :=
  ⟨G, h⟩

section InternalHelpers

private theorem fisherRaoPullbackMetric_inner
    {M : Set (PositiveSimplex X)} {d : ℕ} {U : TopologicalSpace.Opens (PositiveSimplex X)}
    {C : ChartedSpace (Fin d → ℝ) ↥(M ∩ U)} [IsManifold 𝓘(ℝ, Fin d → ℝ) 1 ↥(M ∩ U)]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1
      (Subtype.val : ↥(M ∩ U) → PositiveSimplex X))
    (y : ↥(M ∩ U)) (v w : TangentSpace 𝓘(ℝ, Fin d → ℝ) y) :
    let _ := C
    (fisherRaoPullbackMetric X hEmb).inner y v w =
      inner ℝ
        (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) Subtype.val y v)
        (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) Subtype.val y w) := by
  dsimp only [fisherRaoPullbackMetric]
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner]
  rfl

private theorem isIsometricImmersion_of_witness
    {M : Set (PositiveSimplex X)}
    {d : ℕ} {U : TopologicalSpace.Opens (PositiveSimplex X)}
    {C : ChartedSpace (Fin d → ℝ) ↥(M ∩ U)} [IsManifold 𝓘(ℝ, Fin d → ℝ) 1 ↥(M ∩ U)]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1
      (Subtype.val : ↥(M ∩ U) → PositiveSimplex X)) :
    let _ := C
    let gZ := fisherRaoPullbackMetric X hEmb
    PaperLib.Geometry.Riemannian.IsIsometricImmersion 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1
      (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric gZ → PositiveSimplex X) := by
  rw [PaperLib.Geometry.Riemannian.isIsometricImmersion_iff_contMDiff_inner_mfderiv le_rfl]
  refine ⟨hEmb.contMDiff.comp TauCeti.WithMetric.contMDiff_ofWithMetric, fun z v w ↦ ?_⟩
  have hmd1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) (simplexModel X) Subtype.val z.ofWithMetric :=
    hEmb.contMDiff.mdifferentiableAt one_ne_zero
  have hmd2 : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
      TauCeti.WithMetric.ofWithMetric z :=
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric z).mdifferentiableAt
  rw [_root_.mfderiv_comp_apply z hmd1 hmd2 v, _root_.mfderiv_comp_apply z hmd1 hmd2 w,
    TauCeti.WithMetric.inner_def z v w, fisherRaoPullbackMetric_inner hEmb]

private theorem range_mfderiv_of_witness
    {M : Set (PositiveSimplex X)} {p : PositiveSimplex X} (hpM : p ∈ M)
    {d : ℕ} {U : TopologicalSpace.Opens (PositiveSimplex X)} (hpU : p ∈ U)
    (hZU : Manifold.IsEmbeddedSubmanifold (simplexModel X) 1 d (M ∩ U))
    {C : ChartedSpace (Fin d → ℝ) ↥(M ∩ U)} [IsManifold 𝓘(ℝ, Fin d → ℝ) 1 ↥(M ∩ U)]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1
      (Subtype.val : ↥(M ∩ U) → PositiveSimplex X)) :
    let _ := C
    let gZ := fisherRaoPullbackMetric X hEmb
    let xW := TauCeti.WithMetric.toWithMetric gZ ⟨p, ⟨hpM, hpU⟩⟩
    LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X)
      (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric :
        TauCeti.WithMetric gZ → PositiveSimplex X)
      xW).toLinearMap = modelTangent M p := by
  let gZ := fisherRaoPullbackMetric X hEmb
  let xW := TauCeti.WithMetric.toWithMetric gZ ⟨p, ⟨hpM, hpU⟩⟩
  let ι : TauCeti.WithMetric gZ → PositiveSimplex X :=
    Subtype.val ∘ TauCeti.WithMetric.ofWithMetric
  have hι : IsIsometricImmersion 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1 ι :=
    isIsometricImmersion_of_witness hEmb
  obtain ⟨V, g, hV, hpV, hg, hZUV, -, hker⟩ := hZU.exists_local_submersion le_rfl ⟨hpM, hpU⟩
  have hle : LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) ι xW).toLinearMap ≤
      modelTangent M p := by
    rw [← modelTangent_inter_isOpen M U hpU]
    change LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) ι xW).toLinearMap ≤
      Manifold.submanifoldTangentSubspace (simplexModel X) (M ∩ U) p
    rw [← hker]
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hg_md : MDifferentiableAt (simplexModel X)
        𝓘(ℝ, Fin (Module.finrank ℝ (SimplexTangent X) - d) → ℝ) g p :=
      (hg.contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt one_ne_zero
    have hι_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) (simplexModel X) ι xW :=
      hι.mdifferentiableAt one_ne_zero xW
    have hcomp_md : mfderiv 𝓘(ℝ, Fin d → ℝ)
        𝓘(ℝ, Fin (Module.finrank ℝ (SimplexTangent X) - d) → ℝ) (g ∘ ι) xW =
        (mfderiv (simplexModel X)
          𝓘(ℝ, Fin (Module.finrank ℝ (SimplexTangent X) - d) → ℝ) g p).comp
          (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) ι xW) :=
      mfderiv_comp xW hg_md hι_md
    have hev : (g ∘ ι) =ᶠ[𝓝 xW] 0 := by
      have hopen : IsOpen (ι ⁻¹' V) := hV.preimage hι.contMDiff.continuous
      filter_upwards [hopen.mem_nhds hpV] with z hzV
      have hzZUV : ι z ∈ (M ∩ U : Set (PositiveSimplex X)) ∩ V := ⟨z.ofWithMetric.2, hzV⟩
      rw [hZUV] at hzZUV
      exact hzZUV.2
    have h0 : HasMFDerivAt 𝓘(ℝ, Fin d → ℝ)
        𝓘(ℝ, Fin (Module.finrank ℝ (SimplexTangent X) - d) → ℝ) (g ∘ ι) xW 0 :=
      (hasMFDerivAt_const 0 xW).congr_of_eventuallyEq hev
    have h0' := DFunLike.congr_fun h0.mfderiv u
    rw [hcomp_md, ContinuousLinearMap.comp_apply, zero_apply] at h0'
    exact h0'
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) ι xW) :=
    hι.mfderiv_injective xW
  have hfin1 : Module.finrank ℝ
      (LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) ι xW).toLinearMap) = d := by
    rw [LinearMap.finrank_range_of_inj hinj]
    change Module.finrank ℝ (Fin d → ℝ) = d
    exact Module.finrank_fin_fun ℝ
  have hfin2 : Module.finrank ℝ (modelTangent M p) = d := by
    rw [← modelTangent_inter_isOpen M U hpU]
    have hpMU : p ∈ (M ∩ (U : Set (PositiveSimplex X))) := ⟨hpM, hpU⟩
    exact hZU.finrank_submanifoldTangentSubspace le_rfl hpMU
  exact hfin1.trans hfin2.symm

private theorem hasModelGradientAt_of_witness_of_ambient
    {M : Set (PositiveSimplex X)} {f : M → ℝ} {p : PositiveSimplex X} (hpM : p ∈ M)
    {d : ℕ} {U : TopologicalSpace.Opens (PositiveSimplex X)} (hpU : p ∈ U)
    (hZU : Manifold.IsEmbeddedSubmanifold (simplexModel X) 1 d (M ∩ U))
    {C : ChartedSpace (Fin d → ℝ) ↥(M ∩ U)} [IsManifold 𝓘(ℝ, Fin d → ℝ) 1 ↥(M ∩ U)]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1
      (Subtype.val : ↥(M ∩ U) → PositiveSimplex X))
    {F : PositiveSimplex X → ℝ} (hF : MDifferentiableAt (simplexModel X) 𝓘(ℝ) F p)
    {U' : TopologicalSpace.Opens (PositiveSimplex X)} (hpU' : p ∈ U')
    (hEq : ∀ q (hqM : q ∈ M), q ∈ U' → F q = f ⟨q, hqM⟩) :
    let _ := C
    let gZ := fisherRaoPullbackMetric X hEmb
    let xW := TauCeti.WithMetric.toWithMetric gZ ⟨p, ⟨hpM, hpU⟩⟩
    MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ)
      (fun z : TauCeti.WithMetric gZ ↦ f ⟨z.ofWithMetric.1, z.ofWithMetric.2.1⟩) xW ∧
    (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) F p) :
        TangentSpace (simplexModel X) p) =
      mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X)
        (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric) xW
        (TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ)
          (fun z : TauCeti.WithMetric gZ ↦ f ⟨z.ofWithMetric.1, z.ofWithMetric.2.1⟩) xW) := by
  let gZ := fisherRaoPullbackMetric X hEmb
  let xW := TauCeti.WithMetric.toWithMetric gZ ⟨p, ⟨hpM, hpU⟩⟩
  let ι : TauCeti.WithMetric gZ → PositiveSimplex X :=
    Subtype.val ∘ TauCeti.WithMetric.ofWithMetric
  let fZ : TauCeti.WithMetric gZ → ℝ := fun z ↦ f ⟨z.ofWithMetric.1, z.ofWithMetric.2.1⟩
  have hι : IsIsometricImmersion 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1 ι :=
    isIsometricImmersion_of_witness hEmb
  have hev : fZ =ᶠ[𝓝 xW] F ∘ ι := by
    have hopen : IsOpen (ι ⁻¹' (U' : Set (PositiveSimplex X))) :=
      U'.isOpen.preimage hι.contMDiff.continuous
    filter_upwards [hopen.mem_nhds hpU'] with z hzU'
    exact (hEq (ι z) z.ofWithMetric.2.1 hzU').symm
  have hfZ_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) fZ xW :=
    (hF.comp xW (hι.mdifferentiableAt one_ne_zero xW)).congr_of_eventuallyEq hev
  refine ⟨hfZ_md, ?_⟩
  have hmgrad_eq : TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ) fZ xW =
      TauCeti.Manifold.mgradient 𝓘(ℝ, Fin d → ℝ) (F ∘ ι) xW := by
    rw [TauCeti.Manifold.mgradient_def, TauCeti.Manifold.mgradient_def, hev.mvfderiv_eq]
  rw [hmgrad_eq]
  have hFp : MDifferentiableAt (simplexModel X) 𝓘(ℝ) F (ι xW) := hF
  have hdecomp := TauCeti.Manifold.mgradient_add_starProjection_eq_of_isIsometricImmersion hι hFp
  have hrange : LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) ι xW).toLinearMap =
      modelTangent M p :=
    range_mfderiv_of_witness hpM hpU hZU hEmb
  have hproj_eq :
      (LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) ι xW).toLinearMap)ᗮ.starProjection
        (TauCeti.Manifold.mgradient (simplexModel X) F (ι xW)) =
      (modelTangent M (ι xW))ᗮ.starProjection
        (TauCeti.Manifold.mgradient (simplexModel X) F (ι xW)) := by
    congr 3
  rw [hproj_eq] at hdecomp
  have horth : (modelTangent M (ι xW))ᗮ.starProjection
      (TauCeti.Manifold.mgradient (simplexModel X) F (ι xW)) =
      TauCeti.Manifold.mgradient (simplexModel X) F (ι xW) -
        (modelProj M (ι xW) (TauCeti.Manifold.mgradient (simplexModel X) F (ι xW)) :
          TangentSpace (simplexModel X) (ι xW)) := by
    rw [modelProj, Submodule.coe_orthogonalProjectionOnto_apply]
    exact (modelTangent M (ι xW)).starProjection_orthogonal_val _
  rw [horth] at hdecomp
  exact sub_right_inj.1 (eq_sub_of_add_eq' hdecomp)

private theorem exists_ambient_of_witness
    {M : Set (PositiveSimplex X)} {f : M → ℝ} {p : PositiveSimplex X} (hpM : p ∈ M)
    {d : ℕ} {U : TopologicalSpace.Opens (PositiveSimplex X)} (hpU : p ∈ U)
    {C : ChartedSpace (Fin d → ℝ) ↥(M ∩ U)} [IsManifold 𝓘(ℝ, Fin d → ℝ) 1 ↥(M ∩ U)]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1
      (Subtype.val : ↥(M ∩ U) → PositiveSimplex X))
    (hfZ :
      let gZ := fisherRaoPullbackMetric X hEmb
      let xW := TauCeti.WithMetric.toWithMetric gZ ⟨p, ⟨hpM, hpU⟩⟩
      MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ)
        (fun z : TauCeti.WithMetric gZ ↦ f ⟨z.ofWithMetric.1, z.ofWithMetric.2.1⟩) xW) :
    ∃ (U' : TopologicalSpace.Opens (PositiveSimplex X)) (F : PositiveSimplex X → ℝ),
      p ∈ U' ∧ MDifferentiableAt (simplexModel X) 𝓘(ℝ) F p ∧
        ∀ q (hqM : q ∈ M), q ∈ U' → F q = f ⟨q, hqM⟩ := by
  let gZ := fisherRaoPullbackMetric X hEmb
  let y₀ : ↥(M ∩ U) := ⟨p, ⟨hpM, hpU⟩⟩
  let xW : TauCeti.WithMetric gZ := TauCeti.WithMetric.toWithMetric gZ y₀
  let fZ : TauCeti.WithMetric gZ → ℝ := fun z ↦ f ⟨z.ofWithMetric.1, z.ofWithMetric.2.1⟩
  let hImm := hEmb.isImmersion.isImmersionAt y₀
  let K := hImm.complement
  let φ := hImm.domChart
  let ψ := hImm.codChart
  let equiv := hImm.equiv
  obtain ⟨W₀, hW₀, hW₀_eq⟩ := hEmb.isEmbedding.isOpen_iff.1 φ.open_source
  let W : Set (PositiveSimplex X) := W₀ ∩ ψ.source
  have hW : IsOpen W := hW₀.inter ψ.open_source
  have hpW₀ : p ∈ W₀ := (Set.ext_iff.1 hW₀_eq y₀).2 hImm.mem_domChart_source
  have hpW : p ∈ W := ⟨hpW₀, hImm.mem_codChart_source⟩
  have hpreW : (Subtype.val : ↥(M ∩ U) → PositiveSimplex X) ⁻¹' W = φ.source := by
    ext y
    refine ⟨fun hy ↦ hW₀_eq ▸ hy.1, fun hy ↦ ⟨?_, hImm.source_subset_preimage_source hy⟩⟩
    rw [← hW₀_eq] at hy
    exact hy
  let e : OpenPartialHomeomorph (PositiveSimplex X) ((Fin d → ℝ) × K) :=
    (ψ.restrOpen W hW).transHomeomorph equiv.symm.toHomeomorph
  have he_src : e.source = W := by
    rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_eq_right.2 Set.inter_subset_right
  have he_smooth : ContMDiffOn (simplexModel X) 𝓘(ℝ, (Fin d → ℝ) × K) 1 e e.source := by
    have hψ_smooth : ContMDiffOn (simplexModel X) (simplexModel X) 1 ψ ψ.source :=
      contMDiffOn_of_mem_maximalAtlas hImm.codChart_mem_maximalAtlas
    have hrestr : ContMDiffOn (simplexModel X) (simplexModel X) 1 (ψ.restrOpen W hW)
        (ψ.restrOpen W hW).source :=
      hψ_smooth.mono (by rw [OpenPartialHomeomorph.restrOpen_source]; exact Set.inter_subset_left)
    have hfun : (⇑e : PositiveSimplex X → (Fin d → ℝ) × K) =
        equiv.symm ∘ (ψ.restrOpen W hW) := rfl
    rw [hfun, OpenPartialHomeomorph.transHomeomorph_source]
    exact equiv.symm.contDiff.contMDiff.comp_contMDiffOn hrestr
  have he_on_sub : ∀ z (hzMU : z ∈ M ∩ U), z ∈ W → e z = (φ ⟨z, hzMU⟩, 0) := by
    intro z hzMU hzW
    have hzφ : (⟨z, hzMU⟩ : ↥(M ∩ U)) ∈ φ.source := hpreW ▸ hzW
    have hu : φ ⟨z, hzMU⟩ ∈ (φ.extend 𝓘(ℝ, Fin d → ℝ)).target := by
      simpa using φ.map_source hzφ
    have hwr := hImm.writtenInCharts hu
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at hwr
    change equiv.symm (ψ z) = (φ ⟨z, hzMU⟩, 0)
    dsimp only [φ, ψ, equiv]
    rw [hImm.domChart.left_inv hzφ] at hwr
    rw [hwr, hImm.equiv.symm_apply_apply]
  let V : Set (PositiveSimplex X) := e.source ∩ e ⁻¹' (φ.target ×ˢ Set.univ)
  have hV : IsOpen V :=
    e.continuousOn.isOpen_inter_preimage e.open_source (φ.open_target.prod isOpen_univ)
  have hpV : p ∈ V := by
    refine ⟨he_src.symm ▸ hpW, ?_⟩
    change e p ∈ φ.target ×ˢ Set.univ
    rw [he_on_sub p ⟨hpM, hpU⟩ hpW]
    exact ⟨φ.map_source hImm.mem_domChart_source, Set.mem_univ _⟩
  classical
  let F : PositiveSimplex X → ℝ :=
    fun z ↦ if z ∈ V then fZ (TauCeti.WithMetric.toWithMetric gZ (φ.symm (e z).1)) else 0
  refine ⟨U ⊓ ⟨V, hV⟩, F, ⟨hpU, hpV⟩, ?_, ?_⟩
  · have hev : F =ᶠ[𝓝 p]
        fun z ↦ fZ (TauCeti.WithMetric.toWithMetric gZ (φ.symm (e z).1)) :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hpV) fun z hz ↦ ite_eq_left hz
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev
    have he_md : MDifferentiableAt (simplexModel X) 𝓘(ℝ, (Fin d → ℝ) × K) e p :=
      (he_smooth.contMDiffAt (e.open_source.mem_nhds (he_src.symm ▸ hpW))).mdifferentiableAt
        one_ne_zero
    have hfst_md : MDifferentiableAt 𝓘(ℝ, (Fin d → ℝ) × K) 𝓘(ℝ, Fin d → ℝ) Prod.fst (e p) :=
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) K).mdifferentiableAt
    have hφsymm_smooth : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) 1 φ.symm φ.target :=
      contMDiffOn_symm_of_mem_maximalAtlas hImm.domChart_mem_maximalAtlas
    have hep1 : (e p).1 ∈ φ.target := by
      rw [he_on_sub p ⟨hpM, hpU⟩ hpW]
      exact φ.map_source hImm.mem_domChart_source
    have hφsymm_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ.symm (e p).1 :=
      (hφsymm_smooth.contMDiffAt (φ.open_target.mem_nhds hep1)).mdifferentiableAt one_ne_zero
    have hto_md : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
        (TauCeti.WithMetric.toWithMetric gZ) (φ.symm (e p).1) :=
      (TauCeti.WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
    have hpt : TauCeti.WithMetric.toWithMetric gZ (φ.symm (e p).1) = xW := by
      rw [he_on_sub p ⟨hpM, hpU⟩ hpW]
      dsimp only [φ]
      rw [hImm.domChart.left_inv hImm.mem_domChart_source]
    have hfZ' : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) fZ
        (TauCeti.WithMetric.toWithMetric gZ (φ.symm (e p).1)) := hpt ▸ hfZ
    have h1 : MDifferentiableAt (simplexModel X) 𝓘(ℝ, Fin d → ℝ) (fun z ↦ φ.symm (e z).1) p :=
      hφsymm_md.comp p (hfst_md.comp p he_md)
    have h2 : MDifferentiableAt (simplexModel X) 𝓘(ℝ, Fin d → ℝ)
        (fun z ↦ TauCeti.WithMetric.toWithMetric gZ (φ.symm (e z).1)) p :=
      hto_md.comp p h1
    exact MDifferentiableAt.comp (g := fZ)
      (f := fun z ↦ TauCeti.WithMetric.toWithMetric gZ (φ.symm (e z).1)) p hfZ' h2
  · intro q hqM ⟨hqU, hqV⟩
    change q ∈ V at hqV
    have hqW : q ∈ W := he_src ▸ hqV.1
    have hqφ : (⟨q, ⟨hqM, hqU⟩⟩ : ↥(M ∩ U)) ∈ φ.source := hpreW ▸ hqW
    change (if q ∈ V then fZ (TauCeti.WithMetric.toWithMetric gZ (φ.symm (e q).1)) else 0) =
      f ⟨q, hqM⟩
    rw [ite_eq_left hqV, he_on_sub q ⟨hqM, hqU⟩ hqW]
    dsimp only [φ]
    rw [hImm.domChart.left_inv hqφ]

end InternalHelpers

/-- `HasModelGradientAt M f p G` determines `G` uniquely. -/
theorem HasModelGradientAt.unique {M : Set (PositiveSimplex X)} {f : M → ℝ}
    {p : PositiveSimplex X} {G₁ G₂ : TangentSpace (simplexModel X) p}
    (h₁ : HasModelGradientAt M f p G₁) (h₂ : HasModelGradientAt M f p G₂) : G₁ = G₂ := by
  obtain ⟨hM, -, d₁, U₁, hpU₁, hZU₁, hrest₁⟩ := h₁
  obtain ⟨hM₂, -, d₂, U₂, hpU₂, hZU₂, hrest₂⟩ := h₂
  let _ := hZU₁.exists_inducedManifold_smoothEmbedding.choose
  let _ := hZU₁.exists_inducedManifold_smoothEmbedding.choose_spec.1
  let hEmb₁ := hZU₁.exists_inducedManifold_smoothEmbedding.choose_spec.2
  let _ := hZU₂.exists_inducedManifold_smoothEmbedding.choose
  let _ := hZU₂.exists_inducedManifold_smoothEmbedding.choose_spec.1
  let hEmb₂ := hZU₂.exists_inducedManifold_smoothEmbedding.choose_spec.2
  obtain ⟨U', F, hpU', hF, hEq⟩ := exists_ambient_of_witness hM.1 hpU₁ hEmb₁ hrest₁.1
  have ha₁ := (hasModelGradientAt_of_witness_of_ambient hM.1 hpU₁ hZU₁ hEmb₁ hF hpU' hEq).2
  have ha₂ := (hasModelGradientAt_of_witness_of_ambient hM₂.1 hpU₂ hZU₂ hEmb₂ hF hpU' hEq).2
  exact hrest₁.2.trans (ha₁.symm.trans (ha₂.trans hrest₂.2.symm))

/-- If `HasModelGradientAt M f p G`, then `modelGradient M f p = G`. -/
theorem HasModelGradientAt.modelGradient_eq {M : Set (PositiveSimplex X)} {f : M → ℝ}
    {p : PositiveSimplex X} {G : TangentSpace (simplexModel X) p}
    (h : HasModelGradientAt M f p G) : modelGradient M f p = G := by
  rw [modelGradient, dite_eq_left h.differentiableAtModel]
  exact (Classical.choose_spec h.differentiableAtModel).unique h

/-- If `f` is differentiable at `p` in the submanifold sense, then `modelGradient M f p`
satisfies `HasModelGradientAt`. -/
theorem hasModelGradientAt_modelGradient {M : Set (PositiveSimplex X)} {f : M → ℝ}
    {p : PositiveSimplex X} (hf : DifferentiableAtModel M f p) :
    HasModelGradientAt M f p (modelGradient M f p) := by
  rw [modelGradient, dite_eq_left hf]
  exact Classical.choose_spec hf

/-- `modelGradient M f p` always lies in `modelTangent M p`. -/
theorem modelGradient_mem_modelTangent (M : Set (PositiveSimplex X)) (f : M → ℝ)
    (p : PositiveSimplex X) : modelGradient M f p ∈ modelTangent M p := by
  by_cases hf : DifferentiableAtModel M f p
  · exact (hasModelGradientAt_modelGradient hf).2.1
  · rw [modelGradient, dite_eq_right hf]
    exact (modelTangent M p).zero_mem

/-- If `f : M → ℝ` is differentiable at `p` in the submanifold sense, it extends locally to an
ambient differentiable function on `PositiveSimplex X`. -/
theorem exists_ambient_mdifferentiableAt_eq_of_differentiableAtModel
    {M : Set (PositiveSimplex X)} {f : M → ℝ} {p : PositiveSimplex X}
    (hf : DifferentiableAtModel M f p) :
    ∃ (U : TopologicalSpace.Opens (PositiveSimplex X)) (F : PositiveSimplex X → ℝ),
      p ∈ U ∧ MDifferentiableAt (simplexModel X) 𝓘(ℝ) F p ∧
        ∀ q (hqM : q ∈ M), q ∈ U → F q = f ⟨q, hqM⟩ := by
  obtain ⟨_, hM, -, d, U, hpU, hZU, hrest⟩ := hf
  let _ := hZU.exists_inducedManifold_smoothEmbedding.choose
  let _ := hZU.exists_inducedManifold_smoothEmbedding.choose_spec.1
  let hEmb := hZU.exists_inducedManifold_smoothEmbedding.choose_spec.2
  exact exists_ambient_of_witness hM.1 hpU hEmb hrest.1

/-- The restriction to a nonsingular submanifold `M` of an ambient differentiable function `F`
is differentiable in the submanifold sense at `p`. -/
theorem differentiableAtModel_restrict {M : Set (PositiveSimplex X)} {F : PositiveSimplex X → ℝ}
    {p : PositiveSimplex X} (hM : IsNonsingularAt M p)
    (hF : MDifferentiableAt (simplexModel X) 𝓘(ℝ) F p) :
    DifferentiableAtModel M (fun x : M ↦ F x.1) p := by
  obtain ⟨hpM, d, U, hpU, hZU⟩ := hM
  let _ := hZU.exists_inducedManifold_smoothEmbedding.choose
  let _ := hZU.exists_inducedManifold_smoothEmbedding.choose_spec.1
  let hEmb := hZU.exists_inducedManifold_smoothEmbedding.choose_spec.2
  have hw := hasModelGradientAt_of_witness_of_ambient (M := M) (f := fun x : M ↦ F x.1)
    hpM hpU hZU hEmb hF (U' := ⊤) trivial (fun _ _ _ ↦ rfl)
  refine ⟨_, ⟨hpM, d, U, hpU, hZU⟩,
    (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) F p)).2,
    d, U, hpU, hZU, hw.1, hw.2⟩

/-- The submanifold Fisher–Rao gradient of the restriction `F|_M` at `p` is the orthogonal
projection of the ambient Fisher–Rao gradient `grad F(p)` onto `modelTangent M p`. -/
theorem modelGradient_restrict_eq_modelProj {M : Set (PositiveSimplex X)}
    {F : PositiveSimplex X → ℝ} {p : PositiveSimplex X} (hM : IsNonsingularAt M p)
    (hF : MDifferentiableAt (simplexModel X) 𝓘(ℝ) F p) :
    modelGradient M (fun x : M ↦ F x.1) p =
      (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) F p) :
        TangentSpace (simplexModel X) p) := by
  obtain ⟨hpM, d, U, hpU, hZU⟩ := hM
  let _ := hZU.exists_inducedManifold_smoothEmbedding.choose
  let _ := hZU.exists_inducedManifold_smoothEmbedding.choose_spec.1
  let hEmb := hZU.exists_inducedManifold_smoothEmbedding.choose_spec.2
  have hw := hasModelGradientAt_of_witness_of_ambient (M := M) (f := fun x : M ↦ F x.1)
    hpM hpU hZU hEmb hF (U' := ⊤) trivial (fun _ _ _ ↦ rfl)
  exact HasModelGradientAt.modelGradient_eq
    ⟨⟨hpM, d, U, hpU, hZU⟩,
      (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) F p)).2,
      d, U, hpU, hZU, hw.1, hw.2⟩

/-- Negation preserves submanifold differentiability at `p`. -/
theorem differentiableAtModel_neg {M : Set (PositiveSimplex X)} {f : M → ℝ}
    {p : PositiveSimplex X} (hf : DifferentiableAtModel M f p) :
    DifferentiableAtModel M (fun x ↦ -f x) p := by
  have hM := (hasModelGradientAt_modelGradient hf).1
  obtain ⟨U, F, hpU, hF, hEq⟩ := exists_ambient_mdifferentiableAt_eq_of_differentiableAtModel hf
  obtain ⟨hpM, d, V, hpV, hZV⟩ := hM
  let _ := hZV.exists_inducedManifold_smoothEmbedding.choose
  let _ := hZV.exists_inducedManifold_smoothEmbedding.choose_spec.1
  let hEmb := hZV.exists_inducedManifold_smoothEmbedding.choose_spec.2
  have hw := hasModelGradientAt_of_witness_of_ambient (M := M) (f := fun x ↦ -f x)
    hpM hpV hZV hEmb hF.neg hpU (fun q hqM hqU ↦ by simp [hEq q hqM hqU])
  exact ⟨_, ⟨hpM, d, V, hpV, hZV⟩,
    (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) (-F) p)).2,
    d, V, hpV, hZV, hw.1, hw.2⟩

/-- The submanifold gradient of `-f` is `- modelGradient M f p`. -/
theorem modelGradient_neg {M : Set (PositiveSimplex X)} {f : M → ℝ} {p : PositiveSimplex X}
    (hf : DifferentiableAtModel M f p) :
    modelGradient M (fun x ↦ -f x) p = -modelGradient M f p := by
  have hM := (hasModelGradientAt_modelGradient hf).1
  obtain ⟨U, F, hpU, hF, hEq⟩ := exists_ambient_mdifferentiableAt_eq_of_differentiableAtModel hf
  obtain ⟨hpM, d, V, hpV, hZV⟩ := hM
  let _ := hZV.exists_inducedManifold_smoothEmbedding.choose
  let _ := hZV.exists_inducedManifold_smoothEmbedding.choose_spec.1
  let hEmb := hZV.exists_inducedManifold_smoothEmbedding.choose_spec.2
  have hw1 := hasModelGradientAt_of_witness_of_ambient (M := M) (f := f)
    hpM hpV hZV hEmb hF hpU hEq
  have hw2 := hasModelGradientAt_of_witness_of_ambient (M := M) (f := fun x ↦ -f x)
    hpM hpV hZV hEmb hF.neg hpU (fun q hqM hqU ↦ by simp [hEq q hqM hqU])
  have hg1 : modelGradient M f p =
      (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) F p) :
        TangentSpace (simplexModel X) p) :=
    HasModelGradientAt.modelGradient_eq
      ⟨⟨hpM, d, V, hpV, hZV⟩,
        (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) F p)).2,
        d, V, hpV, hZV, hw1.1, hw1.2⟩
  have hg2 : modelGradient M (fun x ↦ -f x) p =
      (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) (-F) p) :
        TangentSpace (simplexModel X) p) :=
    HasModelGradientAt.modelGradient_eq
      ⟨⟨hpM, d, V, hpV, hZV⟩,
        (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) (-F) p)).2,
        d, V, hpV, hZV, hw2.1, hw2.2⟩
  rw [hg2, hg1, TauCeti.Manifold.mgradient_neg, map_neg, Submodule.coe_neg]

/-- Pullback of submanifold differentiability along a map differentiable at `q` mapping `N` into
`M`. -/
theorem differentiableAtModel_comp
    {Y : Type*} [Fintype Y] [Nonempty Y]
    {N : Set (PositiveSimplex Y)} {M : Set (PositiveSimplex X)}
    {φ : PositiveSimplex Y → PositiveSimplex X} {f : M → ℝ}
    {q : PositiveSimplex Y} (hN : IsNonsingularAt N q)
    (hφ : MDifferentiableAt (simplexModel Y) (simplexModel X) φ q)
    (hMaps : ∀ y ∈ N, φ y ∈ M)
    (hf : DifferentiableAtModel M f (φ q)) :
    DifferentiableAtModel N (fun y : N ↦ f ⟨φ y.1, hMaps y.1 y.2⟩) q := by
  obtain ⟨U, F, hφqU, hF, hEq⟩ := exists_ambient_mdifferentiableAt_eq_of_differentiableAtModel hf
  obtain ⟨hqN, d, V, hqV, hZV⟩ := hN
  let _ := hZV.exists_inducedManifold_smoothEmbedding.choose
  let _ := hZV.exists_inducedManifold_smoothEmbedding.choose_spec.1
  let hEmb := hZV.exists_inducedManifold_smoothEmbedding.choose_spec.2
  let W : TopologicalSpace.Opens (PositiveSimplex Y) :=
    ⟨interior (φ ⁻¹' (U : Set (PositiveSimplex X))), isOpen_interior⟩
  have hqW : q ∈ W :=
    mem_interior_iff_mem_nhds.2 (hφ.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hφqU))
  have hw := hasModelGradientAt_of_witness_of_ambient (M := N)
    (f := fun y : N ↦ f ⟨φ y.1, hMaps y.1 y.2⟩) hqN hqV hZV hEmb (hF.comp q hφ) (U' := W) hqW
    (fun y hyN hyW ↦ hEq (φ y) (hMaps y hyN)
      (interior_subset (s := φ ⁻¹' (U : Set (PositiveSimplex X))) hyW))
  exact ⟨_, ⟨hqN, d, V, hqV, hZV⟩,
    (modelProj N q (TauCeti.Manifold.mgradient (simplexModel Y) (F ∘ φ) q)).2,
    d, V, hqV, hZV, hw.1, hw.2⟩

/-- Pullback of submanifold differentiability along a map differentiable at `q` mapping `N ∩ V`
into `M` for an open neighborhood `V` of `q`. -/
theorem differentiableAtModel_comp_of_open
    {Y : Type*} [Fintype Y] [Nonempty Y]
    {N : Set (PositiveSimplex Y)} {M : Set (PositiveSimplex X)}
    {V : TopologicalSpace.Opens (PositiveSimplex Y)}
    {φ : PositiveSimplex Y → PositiveSimplex X} {f : M → ℝ}
    {q : PositiveSimplex Y} (hqV : q ∈ V) (hN : IsNonsingularAt N q)
    (hφ : MDifferentiableAt (simplexModel Y) (simplexModel X) φ q)
    (hMaps : ∀ y ∈ N, y ∈ V → φ y ∈ M)
    (hf : DifferentiableAtModel M f (φ q)) :
    DifferentiableAtModel (N ∩ V)
      (fun y : ↥(N ∩ V) ↦ f ⟨φ y.1, hMaps y.1 y.2.1 y.2.2⟩) q :=
  differentiableAtModel_comp (hN.inter_isOpen V hqV) hφ (fun y hy ↦ hMaps y hy.1 hy.2) hf

/-- Restricting a submanifold-differentiable function to an open neighborhood preserves
submanifold differentiability. -/
theorem differentiableAtModel_inter_isOpen {M : Set (PositiveSimplex X)}
    (U : TopologicalSpace.Opens (PositiveSimplex X)) {f : M → ℝ} {p : PositiveSimplex X}
    (hpU : p ∈ U) (hf : DifferentiableAtModel M f p) :
    DifferentiableAtModel (M ∩ U) (fun y : ↥(M ∩ U) ↦ f ⟨y.1, y.2.1⟩) p :=
  differentiableAtModel_comp_of_open hpU (hasModelGradientAt_modelGradient hf).1
    mdifferentiableAt_id (fun _ hy _ ↦ hy) hf

/-- Restricting to an open neighborhood does not change `modelGradient`. -/
theorem modelGradient_inter_isOpen {M : Set (PositiveSimplex X)}
    (U : TopologicalSpace.Opens (PositiveSimplex X)) {f : M → ℝ} {p : PositiveSimplex X}
    (hpU : p ∈ U) (hf : DifferentiableAtModel M f p) :
    modelGradient (M ∩ U) (fun y : ↥(M ∩ U) ↦ f ⟨y.1, y.2.1⟩) p = modelGradient M f p := by
  obtain ⟨V, F, hpV, hF, hEq⟩ := exists_ambient_mdifferentiableAt_eq_of_differentiableAtModel hf
  have hM := (hasModelGradientAt_modelGradient hf).1
  obtain ⟨hpM, d₁, U₁, hpU₁, hZU₁⟩ := hM
  let _ := hZU₁.exists_inducedManifold_smoothEmbedding.choose
  let _ := hZU₁.exists_inducedManifold_smoothEmbedding.choose_spec.1
  let hEmb₁ := hZU₁.exists_inducedManifold_smoothEmbedding.choose_spec.2
  obtain ⟨hpMU, d₂, U₂, hpU₂, hZU₂⟩ :=
    IsNonsingularAt.inter_isOpen ⟨hpM, d₁, U₁, hpU₁, hZU₁⟩ U hpU
  let _ := hZU₂.exists_inducedManifold_smoothEmbedding.choose
  let _ := hZU₂.exists_inducedManifold_smoothEmbedding.choose_spec.1
  let hEmb₂ := hZU₂.exists_inducedManifold_smoothEmbedding.choose_spec.2
  have hw₁ := hasModelGradientAt_of_witness_of_ambient (M := M) (f := f)
    hpM hpU₁ hZU₁ hEmb₁ hF hpV hEq
  have hw₂ := hasModelGradientAt_of_witness_of_ambient (M := M ∩ U)
    (f := fun y : ↥(M ∩ U) ↦ f ⟨y.1, y.2.1⟩) hpMU hpU₂ hZU₂ hEmb₂ hF hpV
    (fun q hqMU hqV ↦ hEq q hqMU.1 hqV)
  have hg₁ : modelGradient M f p =
      (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) F p) :
        TangentSpace (simplexModel X) p) :=
    HasModelGradientAt.modelGradient_eq
      ⟨⟨hpM, d₁, U₁, hpU₁, hZU₁⟩,
        (modelProj M p (TauCeti.Manifold.mgradient (simplexModel X) F p)).2,
        d₁, U₁, hpU₁, hZU₁, hw₁.1, hw₁.2⟩
  have hg₂ : modelGradient (M ∩ U) (fun y : ↥(M ∩ U) ↦ f ⟨y.1, y.2.1⟩) p =
      (modelProj (M ∩ U) p (TauCeti.Manifold.mgradient (simplexModel X) F p) :
        TangentSpace (simplexModel X) p) :=
    HasModelGradientAt.modelGradient_eq
      ⟨⟨hpMU, d₂, U₂, hpU₂, hZU₂⟩,
        (modelProj (M ∩ U) p (TauCeti.Manifold.mgradient (simplexModel X) F p)).2,
        d₂, U₂, hpU₂, hZU₂, hw₂.1, hw₂.2⟩
  rw [hg₂, hg₁]
  simp only [modelProj, Submodule.coe_orthogonalProjectionOnto_apply,
    modelTangent_inter_isOpen M U hpU]

/-! ### Full-simplex specialization -/

/-- Every point `p : PositiveSimplex X` is nonsingular for the full simplex `Set.univ`. -/
theorem isNonsingularAt_univ (p : PositiveSimplex X) :
    IsNonsingularAt (Set.univ : Set (PositiveSimplex X)) p := by
  refine ⟨Set.mem_univ p, Module.finrank ℝ (SimplexTangent X), ⊤, trivial, ?_⟩
  rw [TopologicalSpace.Opens.coe_top, Set.univ_inter]
  exact Manifold.isEmbeddedSubmanifold_univ (simplexModel X) 1

/-- The intrinsic tangent space of the full simplex `Set.univ` at `p` is the entire tangent
space `⊤`. -/
theorem modelTangent_univ (p : PositiveSimplex X) :
    modelTangent (Set.univ : Set (PositiveSimplex X)) p = ⊤ :=
  Manifold.submanifoldTangentSubspace_of_isOpen isOpen_univ (Set.mem_univ p)

/-- The orthogonal projection onto `modelTangent Set.univ p` is the identity. -/
theorem modelProj_univ (p : PositiveSimplex X) (v : TangentSpace (simplexModel X) p) :
    (modelProj (Set.univ : Set (PositiveSimplex X)) p v : TangentSpace (simplexModel X) p) = v := by
  rw [modelProj, Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff,
    modelTangent_univ]
  exact Submodule.mem_top

/-- Submanifold differentiability on `Set.univ` is equivalent to ambient differentiability on
`PositiveSimplex X`. -/
theorem differentiableAtModel_univ_iff
    (f : ↥(Set.univ : Set (PositiveSimplex X)) → ℝ) (p : PositiveSimplex X) :
    DifferentiableAtModel (Set.univ : Set (PositiveSimplex X)) f p ↔
      MDifferentiableAt (simplexModel X) 𝓘(ℝ)
        (fun q : PositiveSimplex X ↦ f ⟨q, Set.mem_univ q⟩) p := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨U, F, hpU, hF, hEq⟩ := exists_ambient_mdifferentiableAt_eq_of_differentiableAtModel hf
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hpU] with q hqU
    exact (hEq q (Set.mem_univ q) hqU).symm
  · exact differentiableAtModel_restrict (isNonsingularAt_univ p) hf

/-- On the full simplex `Set.univ`, `modelGradient` coincides with the ambient Fisher–Rao
gradient `TauCeti.Manifold.mgradient`. -/
theorem modelGradient_univ (f : ↥(Set.univ : Set (PositiveSimplex X)) → ℝ)
    (p : PositiveSimplex X) :
    modelGradient (Set.univ : Set (PositiveSimplex X)) f p =
      TauCeti.Manifold.mgradient (simplexModel X)
        (fun q : PositiveSimplex X ↦ f ⟨q, Set.mem_univ q⟩) p := by
  by_cases hf : DifferentiableAtModel (Set.univ : Set (PositiveSimplex X)) f p
  · have hF := (differentiableAtModel_univ_iff f p).1 hf
    have hres := modelGradient_restrict_eq_modelProj (isNonsingularAt_univ p) hF
    rw [modelProj_univ] at hres
    exact hres
  · rw [modelGradient, dite_eq_right hf]
    have hnF : ¬ MDifferentiableAt (simplexModel X) 𝓘(ℝ)
        (fun q : PositiveSimplex X ↦ f ⟨q, Set.mem_univ q⟩) p :=
      fun hF ↦ hf ((differentiableAtModel_univ_iff f p).2 hF)
    rw [TauCeti.Manifold.mgradient_def, _root_.mvfderiv,
      mfderiv_zero_of_not_mdifferentiableAt hnF, ContinuousLinearMap.comp_zero,
      LinearIsometryEquiv.map_zero]

/-! ### Smooth parametrization nonsingularity criterion -/

/-- If `M ⊆ PositiveSimplex X` is locally the image of a `C^1` topological embedding `φ : Θ →
PositiveSimplex X` from an open subset `Θ ⊆ Fin d → ℝ` whose differential at `θ₀` is injective,
then `M` is nonsingular at `φ θ₀` and its tangent space `modelTangent M (φ θ₀)` equals the range
of `dφ_{θ₀}`. -/
theorem isNonsingularAt_of_smoothParam
    {d : ℕ} {Θ : TopologicalSpace.Opens (Fin d → ℝ)}
    {φ : Θ → PositiveSimplex X}
    (hφ : ContMDiff 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1 φ)
    (hEmb : Topology.IsEmbedding φ)
    {θ₀ : Θ}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ θ₀))
    {M : Set (PositiveSimplex X)} {U : TopologicalSpace.Opens (PositiveSimplex X)}
    (hRange : Set.range φ = M ∩ U) :
    IsNonsingularAt M (φ θ₀) ∧
      modelTangent M (φ θ₀) =
        LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ θ₀).toLinearMap := by
  have hmem : φ θ₀ ∈ M ∩ U := hRange ▸ Set.mem_range_self θ₀
  obtain ⟨hpM, hpU⟩ := hmem
  let φ_val : (Fin d → ℝ) → SimplexTangent X :=
    Subtype.val.extend (fun θ : Θ ↦ val (φ θ)) (fun _ : Fin d → ℝ ↦ (0 : SimplexTangent X))
  have hφ_val_ext : ∀ θ : Θ, φ_val θ.1 = val (φ θ) := fun θ ↦
    Subtype.val_injective.extend_apply (fun θ : Θ ↦ val (φ θ))
      (fun _ : Fin d → ℝ ↦ (0 : SimplexTangent X)) θ
  have hφ_val_md : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1 φ_val Θ := by
    intro u hu
    let θ : Θ := ⟨u, hu⟩
    have h1 : ContMDiffAt (simplexModel X) (simplexModel X) 1 val (φ θ) :=
      (contMDiff_val (X := X) (φ θ)).of_le le_top
    have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1 φ θ := hφ θ
    have hcomp : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) (simplexModel X) 1
        (fun θ' : Θ ↦ val (φ θ')) θ := h1.comp θ h2
    exact (hcomp.extend_subtypeVal (fun _ : Fin d → ℝ ↦ (0 : SimplexTangent X))).contMDiffWithinAt
  have hφ_val_cd : ContDiffOn ℝ 1 φ_val Θ := contMDiffOn_iff_contDiffOn.1 hφ_val_md
  have hφ_val_diff : DifferentiableAt ℝ φ_val θ₀.1 :=
    (hφ_val_cd.contDiffAt (Θ.isOpen.mem_nhds θ₀.2)).differentiableAt one_ne_zero
  let L₀ : (Fin d → ℝ) →L[ℝ] SimplexTangent X := fderiv ℝ φ_val θ₀.1
  have hL₀_inj : Function.Injective L₀ := by
    have hcomp_eq : φ_val ∘ (Subtype.val : Θ → Fin d → ℝ) = val ∘ φ :=
      funext hφ_val_ext
    have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ_val θ₀.1 :=
      hφ_val_diff.mdifferentiableAt
    have h2 : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
        (Subtype.val : Θ → Fin d → ℝ) θ₀ :=
      contMDiff_subtype_val.mdifferentiableAt one_ne_zero
    have h3 : MDifferentiableAt (simplexModel X) (simplexModel X) val (φ θ₀) :=
      contMDiff_val.mdifferentiableAt (by simp)
    have h4 : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ θ₀ :=
      (hφ θ₀).mdifferentiableAt one_ne_zero
    have hmf1 : mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X)
        (φ_val ∘ (Subtype.val : Θ → Fin d → ℝ)) θ₀ =
        (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ_val θ₀.1).comp
          (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (Subtype.val : Θ → Fin d → ℝ) θ₀) :=
      mfderiv_comp θ₀ h1 h2
    have hmf2 : mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) (val ∘ φ) θ₀ =
        (mfderiv (simplexModel X) (simplexModel X) val (φ θ₀)).comp
          (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ θ₀) :=
      mfderiv_comp θ₀ h3 h4
    rw [hcomp_eq, hmf2] at hmf1
    have hval_inj : Function.Injective
        (mfderiv (simplexModel X) (simplexModel X) val (φ θ₀)) := by
      intro A B h
      exact Subtype.ext
        ((mfderiv_val_apply (φ θ₀) A).symm.trans
          ((congrArg Subtype.val h).trans (mfderiv_val_apply (φ θ₀) B)))
    have hinj_rhs : Function.Injective
        ((mfderiv (simplexModel X) (simplexModel X) val (φ θ₀)).comp
          (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ θ₀)) :=
      hval_inj.comp hinj
    rw [hmf1] at hinj_rhs
    intro u v huv
    let u₁ : TangentSpace 𝓘(ℝ, Fin d → ℝ) θ₀.1 :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) θ₀.1).symm u
    let v₁ : TangentSpace 𝓘(ℝ, Fin d → ℝ) θ₀.1 :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) θ₀.1).symm v
    let u' : TangentSpace 𝓘(ℝ, Fin d → ℝ) θ₀ :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) θ₀).symm u₁
    let v' : TangentSpace 𝓘(ℝ, Fin d → ℝ) θ₀ :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) θ₀).symm v₁
    have huv' : (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ_val θ₀.1)
        (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (Subtype.val : Θ → Fin d → ℝ) θ₀ u') =
        (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ_val θ₀.1)
          (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (Subtype.val : Θ → Fin d → ℝ) θ₀ v') := by
      dsimp only [u', v']
      simp only [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
      have hfu : (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ_val θ₀.1) u₁ =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ_val θ₀.1)).symm (L₀ u) := by
        rw [mfderiv_eq_fderiv]
        rfl
      have hfv : (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ_val θ₀.1) v₁ =
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ_val θ₀.1)).symm (L₀ v) := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [hfu, hfv, huv]
    have hEq₁ := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin d → ℝ)) θ₀).symm.injective
      (hinj_rhs huv')
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) θ₀.1).symm.injective hEq₁
  obtain ⟨K, hcompl⟩ := L₀.toLinearMap.range.exists_isCompl
  let A_lin : ((Fin d → ℝ) × K) →ₗ[ℝ] SimplexTangent X := L₀.toLinearMap.coprod K.subtype
  have hA_bij : Function.Bijective A_lin := by
    constructor
    · rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h
      have huw : L₀ u₁ + w₁.1 = L₀ u₂ + w₂.1 := h
      have hsub : L₀ (u₁ - u₂) = (w₂ - w₁).1 := by
        rw [map_sub]
        exact sub_eq_sub_iff_add_eq_add.2 (by simpa [add_comm] using huw)
      have hw0 : (w₂ - w₁).1 = 0 := Submodule.disjoint_def.1 hcompl.disjoint (w₂ - w₁).1
        ⟨u₁ - u₂, hsub⟩ (w₂ - w₁).2
      have hw_eq : w₁ = w₂ := (sub_eq_zero.1 (Subtype.ext hw0)).symm
      have hu_eq : u₁ = u₂ := hL₀_inj (by simpa [hw_eq] using huw)
      exact Prod.ext hu_eq hw_eq
    · intro v
      obtain ⟨y, ⟨u, rfl⟩, w, hw, rfl⟩ :=
        Submodule.mem_sup.1 (hcompl.sup_eq_top ▸ Submodule.mem_top : v ∈ L₀.toLinearMap.range ⊔ K)
      exact ⟨(u, ⟨w, hw⟩), rfl⟩
  let A_equiv : ((Fin d → ℝ) × K) ≃ₗ[ℝ] SimplexTangent X := LinearEquiv.ofBijective A_lin hA_bij
  let A : ((Fin d → ℝ) × K) ≃L[ℝ] SimplexTangent X :=
    LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := (Fin d → ℝ) × K)
      (F := SimplexTangent X) A_equiv
  let g : ((Fin d → ℝ) × K) → SimplexTangent X := fun p ↦ φ_val p.1 + p.2.1
  let t : Set ((Fin d → ℝ) × K) := Prod.fst ⁻¹' (Θ : Set (Fin d → ℝ))
  have ht : IsOpen t := Θ.isOpen.preimage continuous_fst
  have hx₀t : (θ₀.1, (0 : K)) ∈ t := θ₀.2
  let kProj : ((Fin d → ℝ) × K) →L[ℝ] SimplexTangent X :=
    K.subtypeL.comp (ContinuousLinearMap.snd ℝ (Fin d → ℝ) K)
  have hK_cd : ContDiff ℝ 1 kProj :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (Fin d → ℝ) × K) (F := SimplexTangent X)
      (n := 1) kProj
  have hg_cd : ContDiffOn ℝ 1 g t :=
    (hφ_val_cd.comp contDiffOn_fst (fun _ hp ↦ hp)).add hK_cd.contDiffOn
  have hderiv : HasFDerivAt g (A : ((Fin d → ℝ) × K) →L[ℝ] SimplexTangent X) (θ₀.1, 0) := by
    have hfst : HasFDerivAt (Prod.fst : (Fin d → ℝ) × K → Fin d → ℝ)
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) K) (θ₀.1, (0 : K)) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := (Fin d → ℝ) × K) (F := Fin d → ℝ)
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) K)
    have hφ0 : HasFDerivAt φ_val L₀ θ₀.1 := hφ_val_diff.hasFDerivAt
    have h1 : HasFDerivAt (fun p : (Fin d → ℝ) × K ↦ φ_val p.1)
        (L₀.comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) K)) (θ₀.1, 0) :=
      HasFDerivAt.comp (g := φ_val) (f := Prod.fst) (θ₀.1, (0 : K)) hφ0 hfst
    have h2 : HasFDerivAt (fun p : (Fin d → ℝ) × K ↦ (p.2 : SimplexTangent X))
        kProj (θ₀.1, 0) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := (Fin d → ℝ) × K) (F := SimplexTangent X) kProj
    have hA : L₀.comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) K) + kProj =
        (A : ((Fin d → ℝ) × K) →L[ℝ] SimplexTangent X) :=
      ContinuousLinearMap.ext fun ⟨u, w⟩ ↦ rfl
    rw [← hA]
    exact HasFDerivAt.add (𝕜 := ℝ) (E := (Fin d → ℝ) × K) (F := SimplexTangent X) h1 h2
  obtain ⟨Ψ, hΨ_eq, hx₀Ψ, hΨ_sub, hΨ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg_cd ht hx₀t le_rfl hderiv.fderiv.symm
  have hΨ_smooth : ContDiffOn ℝ 1 Ψ Ψ.source := hΨ_eq ▸ hg_cd.mono hΨ_sub
  let Θ₀ : Set Θ := Subtype.val ⁻¹' { u : Fin d → ℝ | (u, (0 : K)) ∈ Ψ.source }
  have hΘ₀ : IsOpen Θ₀ :=
    (Ψ.open_source.preimage (continuous_id.prodMk continuous_const)).preimage
      continuous_subtype_val
  obtain ⟨W₀, hW₀, hpreW₀⟩ := hEmb.isOpen_iff.1 hΘ₀
  let W : Set (PositiveSimplex X) := W₀ ∩ (val ⁻¹' Ψ.target) ∩ U
  have hW : IsOpen W :=
    (hW₀.inter (Ψ.open_target.preimage (contMDiff_val (X := X)).continuous)).inter U.isOpen
  have hvalΨ : ∀ θ : Θ, (θ.1, (0 : K)) ∈ Ψ.source → val (φ θ) ∈ Ψ.target := by
    intro θ hθ
    rw [← hφ_val_ext θ]
    have hg0 : g (θ.1, (0 : K)) = φ_val θ.1 := by simp [g]
    rw [← hg0, ← hΨ_eq]
    exact Ψ.map_source hθ
  have hpW : φ θ₀ ∈ W := ⟨⟨(Set.ext_iff.1 hpreW₀ θ₀).2 hx₀Ψ, hvalΨ θ₀ hx₀Ψ⟩, hpU⟩
  have hMW : M ∩ W = φ '' Θ₀ := by
    ext z
    constructor
    · rintro ⟨hzM, ⟨⟨hzW₀, -⟩, hzU⟩⟩
      obtain ⟨θ, rfl⟩ := (hRange ▸ ⟨hzM, hzU⟩ : z ∈ Set.range φ)
      exact ⟨θ, (Set.ext_iff.1 hpreW₀ θ).1 hzW₀, rfl⟩
    · rintro ⟨θ, hzΘ₀, rfl⟩
      have hzMU : φ θ ∈ M ∩ U := hRange ▸ Set.mem_range_self θ
      exact ⟨hzMU.1, ⟨⟨(Set.ext_iff.1 hpreW₀ θ).2 hzΘ₀, hvalΨ θ hzΘ₀⟩, hzMU.2⟩⟩
  have hne : Nonempty (positiveSimplexOpens X : Set (SimplexTangent X)) :=
    ⟨(uniform X : positiveSimplexOpens X)⟩
  let ι_open : OpenPartialHomeomorph (PositiveSimplex X) (SimplexTangent X) :=
    (positiveSimplexOpens X).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  have hι_open_val : (⇑ι_open : PositiveSimplex X → SimplexTangent X) = val := rfl
  let e : OpenPartialHomeomorph (PositiveSimplex X) ((Fin d → ℝ) × K) :=
    (ι_open.trans Ψ.symm).restrOpen W hW
  have he_src : e.source = W := by
    rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, hι_open_val]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨Set.mem_univ z, h.1.2⟩, h⟩⟩
  have he_apply : ∀ z, e z = Ψ.symm (val z) := fun _ ↦ rfl
  have hdim_d : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have hdim_sum : Module.finrank ℝ (Fin d → ℝ) + Module.finrank ℝ K =
      Module.finrank ℝ (SimplexTangent X) := by
    rw [← LinearMap.finrank_range_of_inj hL₀_inj]
    exact Submodule.finrank_add_eq_of_isCompl hcompl
  have hEmbSub : Manifold.IsEmbeddedSubmanifold (simplexModel X) 1 d (M ∩ W) := by
    refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := Fin d → ℝ) (G := K)
      hdim_d hdim_sum fun y hy ↦ ?_
    refine ⟨e, he_src.symm ▸ hy.2, TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_, ?_, ?_⟩
    · rw [he_src] at hz
      rw [hMW]
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, he_apply]
      constructor
      · rintro ⟨θ, hθΘ₀, rfl⟩
        have hval : val (φ θ) = Ψ (θ.1, 0) := by
          rw [← hφ_val_ext θ, hΨ_eq]
          simp [g]
        rw [hval, Ψ.left_inv hθΘ₀]
      · intro h2
        have hzΨt : val z ∈ Ψ.target := hz.1.2
        have huΨs : Ψ.symm (val z) ∈ Ψ.source := Ψ.symm.map_source hzΨt
        have huΘ : (Ψ.symm (val z)).1 ∈ Θ := hΨ_sub huΨs
        have hu0 : ((Ψ.symm (val z)).1, (0 : K)) = Ψ.symm (val z) := Prod.ext rfl h2.symm
        have hu0_src : ((Ψ.symm (val z)).1, (0 : K)) ∈ Ψ.source := hu0.symm ▸ huΨs
        refine ⟨⟨(Ψ.symm (val z)).1, huΘ⟩, hu0_src, Subtype.ext (simplexTangent_ext fun x ↦ ?_)⟩
        have hval : val (φ ⟨(Ψ.symm (val z)).1, huΘ⟩) = val z := by
          rw [← hφ_val_ext ⟨(Ψ.symm (val z)).1, huΘ⟩]
          have hg0 : g ((Ψ.symm (val z)).1, (0 : K)) = φ_val (Ψ.symm (val z)).1 := by simp [g]
          rw [← hg0, ← hΨ_eq, hu0, Ψ.right_inv hzΨt]
        exact congrArg (fun v : SimplexTangent X ↦ v.1 x) hval
    · have hΨ_symm_md : ContMDiffOn (simplexModel X) 𝓘(ℝ, (Fin d → ℝ) × K) 1 Ψ.symm Ψ.target :=
        contMDiffOn_iff_contDiffOn.2 hΨ_symm
      rw [he_src]
      exact hΨ_symm_md.comp ((contMDiff_val (X := X)).contMDiffOn.of_le le_top)
        fun z hz ↦ hz.1.2
    · have hΨ_md : ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × K) (simplexModel X) 1 Ψ Ψ.source :=
        contMDiffOn_iff_contDiffOn.2 hΨ_smooth
      have het : e.target ⊆ Ψ.source := fun w hw ↦
        (e.right_inv hw).symm ▸ Ψ.symm.map_source ((he_src ▸ e.map_target hw).1.2)
      have hval_symm : ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × K) (simplexModel X) 1
          (val ∘ e.symm) e.target := (hΨ_md.mono het).congr fun w hw ↦ by
        conv_rhs => rw [← e.right_inv hw]
        exact (Ψ.right_inv ((he_src ▸ e.map_target hw).1.2)).symm
      exact (TauCeti.ContMDiffOn.subtypeVal_comp_iff (positiveSimplexOpens X)
        (e.symm : ((Fin d → ℝ) × K) → positiveSimplexOpens X) e.target).1 hval_symm
  let U' : TopologicalSpace.Opens (PositiveSimplex X) := ⟨W, hW⟩
  have hNonsing : IsNonsingularAt M (φ θ₀) := ⟨hpM, d, U', hpW, hEmbSub⟩
  refine ⟨hNonsing, ?_⟩
  obtain ⟨V_sub, g_sub, hV_sub, hpV_sub, hg_sub, hMUV, -, hker⟩ :=
    hEmbSub.exists_local_submersion le_rfl (⟨hpM, hpW⟩ : φ θ₀ ∈ (M ∩ U' : Set _))
  have hle : LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ θ₀).toLinearMap ≤
      modelTangent M (φ θ₀) := by
    rw [← modelTangent_inter_isOpen M U' hpW]
    change LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ θ₀).toLinearMap ≤
      Manifold.submanifoldTangentSubspace (simplexModel X) (M ∩ W) (φ θ₀)
    rw [← hker]
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    have hcomp_md : mfderiv 𝓘(ℝ, Fin d → ℝ)
        𝓘(ℝ, Fin (Module.finrank ℝ (SimplexTangent X) - d) → ℝ) (g_sub ∘ φ) θ₀ =
        (mfderiv (simplexModel X)
          𝓘(ℝ, Fin (Module.finrank ℝ (SimplexTangent X) - d) → ℝ) g_sub (φ θ₀)).comp
          (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ θ₀) :=
      mfderiv_comp θ₀ ((hg_sub.contMDiffAt (hV_sub.mem_nhds hpV_sub)).mdifferentiableAt one_ne_zero)
        ((hφ θ₀).mdifferentiableAt one_ne_zero)
    have hev : (g_sub ∘ φ) =ᶠ[𝓝 θ₀] 0 := by
      filter_upwards [((hW.inter hV_sub).preimage hφ.continuous).mem_nhds ⟨hpW, hpV_sub⟩] with
        θ ⟨hθW, hθV⟩
      have hθMU : φ θ ∈ M ∩ U := hRange ▸ Set.mem_range_self θ
      exact ((Set.ext_iff.1 hMUV (φ θ)).1 ⟨⟨hθMU.1, hθW⟩, hθV⟩).2
    have h0 : HasMFDerivAt 𝓘(ℝ, Fin d → ℝ)
        𝓘(ℝ, Fin (Module.finrank ℝ (SimplexTangent X) - d) → ℝ) (g_sub ∘ φ) θ₀ 0 :=
      (hasMFDerivAt_const 0 θ₀).congr_of_eventuallyEq hev
    simpa [hcomp_md] using DFunLike.congr_fun h0.mfderiv v
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hfin1 : Module.finrank ℝ
      (LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) (simplexModel X) φ θ₀).toLinearMap) = d := by
    rw [LinearMap.finrank_range_of_inj hinj]
    exact Module.finrank_fin_fun ℝ
  have hfin2 : Module.finrank ℝ (modelTangent M (φ θ₀)) = d := by
    rw [← modelTangent_inter_isOpen M U' hpW]
    exact hEmbSub.finrank_submanifoldTangentSubspace le_rfl (⟨hpM, hpW⟩ : φ θ₀ ∈ (M ∩ U' : Set _))
  exact hfin1.trans hfin2.symm

end SubmanifoldGradient

/-! ### Benchmark witnesses on `Bool` -/

section Witnesses

/- On `Bool`, the uniform distribution `(1/2, 1/2)` is nonsingular in `Set.univ` and the unit
zero-sum tangent vector `(1, -1)` has squared Fisher–Rao norm `4`. -/
example :
    IsNonsingularAt (Set.univ : Set (PositiveSimplex Bool)) (uniform Bool) ∧
      let v : TangentSpace (simplexModel Bool) (uniform Bool) :=
        simplexTangentMk (fun b : Bool ↦ if b then 1 else -1) (by simp)
      ‖v‖ ^ 2 = 4 := by
  refine ⟨isNonsingularAt_univ (uniform Bool), ?_⟩
  let v : TangentSpace (simplexModel Bool) (uniform Bool) :=
    simplexTangentMk (fun b : Bool ↦ if b then 1 else -1) (by simp)
  change ‖v‖ ^ 2 = 4
  rw [norm_sq_def]
  simp only [v, Fintype.sum_bool, coe_uniform, coe_simplexTangentMk, ↓reduceIte,
    Bool.false_eq_true, Fintype.card_bool, Nat.cast_ofNat]
  norm_num

end Witnesses

end PositiveSimplex

end OpenSimplex

end PaperLib.InformationTheory
