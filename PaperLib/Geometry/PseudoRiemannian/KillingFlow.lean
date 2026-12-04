module

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Pseudo-Euclidean Killing Vector Fields, Matrix-Exponential Isometry Flows, and Affine Rigidity

This module develops infinitesimal generators and Lie derivatives along flows, pseudo-Euclidean
skew-adjoint endomorphisms, matrix-exponential linear flows (packaged as canonical
`_root_.Flow`, `TauCeti`'s `ContinuousLinearMap.flow`, and `Diffeomorph` group homomorphisms),
the curved and flat pseudo-Euclidean Killing equations, Koszul second-derivative vanishing,
complete affine classification of Killing vector fields, and `VectorField.lieBracket` /
`VectorField.mlieBracket` identities on
$E_\varepsilon^m = (\mathbb{R}^m, \langle \cdot, \cdot \rangle_\varepsilon)$
under standard Lean axioms:

1. **Infinitesimal generators and Lie derivatives of functions**:
   `PseudoEuclidean.oneParamGenerator`, directional flow derivative
   `PseudoEuclidean.flowLieDerivFun`, difference-quotient limit
   `PseudoEuclidean.tendsto_flowLieDerivFun`, Fréchet-derivative evaluation
   `PseudoEuclidean.flowLieDerivFun_eq_fderiv`, and
   coordinate-partial expansion `PseudoEuclidean.flowLieDerivFun_eq_sum_coordPartialScalar`.
2. **Pseudo-Euclidean skew-adjoint matrices and matrix-exponential flows**:
   `PseudoEuclidean.IsSkewSignedMatrix` ($A^{\mathsf{T}} E + E A = 0$), entrywise and
   signed-inner-product characterizations, Lie-subalgebra closure under commutators,
   `PseudoEuclidean.expSignedIsometry` ($t \mapsto \exp(t A)$ for any matrix $A$), group laws,
   time-derivative formulas, preservation of `Matrix.diagonal ε` and `PseudoEuclidean.signedInner`
   for skew-adjoint generators, canonical flow packaging (`PseudoEuclidean.expSignedFlow`,
   `PseudoEuclidean.contMDiff_expSignedFlow`,
   `PseudoEuclidean.expSignedDiffeomorph`, `PseudoEuclidean.expSignedDiffeomorphHom`,
   `PseudoEuclidean.expSignedFlow_eq_continuousLinearMap_flow`), and exponential commutativity.
3. **Curved and flat Killing equations, Koszul vanishing, and complete affine classification**:
   coordinate metric Lie derivative `PseudoEuclidean.curvedMetricLieDeriv` and its Cartesian
   reduction `PseudoEuclidean.curvedMetricLieDeriv_const_diagonal_eq_lieDerivSignedMetric` to
   `PseudoEuclidean.lieDerivSignedMetric`, `PseudoEuclidean.IsKillingVecField`,
   affine-isometry-flow differentiation (`PseudoEuclidean.isKillingVecField_of_affineIsometryFlow`),
   `PseudoEuclidean.affineKillingVecField` and `PseudoEuclidean.linearKillingVecField`, Koszul
   braid vanishing of all second coordinate partials
   (`PseudoEuclidean.coordPartialScalar_coordPartialScalar_eq_zero_of_isKillingVecField`), and
   complete existence-and-uniqueness classification of $C^2$ Killing vector fields on causal
   pseudo-Euclidean spaces (`PseudoEuclidean.eq_affineKillingVecField_of_isKillingVecField`,
   `PseudoEuclidean.isKillingVecField_iff_existsUnique_affine`,
   `PseudoEuclidean.isKillingVecField_and_apply_zero_iff_existsUnique_linear`).
4. **Vector-field Lie brackets and neutral-signature examples**:
   coordinate expansion (`PseudoEuclidean.lieBracket_eq_sum_coordPartialScalar`) and linear
   anti-homomorphism `[X_A, X_B] = X_{BA - AB}` on Mathlib's `VectorField.lieBracket ℝ`
   (`PseudoEuclidean.lieBracket_linearKillingVecField`) and TauCeti's `VectorField.mlieBracket`
   (`PseudoEuclidean.mlieBracket_linearKillingVecField`), commutativity characterization
   (`PseudoEuclidean.lieBracket_linearKillingVecField_eq_zero_iff`), and concrete Killing and
   non-Killing examples on neutral four-space `PseudoEuclidean.e42Sign`.

## Main declarations

- `PseudoEuclidean.oneParamGenerator`, `PseudoEuclidean.flowLieDerivFun`,
  `PseudoEuclidean.tendsto_flowLieDerivFun`, `PseudoEuclidean.flowLieDerivFun_eq_fderiv`,
  `PseudoEuclidean.flowLieDerivFun_eq_sum_coordPartialScalar`
- `PseudoEuclidean.IsSkewSignedMatrix`,
  `PseudoEuclidean.signedInner_mulVec_add_iff_isSkewSignedMatrix`,
  `PseudoEuclidean.expSignedIsometry`, `PseudoEuclidean.hasDerivAt_expSignedIsometry`,
  `PseudoEuclidean.hasDerivAt_expSignedIsometry_mulVec`,
  `PseudoEuclidean.transpose_mul_diagonal_mul_expSignedIsometry`,
  `PseudoEuclidean.signedInner_expSignedIsometry_mulVec`,
  `PseudoEuclidean.expSignedFlow`, `PseudoEuclidean.contMDiff_expSignedFlow`,
  `PseudoEuclidean.expSignedDiffeomorph`, `PseudoEuclidean.expSignedDiffeomorphHom`,
  `PseudoEuclidean.expSignedFlow_eq_continuousLinearMap_flow`,
  `PseudoEuclidean.commute_expSignedIsometry_of_commute`
- `PseudoEuclidean.curvedMetricLieDeriv`, `PseudoEuclidean.lieDerivSignedMetric`,
  `PseudoEuclidean.curvedMetricLieDeriv_const_diagonal_eq_lieDerivSignedMetric`,
  `PseudoEuclidean.IsKillingVecField`,
  `PseudoEuclidean.isKillingVecField_iff_curvedMetricLieDeriv_eq_zero`,
  `PseudoEuclidean.isKillingVecField_of_affineIsometryFlow`,
  `PseudoEuclidean.affineKillingVecField`, `PseudoEuclidean.linearKillingVecField`,
  `PseudoEuclidean.coordPartialScalar_coordPartialScalar_eq_zero_of_isKillingVecField`,
  `PseudoEuclidean.eq_affineKillingVecField_of_isKillingVecField`,
  `PseudoEuclidean.isKillingVecField_iff_existsUnique_affine`,
  `PseudoEuclidean.isKillingVecField_and_apply_zero_iff_existsUnique_linear`
- `PseudoEuclidean.lieBracket_eq_sum_coordPartialScalar`,
  `PseudoEuclidean.lieBracket_linearKillingVecField`,
  `PseudoEuclidean.mlieBracket_linearKillingVecField`,
  `PseudoEuclidean.lieBracket_linearKillingVecField_eq_zero_iff`,
  `PseudoEuclidean.exists_nonzero_linearKillingVecField_e42Sign`,
  `PseudoEuclidean.exists_contDiff_two_not_isKillingVecField_e42Sign`
-/

public section

open scoped BigOperators Matrix ContDiff Manifold Matrix.Norms.L2Operator

namespace PseudoEuclidean

/-! ### 1. Infinitesimal Generators & Function Lie Derivatives -/

/-- Infinitesimal generator `x ↦ (d/dt)|_{t=0} ψ(x, t)` of a one-parameter family `ψ : X → ℝ → F`
taking values in a real normed space `F`. -/
noncomputable def oneParamGenerator {X : Type*} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : X → ℝ → F) (x : X) : F :=
  deriv (ψ x) 0

/-- Definitional unfolding of `PseudoEuclidean.oneParamGenerator`. -/
theorem oneParamGenerator_def {X : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : X → ℝ → F) (x : X) : oneParamGenerator ψ x = deriv (ψ x) 0 := by
  rfl

/-- Directional Lie derivative `(d/dt)|_{t=0} f(ψ(x, t))` of a real-valued function `f : X → ℝ`
along a one-parameter family `ψ : X → ℝ → X`. -/
noncomputable def flowLieDerivFun {X : Type*} (ψ : X → ℝ → X) (f : X → ℝ) (x : X) : ℝ :=
  deriv (fun t ↦ f (ψ x t)) 0

/-- Definitional unfolding of `PseudoEuclidean.flowLieDerivFun`. -/
theorem flowLieDerivFun_def {X : Type*} (ψ : X → ℝ → X) (f : X → ℝ) (x : X) :
    flowLieDerivFun ψ f x = deriv (fun t ↦ f (ψ x t)) 0 := by
  rfl

end PseudoEuclidean

namespace HasDerivAt

/-- Evaluating `PseudoEuclidean.oneParamGenerator` from a `HasDerivAt` witness at `0`. -/
theorem oneParamGenerator_eq {X : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : X → ℝ → F} {x : X} {v : F} (h : HasDerivAt (ψ x) v 0) :
    PseudoEuclidean.oneParamGenerator ψ x = v := by
  rw [PseudoEuclidean.oneParamGenerator_def]
  exact h.deriv

/-- Evaluating `PseudoEuclidean.flowLieDerivFun` from a `HasDerivAt` witness at `0`. -/
theorem flowLieDerivFun_eq {X : Type*} {ψ : X → ℝ → X} {f : X → ℝ} {x : X} {v : ℝ}
    (h : HasDerivAt (fun t ↦ f (ψ x t)) v 0) :
    PseudoEuclidean.flowLieDerivFun ψ f x = v := by
  rw [PseudoEuclidean.flowLieDerivFun_def]
  exact h.deriv

end HasDerivAt

namespace PseudoEuclidean

/-- Difference-quotient limit characterization `lim_{t → 0} (f(ψ(x, t)) - f(x)) / t = L_ψ f(x)`
of `PseudoEuclidean.flowLieDerivFun`. -/
theorem tendsto_flowLieDerivFun {X : Type*} {ψ : X → ℝ → X} {f : X → ℝ} {x : X}
    (hx : ψ x 0 = x) (hdiff : DifferentiableAt ℝ (fun t ↦ f (ψ x t)) 0) :
    Filter.Tendsto (fun t : ℝ ↦ (f (ψ x t) - f x) / t)
      (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds (flowLieDerivFun ψ f x)) := by
  have hd : HasDerivAt (fun t ↦ f (ψ x t)) (flowLieDerivFun ψ f x) 0 := by
    rw [flowLieDerivFun_def]
    exact hdiff.hasDerivAt
  exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ by
    simp [slope_def_field, hx, div_eq_inv_mul]

private lemma hasDerivAt_update_self {m : ℕ} (p : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ Function.update p i t) (Pi.single i (1 : ℝ)) (p i) := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hji : j = i
  · subst hji
    have hid : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) (p j) :=
      ((hasFDerivAt_id (p j)).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl))
    simpa [Function.update_self, Pi.single_eq_same] using hid
  · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using
      hasDerivAt_const (p i) (p j)

private lemma coordPartialScalar_eq_fderiv_single {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    {p : Fin m → ℝ} (hf : DifferentiableAt ℝ f p) (i : Fin m) :
    coordPartialScalar i f p = fderiv ℝ f p (Pi.single i (1 : ℝ)) := by
  have hfp : HasFDerivAt f (fderiv ℝ f p) (Function.update p i (p i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hfp.comp_hasDerivAt (p i) (hasDerivAt_update_self p i)).coordPartialScalar_eq

private lemma fderiv_apply_eq_sum_coordPartialScalar {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    {p : Fin m → ℝ} (hf : DifferentiableAt ℝ f p) (v : Fin m → ℝ) :
    fderiv ℝ f p v = ∑ i : Fin m, v i * coordPartialScalar i f p := by
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, coordPartialScalar_eq_fderiv_single hf i]

/-- Chain-rule formula expressing `flowLieDerivFun ψ f x` as the Fréchet derivative of `f` at `x`
applied to `oneParamGenerator ψ x`. -/
theorem flowLieDerivFun_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : F → ℝ → F} {f : F → ℝ} {x : F} (hx : ψ x 0 = x)
    (hψ : DifferentiableAt ℝ (ψ x) 0) (hf : DifferentiableAt ℝ f x) :
    flowLieDerivFun ψ f x = fderiv ℝ f x (oneParamGenerator ψ x) := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (ψ x 0) := hx.symm ▸ hf.hasFDerivAt
  have hψ' : HasDerivAt (ψ x) (oneParamGenerator ψ x) 0 := by
    rw [oneParamGenerator_def]
    exact hψ.hasDerivAt
  exact (hf'.comp_hasDerivAt 0 hψ').flowLieDerivFun_eq

/-- Coordinate-partial expansion `flowLieDerivFun ψ f p = ∑ i, W_i(p) ∂_i f(p)` on `Fin m → ℝ`. -/
theorem flowLieDerivFun_eq_sum_coordPartialScalar {m : ℕ}
    {ψ : (Fin m → ℝ) → ℝ → Fin m → ℝ} {f : (Fin m → ℝ) → ℝ} {p : Fin m → ℝ}
    (hp : ψ p 0 = p) (hψ : DifferentiableAt ℝ (ψ p) 0) (hf : DifferentiableAt ℝ f p) :
    flowLieDerivFun ψ f p = ∑ i : Fin m, oneParamGenerator ψ p i * coordPartialScalar i f p := by
  rw [flowLieDerivFun_eq_fderiv hp hψ hf, fderiv_apply_eq_sum_coordPartialScalar hf]

/-! ### 2. Pseudo-Euclidean Skew-Adjoint Matrices & Matrix-Exponential Flows -/

section SkewSignedAndExp

/-- Matrix `A` is skew-adjoint with respect to `Matrix.diagonal ε` if
`Aᵀ * Matrix.diagonal ε + Matrix.diagonal ε * A = 0`. -/
def IsSkewSignedMatrix {m : ℕ} (ε : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Aᵀ * Matrix.diagonal ε + Matrix.diagonal ε * A = 0

/-- Definitional unfolding of `PseudoEuclidean.IsSkewSignedMatrix`. -/
theorem isSkewSignedMatrix_def {m : ℕ} (ε : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    IsSkewSignedMatrix ε A = (Aᵀ * Matrix.diagonal ε + Matrix.diagonal ε * A = 0) := by
  rfl

/-- Equivalence unfolding `PseudoEuclidean.IsSkewSignedMatrix`. -/
@[simp, grind =]
theorem isSkewSignedMatrix_iff {m : ℕ} {ε : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} :
    IsSkewSignedMatrix ε A ↔ Aᵀ * Matrix.diagonal ε + Matrix.diagonal ε * A = 0 := by
  exact Iff.rfl

/-- Entrywise characterization `ε j * A j i + ε i * A i j = 0` matching `(Aᵀ E + E A)_{ij} = 0`. -/
theorem isSkewSignedMatrix_iff_entry {m : ℕ} {ε : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} :
    IsSkewSignedMatrix ε A ↔ ∀ i j : Fin m, ε j * A j i + ε i * A i j = 0 := by
  rw [isSkewSignedMatrix_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

/-- Symmetric entrywise characterization `ε i * A i j + ε j * A j i = 0` of
`IsSkewSignedMatrix`. -/
theorem isSkewSignedMatrix_iff_entry' {m : ℕ} {ε : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ} :
    IsSkewSignedMatrix ε A ↔ ∀ i j : Fin m, ε i * A i j + ε j * A j i = 0 := by
  rw [isSkewSignedMatrix_iff_entry]
  exact ⟨fun h i j ↦ by linarith [h i j], fun h i j ↦ by linarith [h i j]⟩

/-- Entrywise skew-symmetry identity `ε i * A i j + ε j * A j i = 0`. -/
theorem IsSkewSignedMatrix.entry_add_eq_zero {m : ℕ} {ε : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsSkewSignedMatrix ε A) (i j : Fin m) :
    ε i * A i j + ε j * A j i = 0 :=
  isSkewSignedMatrix_iff_entry'.mp hA i j

/-- Diagonal entries of a skew-adjoint matrix with respect to a causal sign vector vanish. -/
theorem IsSkewSignedMatrix.diag_eq_zero {m : ℕ} {ε : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsSkewSignedMatrix ε A) (hε : IsCausalSignVec ε) (i : Fin m) : A i i = 0 := by
  have hdiag := hA.entry_add_eq_zero i i
  have hmul : ε i * A i i = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (hε.ne_zero i)

/-- The zero matrix is skew-adjoint with respect to any diagonal weights `ε`. -/
theorem isSkewSignedMatrix_zero {m : ℕ} (ε : Fin m → ℝ) :
    IsSkewSignedMatrix ε (0 : Matrix (Fin m) (Fin m) ℝ) := by
  simp [isSkewSignedMatrix_iff]

/-- Closure of `IsSkewSignedMatrix` under matrix addition. -/
theorem IsSkewSignedMatrix.add {m : ℕ} {ε : Fin m → ℝ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsSkewSignedMatrix ε A) (hB : IsSkewSignedMatrix ε B) :
    IsSkewSignedMatrix ε (A + B) := by
  rw [isSkewSignedMatrix_iff_entry'] at hA hB ⊢
  intro i j
  simp only [Matrix.add_apply]
  linarith [hA i j, hB i j]

/-- Closure of `IsSkewSignedMatrix` under matrix negation. -/
theorem IsSkewSignedMatrix.neg {m : ℕ} {ε : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsSkewSignedMatrix ε A) : IsSkewSignedMatrix ε (-A) := by
  rw [isSkewSignedMatrix_iff_entry'] at hA ⊢
  intro i j
  simp only [Matrix.neg_apply]
  linarith [hA i j]

/-- Closure of `IsSkewSignedMatrix` under matrix subtraction. -/
theorem IsSkewSignedMatrix.sub {m : ℕ} {ε : Fin m → ℝ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsSkewSignedMatrix ε A) (hB : IsSkewSignedMatrix ε B) :
    IsSkewSignedMatrix ε (A - B) := by
  simpa [sub_eq_add_neg] using hA.add hB.neg

/-- Closure of `IsSkewSignedMatrix` under real scalar multiplication. -/
theorem IsSkewSignedMatrix.smul {m : ℕ} {ε : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsSkewSignedMatrix ε A) (c : ℝ) : IsSkewSignedMatrix ε (c • A) := by
  rw [isSkewSignedMatrix_iff_entry'] at hA ⊢
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  linear_combination c * hA i j

/-- Lie-subalgebra closure of `IsSkewSignedMatrix` under matrix commutator `A * B - B * A`. -/
theorem IsSkewSignedMatrix.commutator {m : ℕ} {ε : Fin m → ℝ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsSkewSignedMatrix ε A) (hB : IsSkewSignedMatrix ε B) :
    IsSkewSignedMatrix ε (A * B - B * A) := by
  rw [isSkewSignedMatrix_iff] at hA hB ⊢
  have hAt : Aᵀ * Matrix.diagonal ε = -(Matrix.diagonal ε * A) := eq_neg_of_add_eq_zero_left hA
  have hBt : Bᵀ * Matrix.diagonal ε = -(Matrix.diagonal ε * B) := eq_neg_of_add_eq_zero_left hB
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul, mul_sub,
    Matrix.mul_assoc Bᵀ, hAt, Matrix.mul_assoc Aᵀ, hBt]
  simp only [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hAt, hBt, neg_neg]
  abel

/-- Equivalence between skew-symmetry for `signedInner ε` and `IsSkewSignedMatrix ε A`. -/
theorem signedInner_mulVec_add_iff_isSkewSignedMatrix {m : ℕ} {ε : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} :
    (∀ u v : Fin m → ℝ, signedInner ε (A *ᵥ u) v + signedInner ε u (A *ᵥ v) = 0) ↔
      IsSkewSignedMatrix ε A := by
  rw [isSkewSignedMatrix_iff_entry']
  constructor
  · intro h i j
    have hij := h (Pi.single j 1) (Pi.single i 1)
    have h1 : signedInner ε (A *ᵥ Pi.single j 1) (Pi.single i 1) = ε i * A i j := by
      rw [signedInner_apply, Finset.sum_eq_single i]
      · rw [Matrix.mulVec_single_one]
        simp [Matrix.col_apply]
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have h2 : signedInner ε (Pi.single j 1) (A *ᵥ Pi.single i 1) = ε j * A j i := by
      rw [signedInner_apply, Finset.sum_eq_single j]
      · rw [Matrix.mulVec_single_one]
        simp [Matrix.col_apply]
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    linarith
  · intro hA u v
    simp only [signedInner_apply, Matrix.mulVec, dotProduct]
    have hleft :
        ∑ i : Fin m, ε i * (∑ j : Fin m, A i j * u j) * v i =
          ∑ i : Fin m, ∑ j : Fin m, ε i * A i j * u j * v i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc
      (∑ i : Fin m, ε i * (∑ j : Fin m, A i j * u j) * v i) +
          ∑ j : Fin m, ε j * u j * ∑ i : Fin m, A j i * v i
        = (∑ i : Fin m, ∑ j : Fin m, ε i * A i j * u j * v i) +
            ∑ j : Fin m, ∑ i : Fin m, ε j * A j i * u j * v i := by
          rw [hleft]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin m, ∑ j : Fin m, (ε i * A i j + ε j * A j i) * u j * v i := by
          rw [Finset.sum_comm (f := fun j i ↦ ε j * A j i * u j * v i), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by simp [hA]

/-- Matrix-exponential one-parameter subgroup `t ↦ exp(t • A)` generated by any matrix `A`
(acting by `ε`-isometries whenever `IsSkewSignedMatrix ε A`). -/
noncomputable def expSignedIsometry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  NormedSpace.exp (t • A)

/-- Definitional unfolding of `PseudoEuclidean.expSignedIsometry`. -/
theorem expSignedIsometry_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    expSignedIsometry A t = NormedSpace.exp (t • A) := by
  rfl

@[simp]
theorem expSignedIsometry_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    expSignedIsometry A 0 = 1 := by
  simp [expSignedIsometry_def]

/-- Additive one-parameter subgroup law `exp((s + t) A) = exp(s A) * exp(t A)`. -/
theorem expSignedIsometry_add {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (s t : ℝ) :
    expSignedIsometry A (s + t) = expSignedIsometry A s * expSignedIsometry A t := by
  rw [expSignedIsometry_def, expSignedIsometry_def, expSignedIsometry_def, add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) ((Commute.refl A).smul_left s |>.smul_right t)

/-- Right inverse identity `exp(t A) * exp(-t A) = 1`. -/
theorem expSignedIsometry_mul_neg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    expSignedIsometry A t * expSignedIsometry A (-t) = 1 := by
  rw [← expSignedIsometry_add, add_neg_cancel, expSignedIsometry_zero]

/-- Reversal symmetry `exp(t (-A)) = exp((-t) A)`. -/
theorem expSignedIsometry_neg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    expSignedIsometry (-A) t = expSignedIsometry A (-t) := by
  simp only [expSignedIsometry_def, smul_neg, neg_smul]

/-- Commuting generators produce commuting matrix exponentials at all flow times. -/
theorem commute_expSignedIsometry_of_commute {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (h : Commute A B) (s t : ℝ) : Commute (expSignedIsometry A s) (expSignedIsometry B t) := by
  change expSignedIsometry A s * expSignedIsometry B t =
    expSignedIsometry B t * expSignedIsometry A s
  have hst : Commute (s • A) (t • B) := h.smul_left s |>.smul_right t
  rw [expSignedIsometry_def, expSignedIsometry_def, ← Matrix.exp_add_of_commute _ _ hst, add_comm,
    Matrix.exp_add_of_commute _ _ hst.symm]

/-- Time derivative `(d/dt) exp(t A) = exp(t A) * A` in the $L^2$-operator matrix norm. -/
theorem hasDerivAt_expSignedIsometry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (expSignedIsometry A) (expSignedIsometry A t * A) t :=
  hasDerivAt_exp_smul_const A t

private lemma hasDerivAt_matrix_entry {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin m) ℝ} {t : ℝ} (hM : HasDerivAt M B t) (i j : Fin m) :
    HasDerivAt (fun s ↦ M s i j) (B i j) t := by
  let proj : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    ((LinearMap.proj j : (Fin m → ℝ) →ₗ[ℝ] ℝ).comp
      (LinearMap.proj i : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ))).toContinuousLinearMap
  exact proj.hasFDerivAt.comp_hasDerivAt t hM

private lemma hasDerivAt_mulVec_of_hasDerivAt {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin m) ℝ} {t : ℝ} (hM : HasDerivAt M B t) (p : Fin m → ℝ) :
    HasDerivAt (fun s ↦ M s *ᵥ p) (B *ᵥ p) t := by
  let evalP : Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
    ({ toFun := fun N ↦ N *ᵥ p
       map_add' := fun N₁ N₂ ↦ Matrix.add_mulVec N₁ N₂ p
       map_smul' := fun r N ↦ Matrix.smul_mulVec r N p } :
      Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ)).toContinuousLinearMap
  exact evalP.hasFDerivAt.comp_hasDerivAt t hM

/-- Orbit time-derivative `(d/ds)|_{s=t} (exp(s A) *ᵥ p) = (A * exp(t A)) *ᵥ p`. -/
theorem hasDerivAt_expSignedIsometry_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ expSignedIsometry A s *ᵥ p) ((A * expSignedIsometry A t) *ᵥ p) t :=
  hasDerivAt_mulVec_of_hasDerivAt (hasDerivAt_exp_smul_const' A t) p

/-- Orbit initial velocity `(d/ds)|_{s=0} (exp(s A) *ᵥ p) = A *ᵥ p`. -/
theorem hasDerivAt_expSignedIsometry_mulVec_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) :
    HasDerivAt (fun s ↦ expSignedIsometry A s *ᵥ p) (A *ᵥ p) 0 := by
  simpa using hasDerivAt_expSignedIsometry_mulVec A p 0

/-- Preservation of `signedInner ε` along the matrix-exponential flow of any skew-signed matrix. -/
theorem signedInner_expSignedIsometry_mulVec {m : ℕ} {ε : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsSkewSignedMatrix ε A) (t : ℝ) (u v : Fin m → ℝ) :
    signedInner ε (expSignedIsometry A t *ᵥ u) (expSignedIsometry A t *ᵥ v) =
      signedInner ε u v := by
  let g : ℝ → ℝ := fun s ↦
    signedInner ε (expSignedIsometry A s *ᵥ u) (expSignedIsometry A s *ᵥ v)
  have hg' : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hu := hasDerivAt_expSignedIsometry_mulVec A u s
    have hv := hasDerivAt_expSignedIsometry_mulVec A v s
    rw [← Matrix.mulVec_mulVec] at hu hv
    have hsum := signedInner_mulVec_add_iff_isSkewSignedMatrix.mpr hA
      (expSignedIsometry A s *ᵥ u) (expSignedIsometry A s *ᵥ v)
    have hd := hasDerivAt_signedInner ε hu hv
    rwa [hsum] at hd
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg' s).differentiableAt) (fun s ↦ (hg' s).deriv) t 0
  simpa [g] using hconst

private lemma transpose_mul_diagonal_mul_apply_eq_signedInner {m : ℕ} (ε : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (Mᵀ * Matrix.diagonal ε * M) i j =
      signedInner ε (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1) := by
  rw [Matrix.mul_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, signedInner_apply, Matrix.col_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Matrix-level pseudo-orthogonal invariance `(exp(t A))ᵀ * diag(ε) * exp(t A) = diag(ε)` for any
`IsSkewSignedMatrix ε A`. -/
theorem transpose_mul_diagonal_mul_expSignedIsometry {m : ℕ} {ε : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsSkewSignedMatrix ε A) (t : ℝ) :
    (expSignedIsometry A t)ᵀ * Matrix.diagonal ε * expSignedIsometry A t =
      Matrix.diagonal ε := by
  ext i j
  rw [transpose_mul_diagonal_mul_apply_eq_signedInner, signedInner_expSignedIsometry_mulVec hA]
  have h1 := transpose_mul_diagonal_mul_apply_eq_signedInner ε (1 : Matrix (Fin m) (Fin m) ℝ) i j
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec] at h1
  exact h1.symm

private lemma contDiff_expSignedIsometry_uncurry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × (Fin m → ℝ) ↦ expSignedIsometry A q.1 *ᵥ q.2) := by
  have hexp : ContDiff ℝ ∞
      (NormedSpace.exp : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) := by
    rw [contDiff_iff_contDiffAt]
    intro M
    exact (NormedSpace.exp_analytic M).contDiffAt
  have hmat : ContDiff ℝ ∞ (fun q : ℝ × (Fin m → ℝ) ↦ expSignedIsometry A q.1) :=
    hexp.comp (contDiff_fst.smul contDiff_const)
  have hentry : ∀ i j : Fin m,
      ContDiff ℝ ∞ (fun q : ℝ × (Fin m → ℝ) ↦ expSignedIsometry A q.1 i j) := fun i j ↦ by
    let proj : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
      ((LinearMap.proj j : (Fin m → ℝ) →ₗ[ℝ] ℝ).comp
        (LinearMap.proj i : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] (Fin m → ℝ))).toContinuousLinearMap
    exact proj.contDiff.comp hmat
  rw [contDiff_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun j _ ↦
    (hentry i j).mul ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp contDiff_snd)

/-- The matrix-exponential flow `(t, p) ↦ exp(t A) *ᵥ p` for any matrix `A`, packaged as a
canonical Mathlib `_root_.Flow ℝ (Fin m → ℝ)` (preserving `signedInner ε` when
`IsSkewSignedMatrix ε A`). -/
noncomputable def expSignedFlow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    _root_.Flow ℝ (Fin m → ℝ) where
  toFun t p := expSignedIsometry A t *ᵥ p
  cont' := (contDiff_expSignedIsometry_uncurry A).continuous
  map_add' s t p := by
    rw [expSignedIsometry_add, Matrix.mulVec_mulVec]
  map_zero' p := by simp

@[simp, grind =]
theorem expSignedFlow_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (p : Fin m → ℝ) :
    expSignedFlow A t p = expSignedIsometry A t *ᵥ p := by
  rfl

/-- Joint $C^\infty$ manifold smoothness of `(t, p) ↦ expSignedFlow A t p`. -/
theorem contMDiff_expSignedFlow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin m → ℝ)) 𝓘(ℝ, Fin m → ℝ) ∞
      (Function.uncurry (expSignedFlow A)) :=
  (contDiff_expSignedIsometry_uncurry A).comp_contMDiff
    (contMDiff_fst.prodMk_space contMDiff_snd)

/-- Time-`t` slice of `expSignedFlow A` as a $C^\infty$ self-diffeomorphism of `Fin m → ℝ`. -/
noncomputable def expSignedDiffeomorph {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (Fin m → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin m → ℝ), 𝓘(ℝ, Fin m → ℝ)⟯ (Fin m → ℝ) where
  toEquiv := (expSignedFlow A).toHomeomorph t |>.toEquiv
  contMDiff_toFun :=
    (contMDiff_expSignedFlow A).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun :=
    (contMDiff_expSignedFlow A).comp (contMDiff_const.prodMk contMDiff_id)

@[simp, grind =]
theorem expSignedDiffeomorph_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (p : Fin m → ℝ) :
    expSignedDiffeomorph A t p = expSignedIsometry A t *ᵥ p := by
  rfl

@[simp, grind =]
theorem expSignedDiffeomorph_symm_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (p : Fin m → ℝ) :
    (expSignedDiffeomorph A t).symm p = expSignedIsometry A (-t) *ᵥ p := by
  rfl

/-- Additive homomorphism from `ℝ` into the group of $C^\infty$ self-diffeomorphisms of
`Fin m → ℝ` generated by `expSignedIsometry A`. -/
noncomputable def expSignedDiffeomorphHom {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ℝ →+ Additive ((Fin m → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin m → ℝ), 𝓘(ℝ, Fin m → ℝ)⟯ (Fin m → ℝ)) where
  toFun t := Additive.ofMul (expSignedDiffeomorph A t)
  map_zero' := Additive.toMul.injective <| Diffeomorph.ext fun p ↦ by simp
  map_add' s t := Additive.toMul.injective <| Diffeomorph.ext fun p ↦ by
    simp [expSignedIsometry_add, Matrix.mulVec_mulVec]

@[simp]
theorem toMul_expSignedDiffeomorphHom {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (expSignedDiffeomorphHom A t).toMul = expSignedDiffeomorph A t := by
  rfl

/-- Identification of `expSignedFlow A` with TauCeti's `ContinuousLinearMap.flow` of the
bounded linear operator `p ↦ A *ᵥ p`. -/
theorem expSignedFlow_eq_continuousLinearMap_flow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    expSignedFlow A = (A.mulVecLin.toContinuousLinearMap).flow := by
  let T : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := A.mulVecLin.toContinuousLinearMap
  ext t p
  have hT_deriv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ NormedSpace.exp ((-u) • T))
        (-(NormedSpace.exp ((-s) • T) * T)) s := fun s ↦ by
    have hneg : HasDerivAt (fun u : ℝ ↦ (-u : ℝ)) (-1) s := (hasDerivAt_id s).neg
    have hcomp := (hasDerivAt_exp_smul_const (𝕂 := ℝ) T (-s)).scomp s hneg
    simpa [Function.comp_def, smul_neg, neg_smul, mul_neg] using hcomp
  let g : ℝ → Fin m → ℝ := fun u ↦ NormedSpace.exp ((-u) • T) (expSignedIsometry A u *ᵥ p)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hv : HasDerivAt (fun u ↦ expSignedIsometry A u *ᵥ p)
        (T (expSignedIsometry A s *ᵥ p)) s := by
      simpa [T, Matrix.mulVec_mulVec] using hasDerivAt_expSignedIsometry_mulVec A p s
    have hd := (hT_deriv s).clm_apply hv
    have hzero : (-(NormedSpace.exp ((-s) • T) * T)) (expSignedIsometry A s *ᵥ p) +
        NormedSpace.exp ((-s) • T) (T (expSignedIsometry A s *ᵥ p)) = 0 := by
      simp [ContinuousLinearMap.mul_def]
    rwa [hzero] at hd
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hinv : T.flow t (g t) = T.flow t p := by
    rw [hconst]
    simp [g]
  have hflow_cancel : T.flow t (g t) = expSignedIsometry A t *ᵥ p := by
    dsimp only [g]
    rw [← ContinuousLinearMap.flow_apply T (-t) (expSignedIsometry A t *ᵥ p),
      ← T.flow.map_add, add_neg_cancel, T.flow.map_zero]
    rfl
  rw [expSignedFlow_apply, ← hflow_cancel, hinv]

/-- The infinitesimal generator of `(p, t) ↦ exp(t A) *ᵥ p` at `p` is `A *ᵥ p`. -/
@[simp]
theorem oneParamGenerator_expSignedIsometry_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) :
    oneParamGenerator (fun q t ↦ expSignedIsometry A t *ᵥ q) p = A *ᵥ p :=
  (hasDerivAt_expSignedIsometry_mulVec_zero A p).oneParamGenerator_eq

end SkewSignedAndExp

/-! ### 3. Pseudo-Euclidean Killing Equation, Koszul Vanishing & Affine Classification -/

section KillingClassification

/-- Coordinate Lie derivative of a general smooth coordinate metric `g` along a vector field `W`:
`(L_W g)_{ij}(p) = ∑_k (∂_k g_{ij}(p) W_k(p) + g_{ik}(p) ∂_j W_k(p) + g_{kj}(p) ∂_i W_k(p))`. -/
noncomputable def curvedMetricLieDeriv {m : ℕ}
    (g : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (W : (Fin m → ℝ) → Fin m → ℝ) (p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∑ k : Fin m, coordPartialScalar k (fun q ↦ g q i j) p * W p k +
      ∑ k : Fin m, g p i k * coordPartialScalar j (fun q ↦ W q k) p +
      ∑ k : Fin m, g p k j * coordPartialScalar i (fun q ↦ W q k) p

/-- Definitional unfolding of `PseudoEuclidean.curvedMetricLieDeriv`. -/
theorem curvedMetricLieDeriv_def {m : ℕ}
    (g : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (W : (Fin m → ℝ) → Fin m → ℝ) (p : Fin m → ℝ) :
    curvedMetricLieDeriv g W p =
      Matrix.of fun i j ↦
        ∑ k : Fin m, coordPartialScalar k (fun q ↦ g q i j) p * W p k +
          ∑ k : Fin m, g p i k * coordPartialScalar j (fun q ↦ W q k) p +
          ∑ k : Fin m, g p k j * coordPartialScalar i (fun q ↦ W q k) p := by
  rfl

@[simp, grind =]
theorem curvedMetricLieDeriv_apply {m : ℕ}
    (g : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (W : (Fin m → ℝ) → Fin m → ℝ) (p : Fin m → ℝ) (i j : Fin m) :
    curvedMetricLieDeriv g W p i j =
      ∑ k : Fin m, coordPartialScalar k (fun q ↦ g q i j) p * W p k +
        ∑ k : Fin m, g p i k * coordPartialScalar j (fun q ↦ W q k) p +
        ∑ k : Fin m, g p k j * coordPartialScalar i (fun q ↦ W q k) p := by
  rfl

/-- Pointwise Lie derivative `(L_W g_ε)_{ij}(p) = ε_i ∂_j W_i(p) + ε_j ∂_i W_j(p)` of the constant
pseudo-Euclidean metric `Matrix.diagonal ε` along a vector field `W : (Fin m → ℝ) → Fin m → ℝ`. -/
noncomputable def lieDerivSignedMetric {m : ℕ} (ε : Fin m → ℝ)
    (W : (Fin m → ℝ) → Fin m → ℝ) (p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ε i * coordPartialScalar j (fun q ↦ W q i) p +
      ε j * coordPartialScalar i (fun q ↦ W q j) p

/-- Definitional unfolding of `PseudoEuclidean.lieDerivSignedMetric`. -/
theorem lieDerivSignedMetric_def {m : ℕ} (ε : Fin m → ℝ) (W : (Fin m → ℝ) → Fin m → ℝ)
    (p : Fin m → ℝ) :
    lieDerivSignedMetric ε W p =
      Matrix.of fun i j ↦
        ε i * coordPartialScalar j (fun q ↦ W q i) p +
          ε j * coordPartialScalar i (fun q ↦ W q j) p := by
  rfl

@[simp, grind =]
theorem lieDerivSignedMetric_apply {m : ℕ} (ε : Fin m → ℝ) (W : (Fin m → ℝ) → Fin m → ℝ)
    (p : Fin m → ℝ) (i j : Fin m) :
    lieDerivSignedMetric ε W p i j =
      ε i * coordPartialScalar j (fun q ↦ W q i) p +
        ε j * coordPartialScalar i (fun q ↦ W q j) p := by
  rfl

/-- In Cartesian pseudo-Euclidean coordinates where `g(p) = Matrix.diagonal ε` is constant
(`g_{ij,k} = 0`), `curvedMetricLieDeriv` reduces identically to `lieDerivSignedMetric`. -/
theorem curvedMetricLieDeriv_const_diagonal_eq_lieDerivSignedMetric {m : ℕ}
    (ε : Fin m → ℝ) (W : (Fin m → ℝ) → Fin m → ℝ) (p : Fin m → ℝ) :
    curvedMetricLieDeriv (fun _ ↦ Matrix.diagonal ε) W p = lieDerivSignedMetric ε W p := by
  ext i j
  rw [curvedMetricLieDeriv_apply, lieDerivSignedMetric_apply]
  have h0 : (∑ k : Fin m, coordPartialScalar k (fun _ ↦ Matrix.diagonal ε i j) p * W p k) = 0 := by
    simp
  have h1 : (∑ k : Fin m, Matrix.diagonal ε i k * coordPartialScalar j (fun q ↦ W q k) p) =
      ε i * coordPartialScalar j (fun q ↦ W q i) p := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Matrix.diagonal_apply_ne _ hki.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ k : Fin m, Matrix.diagonal ε k j * coordPartialScalar i (fun q ↦ W q k) p) =
      ε j * coordPartialScalar i (fun q ↦ W q j) p := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Matrix.diagonal_apply_ne _ hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [h0, zero_add, h1, h2]

/-- Symmetry `lieDerivSignedMetric ε W p i j = lieDerivSignedMetric ε W p j i`. -/
theorem lieDerivSignedMetric_comm {m : ℕ} (ε : Fin m → ℝ) (W : (Fin m → ℝ) → Fin m → ℝ)
    (p : Fin m → ℝ) (i j : Fin m) :
    lieDerivSignedMetric ε W p i j = lieDerivSignedMetric ε W p j i := by
  simp [add_comm]

/-- Matrix symmetry of `lieDerivSignedMetric ε W p`. -/
theorem isSymm_lieDerivSignedMetric {m : ℕ} (ε : Fin m → ℝ) (W : (Fin m → ℝ) → Fin m → ℝ)
    (p : Fin m → ℝ) : (lieDerivSignedMetric ε W p).IsSymm :=
  Matrix.IsSymm.ext_iff.mpr fun i j ↦ lieDerivSignedMetric_comm ε W p j i

/-- A $C^1$ vector field `W : (Fin m → ℝ) → Fin m → ℝ` is a Killing vector field on
$E_\varepsilon^m$ if `lieDerivSignedMetric ε W p = 0` at every `p`. -/
def IsKillingVecField {m : ℕ} (ε : Fin m → ℝ) (W : (Fin m → ℝ) → Fin m → ℝ) : Prop :=
  ContDiff ℝ 1 W ∧ ∀ p : Fin m → ℝ, lieDerivSignedMetric ε W p = 0

/-- Equivalence between `IsKillingVecField` and vanishing of `curvedMetricLieDeriv` on the
Cartesian pseudo-Euclidean metric `fun _ ↦ Matrix.diagonal ε`. -/
theorem isKillingVecField_iff_curvedMetricLieDeriv_eq_zero {m : ℕ} (ε : Fin m → ℝ)
    (W : (Fin m → ℝ) → Fin m → ℝ) :
    IsKillingVecField ε W ↔
      ContDiff ℝ 1 W ∧
        ∀ p : Fin m → ℝ, curvedMetricLieDeriv (fun _ ↦ Matrix.diagonal ε) W p = 0 := by
  simp only [IsKillingVecField, curvedMetricLieDeriv_const_diagonal_eq_lieDerivSignedMetric]

/-- Definitional unfolding of `PseudoEuclidean.IsKillingVecField`. -/
theorem isKillingVecField_def {m : ℕ} (ε : Fin m → ℝ) (W : (Fin m → ℝ) → Fin m → ℝ) :
    IsKillingVecField ε W =
      (ContDiff ℝ 1 W ∧ ∀ p : Fin m → ℝ, lieDerivSignedMetric ε W p = 0) := by
  rfl

/-- Equivalence unfolding `PseudoEuclidean.IsKillingVecField`. -/
theorem isKillingVecField_iff {m : ℕ} {ε : Fin m → ℝ} {W : (Fin m → ℝ) → Fin m → ℝ} :
    IsKillingVecField ε W ↔
      ContDiff ℝ 1 W ∧ ∀ p : Fin m → ℝ, lieDerivSignedMetric ε W p = 0 := by
  exact Iff.rfl

/-- $C^1$ regularity of a Killing vector field. -/
theorem IsKillingVecField.contDiff {m : ℕ} {ε : Fin m → ℝ} {W : (Fin m → ℝ) → Fin m → ℝ}
    (hW : IsKillingVecField ε W) : ContDiff ℝ 1 W :=
  hW.1

/-- Vanishing of `lieDerivSignedMetric` at every point for a Killing vector field. -/
theorem IsKillingVecField.lieDerivSignedMetric_eq_zero {m : ℕ} {ε : Fin m → ℝ}
    {W : (Fin m → ℝ) → Fin m → ℝ} (hW : IsKillingVecField ε W) (p : Fin m → ℝ) :
    lieDerivSignedMetric ε W p = 0 :=
  hW.2 p

/-- Entrywise coordinate-partial characterization of `IsKillingVecField`. -/
theorem isKillingVecField_iff_coordPartialScalar {m : ℕ} {ε : Fin m → ℝ}
    {W : (Fin m → ℝ) → Fin m → ℝ} :
    IsKillingVecField ε W ↔
      ContDiff ℝ 1 W ∧
        ∀ (p : Fin m → ℝ) (i j : Fin m),
          ε i * coordPartialScalar j (fun q ↦ W q i) p +
            ε j * coordPartialScalar i (fun q ↦ W q j) p = 0 := by
  rw [isKillingVecField_iff]
  refine and_congr_right' <| forall_congr' fun p ↦ ?_
  rw [← Matrix.ext_iff]
  simp

/-- The zero vector field is a Killing vector field. -/
theorem isKillingVecField_zero {m : ℕ} (ε : Fin m → ℝ) :
    IsKillingVecField ε (0 : (Fin m → ℝ) → Fin m → ℝ) :=
  ⟨contDiff_const, fun p ↦ by ext i j; simp⟩

/-- Every constant translation vector field `p ↦ v₀` is a Killing vector field. -/
theorem isKillingVecField_const {m : ℕ} (ε : Fin m → ℝ) (v₀ : Fin m → ℝ) :
    IsKillingVecField ε (fun _ ↦ v₀) :=
  ⟨contDiff_const, fun p ↦ by ext i j; simp⟩

private lemma differentiableAt_slice_of_contDiff_one {m : ℕ} {W : (Fin m → ℝ) → Fin m → ℝ}
    (hW : ContDiff ℝ 1 W) (p : Fin m → ℝ) (i j : Fin m) :
    DifferentiableAt ℝ (fun t ↦ W (Function.update p j t) i) (p j) := by
  have hWi : Differentiable ℝ (fun q ↦ W q i) :=
    (contDiff_pi.mp hW i).differentiable one_ne_zero
  have hfp : HasFDerivAt (fun q ↦ W q i) (fderiv ℝ (fun q ↦ W q i) p)
      (Function.update p j (p j)) := by
    simpa [Function.update_eq_self] using (hWi p).hasFDerivAt
  exact (hfp.comp_hasDerivAt (p j) (hasDerivAt_update_self p j)).differentiableAt

/-- Real vector-space closure of `IsKillingVecField` under addition. -/
theorem IsKillingVecField.add {m : ℕ} {ε : Fin m → ℝ} {W₁ W₂ : (Fin m → ℝ) → Fin m → ℝ}
    (h₁ : IsKillingVecField ε W₁) (h₂ : IsKillingVecField ε W₂) :
    IsKillingVecField ε (W₁ + W₂) := by
  rw [isKillingVecField_iff_coordPartialScalar] at h₁ h₂ ⊢
  refine ⟨h₁.1.add h₂.1, fun p i j ↦ ?_⟩
  simp only [Pi.add_apply]
  rw [coordPartialScalar_add (differentiableAt_slice_of_contDiff_one h₁.1 p i j)
      (differentiableAt_slice_of_contDiff_one h₂.1 p i j),
    coordPartialScalar_add (differentiableAt_slice_of_contDiff_one h₁.1 p j i)
      (differentiableAt_slice_of_contDiff_one h₂.1 p j i)]
  linarith [h₁.2 p i j, h₂.2 p i j]

/-- Closure of `IsKillingVecField` under negation. -/
theorem IsKillingVecField.neg {m : ℕ} {ε : Fin m → ℝ} {W : (Fin m → ℝ) → Fin m → ℝ}
    (hW : IsKillingVecField ε W) : IsKillingVecField ε (-W) := by
  rw [isKillingVecField_iff_coordPartialScalar] at hW ⊢
  refine ⟨hW.1.neg, fun p i j ↦ ?_⟩
  simp only [Pi.neg_apply, coordPartialScalar_neg]
  linarith [hW.2 p i j]

/-- Closure of `IsKillingVecField` under subtraction. -/
theorem IsKillingVecField.sub {m : ℕ} {ε : Fin m → ℝ} {W₁ W₂ : (Fin m → ℝ) → Fin m → ℝ}
    (h₁ : IsKillingVecField ε W₁) (h₂ : IsKillingVecField ε W₂) :
    IsKillingVecField ε (W₁ - W₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Closure of `IsKillingVecField` under real scalar multiplication. -/
theorem IsKillingVecField.smul {m : ℕ} {ε : Fin m → ℝ} {W : (Fin m → ℝ) → Fin m → ℝ}
    (hW : IsKillingVecField ε W) (c : ℝ) : IsKillingVecField ε (c • W) := by
  rw [isKillingVecField_iff_coordPartialScalar] at hW ⊢
  refine ⟨hW.1.const_smul c, fun p i j ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, coordPartialScalar_smul]
  linear_combination c * hW.2 p i j

/-- Affine vector field `p ↦ v₀ + A *ᵥ p` on `Fin m → ℝ`. -/
def affineKillingVecField {m : ℕ} (v₀ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) : Fin m → ℝ :=
  v₀ + A *ᵥ p

/-- Definitional unfolding of `PseudoEuclidean.affineKillingVecField`. -/
theorem affineKillingVecField_def {m : ℕ} (v₀ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    affineKillingVecField v₀ A = fun p ↦ v₀ + A *ᵥ p := by
  rfl

@[simp, grind =]
theorem affineKillingVecField_apply {m : ℕ} (v₀ : Fin m → ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) : affineKillingVecField v₀ A p = v₀ + A *ᵥ p := by
  rfl

/-- Homogeneous linear vector field `p ↦ A *ᵥ p` on `Fin m → ℝ`. -/
def linearKillingVecField {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) :
    Fin m → ℝ :=
  A *ᵥ p

/-- Definitional unfolding of `PseudoEuclidean.linearKillingVecField`. -/
theorem linearKillingVecField_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    linearKillingVecField A = fun p ↦ A *ᵥ p := by
  rfl

@[simp, grind =]
theorem linearKillingVecField_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) :
    linearKillingVecField A p = A *ᵥ p := by
  rfl

@[simp]
theorem affineKillingVecField_zero_left {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    affineKillingVecField 0 A = linearKillingVecField A := by
  ext p i
  simp

@[simp]
theorem linearKillingVecField_eq_zero_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} :
    linearKillingVecField A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hj := congr_fun (congr_fun h (Pi.single j 1)) i
    simp only [linearKillingVecField_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Pi.zero_apply] at hj
    exact hj
  · rintro rfl
    ext p i
    simp

private lemma contDiff_affineKillingVecField {m : ℕ} {n : ℕ∞ω} (v₀ : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) : ContDiff ℝ n (affineKillingVecField v₀ A) := by
  rw [affineKillingVecField_def]
  refine contDiff_const.add ?_
  let linA : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin A).toContinuousLinearMap
  exact linA.contDiff

private lemma coordPartialScalar_mulVec_entry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (i j : Fin m) :
    coordPartialScalar j (fun q ↦ (A *ᵥ q) i) p = A i j := by
  let linAi : (Fin m → ℝ) →L[ℝ] ℝ :=
    ((LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ).comp (Matrix.mulVecLin A)).toContinuousLinearMap
  change coordPartialScalar j linAi p = A i j
  rw [coordPartialScalar_eq_fderiv_single linAi.differentiableAt j, linAi.fderiv]
  change (A *ᵥ Pi.single j 1) i = A i j
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

private lemma coordPartialScalar_affineKillingVecField_entry {m : ℕ} (v₀ : Fin m → ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (i j : Fin m) :
    coordPartialScalar j (fun q ↦ affineKillingVecField v₀ A q i) p = A i j := by
  have hconst : DifferentiableAt ℝ (fun t ↦ v₀ i) (p j) := differentiableAt_const (v₀ i)
  have hlin : DifferentiableAt ℝ (fun t ↦ (A *ᵥ Function.update p j t) i) (p j) :=
    differentiableAt_slice_of_contDiff_one (contDiff_affineKillingVecField 0 A) p i j
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)
  simp only [affineKillingVecField_apply, Pi.add_apply]
  rw [coordPartialScalar_add hconst hlin, coordPartialScalar_const, zero_add,
    coordPartialScalar_mulVec_entry]

/-- An affine vector field `affineKillingVecField v₀ A` is Killing iff `IsSkewSignedMatrix ε A`. -/
theorem isKillingVecField_affineKillingVecField_iff {m : ℕ} {ε : Fin m → ℝ} {v₀ : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} :
    IsKillingVecField ε (affineKillingVecField v₀ A) ↔ IsSkewSignedMatrix ε A := by
  rw [isKillingVecField_iff_coordPartialScalar, isSkewSignedMatrix_iff_entry']
  simp only [contDiff_affineKillingVecField v₀ A, true_and]
  refine ⟨fun h i j ↦ ?_, fun h p i j ↦ ?_⟩
  · have h0 := h 0 i j
    rwa [coordPartialScalar_affineKillingVecField_entry,
      coordPartialScalar_affineKillingVecField_entry] at h0
  · rw [coordPartialScalar_affineKillingVecField_entry,
      coordPartialScalar_affineKillingVecField_entry]
    exact h i j

/-- A linear vector field `linearKillingVecField A` is Killing iff `IsSkewSignedMatrix ε A`. -/
theorem isKillingVecField_linearKillingVecField_iff {m : ℕ} {ε : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} :
    IsKillingVecField ε (linearKillingVecField A) ↔ IsSkewSignedMatrix ε A := by
  rw [← affineKillingVecField_zero_left, isKillingVecField_affineKillingVecField_iff]

/-- Differentiating a matrix curve `M` with `M 0 = 1`, `M'(0) = A`, and
`(M t)ᵀ diag(ε) M t = diag(ε)` at `t = 0` yields `IsSkewSignedMatrix ε A`. -/
theorem isSkewSignedMatrix_of_hasDerivAt_isometry {m : ℕ} {ε : Fin m → ℝ}
    {M : ℝ → Matrix (Fin m) (Fin m) ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hM0 : M 0 = 1) (hM : HasDerivAt M A 0)
    (hiso : ∀ t : ℝ, (M t)ᵀ * Matrix.diagonal ε * M t = Matrix.diagonal ε) :
    IsSkewSignedMatrix ε A := by
  rw [isSkewSignedMatrix_iff_entry]
  intro i j
  have hcol : ∀ b : Fin m,
      HasDerivAt (fun t ↦ M t *ᵥ Pi.single b 1) (A *ᵥ Pi.single b 1) 0 :=
    fun b ↦ hasDerivAt_mulVec_of_hasDerivAt hM (Pi.single b 1)
  have hd := hasDerivAt_signedInner ε (hcol i) (hcol j)
  have hconst_eq : (fun t ↦ signedInner ε (M t *ᵥ Pi.single i 1) (M t *ᵥ Pi.single j 1)) =
      fun _ ↦ Matrix.diagonal ε i j := by
    ext t
    rw [← transpose_mul_diagonal_mul_apply_eq_signedInner, hiso t]
  have hd0 : HasDerivAt
      (fun t ↦ signedInner ε (M t *ᵥ Pi.single i 1) (M t *ᵥ Pi.single j 1)) 0 0 := by
    rw [hconst_eq]
    exact hasDerivAt_const 0 (Matrix.diagonal ε i j)
  have hzero :
      signedInner ε (A *ᵥ Pi.single i 1) (M 0 *ᵥ Pi.single j 1) +
        signedInner ε (M 0 *ᵥ Pi.single i 1) (A *ᵥ Pi.single j 1) = 0 :=
    hd.unique hd0
  rw [hM0, Matrix.one_mulVec, Matrix.one_mulVec] at hzero
  have h1 : signedInner ε (A *ᵥ Pi.single i 1) (Pi.single j 1) = ε j * A j i := by
    rw [signedInner_apply, Finset.sum_eq_single j]
    · rw [Matrix.mulVec_single_one]
      simp [Matrix.col_apply]
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h2 : signedInner ε (Pi.single i 1) (A *ᵥ Pi.single j 1) = ε i * A i j := by
    rw [signedInner_apply, Finset.sum_eq_single i]
    · rw [Matrix.mulVec_single_one]
      simp [Matrix.col_apply]
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  linarith

/-- Differentiating an affine pseudo-Euclidean isometry flow `ψ(p, t) = c(t) + M(t) *ᵥ p` with
`c(0) = 0`, `M(0) = 1`, `c'(0) = v₀`, `M'(0) = A`, and `(M t)ᵀ diag(ε) M t = diag(ε)` yields
identity initial value, generator `affineKillingVecField v₀ A`, `IsSkewSignedMatrix ε A`, and
`IsKillingVecField ε (affineKillingVecField v₀ A)`. -/
theorem isKillingVecField_of_affineIsometryFlow {m : ℕ} {ε : Fin m → ℝ}
    {c : ℝ → Fin m → ℝ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {v₀ : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hc0 : c 0 = 0) (hM0 : M 0 = 1)
    (hc : HasDerivAt c v₀ 0) (hM : HasDerivAt M A 0)
    (hiso : ∀ t : ℝ, (M t)ᵀ * Matrix.diagonal ε * M t = Matrix.diagonal ε) :
    (∀ p : Fin m → ℝ, c 0 + M 0 *ᵥ p = p) ∧
      oneParamGenerator (fun p t ↦ c t + M t *ᵥ p) = affineKillingVecField v₀ A ∧
      IsSkewSignedMatrix ε A ∧
      IsKillingVecField ε (affineKillingVecField v₀ A) := by
  have hskew : IsSkewSignedMatrix ε A := isSkewSignedMatrix_of_hasDerivAt_isometry hM0 hM hiso
  refine ⟨fun p ↦ by simp [hc0, hM0], ?_, hskew,
    isKillingVecField_affineKillingVecField_iff.mpr hskew⟩
  ext p i
  have hgen := (hc.add (hasDerivAt_mulVec_of_hasDerivAt hM p)).oneParamGenerator_eq
  exact congr_fun hgen i

private lemma contDiff_one_coordPartialScalar_of_contDiff_two {m : ℕ}
    {f : (Fin m → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (b : Fin m) :
    ContDiff ℝ 1 (coordPartialScalar b f) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have heq : coordPartialScalar b f =
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))) (fderiv ℝ f q) := by
    ext q
    exact coordPartialScalar_eq_fderiv_single (hf.differentiable two_ne_zero q) b
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).contDiff.comp hfd

private lemma coordPartialScalar_coordPartialScalar_comm {m : ℕ}
    {f : (Fin m → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (a b : Fin m) (p : Fin m → ℝ) :
    coordPartialScalar a (coordPartialScalar b f) p =
      coordPartialScalar b (coordPartialScalar a f) p := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have second_eq : ∀ u v : Fin m → ℝ, ∀ i j : Fin m,
      u = Pi.single i 1 → v = Pi.single j 1 →
      coordPartialScalar i (coordPartialScalar j f) p =
        fderiv ℝ (fderiv ℝ f) p u v := fun u v i j hu hv ↦ by
    subst hu hv
    let ev : ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))
    have heq : coordPartialScalar j f = fun q ↦ ev (fderiv ℝ f q) := by
      ext q
      exact coordPartialScalar_eq_fderiv_single (hf.differentiable two_ne_zero q) j
    have hdiff_j : DifferentiableAt ℝ (coordPartialScalar j f) p :=
      (contDiff_one_coordPartialScalar_of_contDiff_two hf j).differentiable one_ne_zero p
    rw [coordPartialScalar_eq_fderiv_single hdiff_j i, heq]
    have hcomp : HasFDerivAt (fun q ↦ ev (fderiv ℝ f q)) (ev.comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      ev.hasFDerivAt.comp p (hdf p).hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [second_eq _ _ a b rfl rfl, second_eq _ _ b a rfl rfl]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single a 1) (Pi.single b 1)

/-- **Koszul second-derivative vanishing**: on a causal pseudo-Euclidean space `E_ε^m`, every
$C^2$ Killing vector field has identically zero second coordinate partial derivatives. -/
theorem coordPartialScalar_coordPartialScalar_eq_zero_of_isKillingVecField {m : ℕ}
    {ε : Fin m → ℝ} {W : (Fin m → ℝ) → Fin m → ℝ}
    (hε : IsCausalSignVec ε) (hW2 : ContDiff ℝ 2 W) (hK : IsKillingVecField ε W)
    (a b c : Fin m) (p : Fin m → ℝ) :
    coordPartialScalar a (coordPartialScalar b (fun q ↦ W q c)) p = 0 := by
  have hWc : ∀ i : Fin m, ContDiff ℝ 2 (fun q ↦ W q i) :=
    fun i ↦ contDiff_pi.mp hW2 i
  have hdiff_part : ∀ (k j i : Fin m),
      DifferentiableAt ℝ (fun t ↦ coordPartialScalar j (fun q ↦ W q i) (Function.update p k t))
        (p k) := fun k j i ↦ by
    have h1 := (contDiff_one_coordPartialScalar_of_contDiff_two (hWc i) j).differentiable
      one_ne_zero p
    have hfp : HasFDerivAt (coordPartialScalar j (fun q ↦ W q i))
        (fderiv ℝ (coordPartialScalar j (fun q ↦ W q i)) p) (Function.update p k (p k)) := by
      simpa [Function.update_eq_self] using h1.hasFDerivAt
    exact (hfp.comp_hasDerivAt (p k) (hasDerivAt_update_self p k)).differentiableAt
  have hkill_d : ∀ u v w : Fin m,
      ε w * coordPartialScalar u (coordPartialScalar v (fun q ↦ W q w)) p +
        ε v * coordPartialScalar u (coordPartialScalar w (fun q ↦ W q v)) p = 0 := fun u v w ↦ by
    have hfun : (fun q ↦ ε w * coordPartialScalar v (fun r ↦ W r w) q +
        ε v * coordPartialScalar w (fun r ↦ W r v) q) = fun _ ↦ 0 := by
      ext q
      exact isKillingVecField_iff_coordPartialScalar.mp hK |>.2 q w v
    have hd0 : coordPartialScalar u (fun _ : Fin m → ℝ ↦ (0 : ℝ)) p = 0 :=
      coordPartialScalar_const u 0 p
    rw [← hfun, coordPartialScalar_add
      ((hdiff_part u v w).const_mul (ε w)) ((hdiff_part u w v).const_mul (ε v)),
      coordPartialScalar_smul, coordPartialScalar_smul] at hd0
    exact hd0
  have h1 := hkill_d a b c
  have h2 := hkill_d b c a
  have h3 := hkill_d c a b
  rw [coordPartialScalar_coordPartialScalar_comm (hWc a) b c p,
    coordPartialScalar_coordPartialScalar_comm (hWc c) b a p] at h2
  rw [coordPartialScalar_coordPartialScalar_comm (hWc b) c a p] at h3
  have hmul : ε c * coordPartialScalar a (coordPartialScalar b (fun q ↦ W q c)) p = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left (hε.ne_zero c)

private lemma eq_const_of_forall_coordPartialScalar_eq_zero {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : Differentiable ℝ g) (h0 : ∀ (a : Fin m) (p : Fin m → ℝ), coordPartialScalar a g p = 0)
    (p : Fin m → ℝ) : g p = g 0 := by
  have hfd : ∀ q : Fin m → ℝ, fderiv ℝ g q = 0 := fun q ↦ by
    ext v
    rw [fderiv_apply_eq_sum_coordPartialScalar (hg q) v]
    simp [h0 _ q]
  exact is_const_of_fderiv_eq_zero hg hfd p 0

/-- Every $C^2$ Killing vector field `W` on a causal pseudo-Euclidean space `E_ε^m` equals
`affineKillingVecField (W 0) A`, where `A_{ij} = ∂_j W_i(0)` satisfies `IsSkewSignedMatrix ε A`. -/
theorem eq_affineKillingVecField_of_isKillingVecField {m : ℕ} {ε : Fin m → ℝ}
    {W : (Fin m → ℝ) → Fin m → ℝ}
    (hε : IsCausalSignVec ε) (hW2 : ContDiff ℝ 2 W) (hK : IsKillingVecField ε W) :
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ coordPartialScalar j (fun q ↦ W q i) 0
    IsSkewSignedMatrix ε A ∧ W = affineKillingVecField (W 0) A := by
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ coordPartialScalar j (fun q ↦ W q i) 0
  have hskew : IsSkewSignedMatrix ε A := by
    rw [isSkewSignedMatrix_iff_entry']
    intro i j
    simpa [A] using isKillingVecField_iff_coordPartialScalar.mp hK |>.2 0 i j
  refine ⟨hskew, ?_⟩
  ext p i
  have hWi : ContDiff ℝ 2 (fun q ↦ W q i) := contDiff_pi.mp hW2 i
  have hpart_const : ∀ (j : Fin m) (q : Fin m → ℝ),
      coordPartialScalar j (fun r ↦ W r i) q = A i j := fun j q ↦ by
    have hdiff_j : Differentiable ℝ (coordPartialScalar j (fun r ↦ W r i)) :=
      (contDiff_one_coordPartialScalar_of_contDiff_two hWi j).differentiable one_ne_zero
    exact eq_const_of_forall_coordPartialScalar_eq_zero hdiff_j
      (fun a r ↦ coordPartialScalar_coordPartialScalar_eq_zero_of_isKillingVecField
        hε hW2 hK a j i r) q
  let diffFun : (Fin m → ℝ) → ℝ := fun q ↦ W q i - affineKillingVecField (W 0) A q i
  have hdiff : Differentiable ℝ diffFun :=
    (hWi.differentiable two_ne_zero).sub
      ((contDiff_pi.mp (contDiff_affineKillingVecField (W 0) A) i).differentiable one_ne_zero)
  have hdiff_part : ∀ (a : Fin m) (q : Fin m → ℝ), coordPartialScalar a diffFun q = 0 :=
    fun a q ↦ by
      have hs1 := differentiableAt_slice_of_contDiff_one hK.contDiff q i a
      have hs2 := differentiableAt_slice_of_contDiff_one
        (contDiff_affineKillingVecField (W 0) A) q i a
      rw [coordPartialScalar_sub hs1 hs2, hpart_const a q,
        coordPartialScalar_affineKillingVecField_entry, sub_self]
  have hzero := eq_const_of_forall_coordPartialScalar_eq_zero hdiff hdiff_part p
  have h0 : diffFun 0 = 0 := by simp [diffFun]
  rw [h0] at hzero
  exact sub_eq_zero.mp hzero

private lemma affineKillingVecField_inj {m : ℕ} {v₁ v₂ : Fin m → ℝ}
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℝ}
    (h : affineKillingVecField v₁ A₁ = affineKillingVecField v₂ A₂) :
    v₁ = v₂ ∧ A₁ = A₂ := by
  have hv : v₁ = v₂ := by
    simpa using congr_fun h 0
  refine ⟨hv, ?_⟩
  subst hv
  ext i j
  have hj := congr_fun (congr_fun h (Pi.single j 1)) i
  simp only [affineKillingVecField_apply, Pi.add_apply, Matrix.mulVec_single_one,
    Matrix.col_apply] at hj
  linarith

/-- **Complete affine classification of $C^2$ Killing vector fields**: on a causal pseudo-Euclidean
space `E_ε^m`, a $C^2$ vector field `W` is Killing iff there exists a unique pair `(v₀, A)` with
`IsSkewSignedMatrix ε A` and `W = affineKillingVecField v₀ A`. -/
theorem isKillingVecField_iff_existsUnique_affine {m : ℕ} {ε : Fin m → ℝ}
    {W : (Fin m → ℝ) → Fin m → ℝ} (hε : IsCausalSignVec ε) (hW2 : ContDiff ℝ 2 W) :
    IsKillingVecField ε W ↔
      ∃! pair : (Fin m → ℝ) × Matrix (Fin m) (Fin m) ℝ,
        IsSkewSignedMatrix ε pair.2 ∧ W = affineKillingVecField pair.1 pair.2 := by
  constructor
  · intro hK
    obtain ⟨hskew, hW⟩ := eq_affineKillingVecField_of_isKillingVecField hε hW2 hK
    refine ⟨(W 0, Matrix.of fun i j ↦ coordPartialScalar j (fun q ↦ W q i) 0), ⟨hskew, hW⟩, ?_⟩
    rintro ⟨v', A'⟩ ⟨_, hW'⟩
    obtain ⟨hv, hA⟩ := affineKillingVecField_inj (hW'.symm.trans hW)
    exact Prod.ext hv hA
  · rintro ⟨⟨v₀, A⟩, ⟨hskew, rfl⟩, _⟩
    exact isKillingVecField_affineKillingVecField_iff.mpr hskew

/-- **Complete linear classification of origin-fixing $C^2$ Killing vector fields**: on a causal
pseudo-Euclidean space `E_ε^m`, a $C^2$ vector field `W` satisfies `IsKillingVecField ε W` and
`W 0 = 0` iff there exists a unique skew-signed matrix `A` with `W = linearKillingVecField A`. -/
theorem isKillingVecField_and_apply_zero_iff_existsUnique_linear {m : ℕ} {ε : Fin m → ℝ}
    {W : (Fin m → ℝ) → Fin m → ℝ} (hε : IsCausalSignVec ε) (hW2 : ContDiff ℝ 2 W) :
    (IsKillingVecField ε W ∧ W 0 = 0) ↔
      ∃! A : Matrix (Fin m) (Fin m) ℝ,
        IsSkewSignedMatrix ε A ∧ W = linearKillingVecField A := by
  constructor
  · rintro ⟨hK, h0⟩
    obtain ⟨hskew, hW⟩ := eq_affineKillingVecField_of_isKillingVecField hε hW2 hK
    rw [h0, affineKillingVecField_zero_left] at hW
    refine ⟨Matrix.of fun i j ↦ coordPartialScalar j (fun q ↦ W q i) 0, ⟨hskew, hW⟩, ?_⟩
    intro A' ⟨_, hW'⟩
    rw [← affineKillingVecField_zero_left] at hW hW'
    exact (affineKillingVecField_inj (hW'.symm.trans hW)).2
  · rintro ⟨A, ⟨hskew, rfl⟩, _⟩
    exact ⟨isKillingVecField_linearKillingVecField_iff.mpr hskew, by simp⟩

end KillingClassification

/-! ### 4. Vector-Field Lie Bracket & Neutral-Signature Non-Vacuity Witnesses -/

section LieBracketAndWitnesses

/-- Coordinate expansion of Mathlib's `VectorField.lieBracket ℝ X Y` on `Fin m → ℝ` for
differentiable vector fields `X` and `Y`. -/
theorem lieBracket_eq_sum_coordPartialScalar {m : ℕ} {X Y : (Fin m → ℝ) → Fin m → ℝ}
    {p : Fin m → ℝ} (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) (i : Fin m) :
    VectorField.lieBracket ℝ X Y p i =
      ∑ j : Fin m,
        (X p j * coordPartialScalar j (fun q ↦ Y q i) p -
          Y p j * coordPartialScalar j (fun q ↦ X q i) p) := by
  have hXi : DifferentiableAt ℝ (fun q ↦ X q i) p := (differentiableAt_pi.mp hX) i
  have hYi : DifferentiableAt ℝ (fun q ↦ Y q i) p := (differentiableAt_pi.mp hY) i
  have hfx : fderiv ℝ X p (Y p) i =
      ∑ j : Fin m, Y p j * coordPartialScalar j (fun q ↦ X q i) p := by
    let proj : (Fin m → ℝ) →L[ℝ] ℝ := (LinearMap.proj i).toContinuousLinearMap
    have hcomp : HasFDerivAt (fun q ↦ X q i) (proj.comp (fderiv ℝ X p)) p :=
      proj.hasFDerivAt.comp p hX.hasFDerivAt
    rw [← fderiv_apply_eq_sum_coordPartialScalar hXi (Y p), hcomp.fderiv]
    rfl
  have hfy : fderiv ℝ Y p (X p) i =
      ∑ j : Fin m, X p j * coordPartialScalar j (fun q ↦ Y q i) p := by
    let proj : (Fin m → ℝ) →L[ℝ] ℝ := (LinearMap.proj i).toContinuousLinearMap
    have hcomp : HasFDerivAt (fun q ↦ Y q i) (proj.comp (fderiv ℝ Y p)) p :=
      proj.hasFDerivAt.comp p hY.hasFDerivAt
    rw [← fderiv_apply_eq_sum_coordPartialScalar hYi (X p), hcomp.fderiv]
    rfl
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [Pi.sub_apply, hfy, hfx, ← Finset.sum_sub_distrib]

/-- Lie bracket of linear vector fields via Mathlib's `VectorField.lieBracket`:
`[linearKillingVecField A, linearKillingVecField B] = linearKillingVecField (B * A - A * B)`. -/
theorem lieBracket_linearKillingVecField {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    VectorField.lieBracket ℝ (linearKillingVecField A) (linearKillingVecField B) =
      linearKillingVecField (B * A - A * B) := by
  let TA : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := A.mulVecLin.toContinuousLinearMap
  let TB : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := B.mulVecLin.toContinuousLinearMap
  have hA : linearKillingVecField A = fun y ↦ TA y := rfl
  have hB : linearKillingVecField B = fun y ↦ TB y := rfl
  ext p i
  rw [hA, hB, VectorField.lieBracket_eq]
  dsimp only
  rw [TA.fderiv, TB.fderiv]
  simp [TA, TB, linearKillingVecField_apply, Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-- Bridge identifying the TauCeti manifold Lie bracket `VectorField.mlieBracket` of two linear
vector fields on `Fin m → ℝ` with `linearKillingVecField (B * A - A * B)`. -/
theorem mlieBracket_linearKillingVecField {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin m → ℝ)
        (linearKillingVecField A) (linearKillingVecField B) =
      linearKillingVecField (B * A - A * B) := by
  let VA : ∀ y : Fin m → ℝ, TangentSpace 𝓘(ℝ, Fin m → ℝ) y := linearKillingVecField A
  let VB : ∀ y : Fin m → ℝ, TangentSpace 𝓘(ℝ, Fin m → ℝ) y := linearKillingVecField B
  change VectorField.mlieBracket 𝓘(ℝ, Fin m → ℝ) VA VB = _
  rw [VectorField.mlieBracket_eq_lieBracket]
  exact lieBracket_linearKillingVecField A B

/-- Two linear vector fields `p ↦ A *ᵥ p` and `p ↦ B *ᵥ p` have vanishing Lie bracket iff
`Commute A B`. -/
theorem lieBracket_linearKillingVecField_eq_zero_iff {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} :
    VectorField.lieBracket ℝ (linearKillingVecField A) (linearKillingVecField B) = 0 ↔
      Commute A B := by
  rw [lieBracket_linearKillingVecField, linearKillingVecField_eq_zero_iff, sub_eq_zero,
    eq_comm]
  rfl

/-- The Lie bracket of two linear Killing vector fields generated by skew-signed matrices is again
a Killing vector field. -/
theorem IsSkewSignedMatrix.isKillingVecField_lieBracket_linear {m : ℕ} {ε : Fin m → ℝ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : IsSkewSignedMatrix ε A) (hB : IsSkewSignedMatrix ε B) :
    IsKillingVecField ε
      (VectorField.lieBracket ℝ (linearKillingVecField A) (linearKillingVecField B)) := by
  rw [lieBracket_linearKillingVecField, isKillingVecField_linearKillingVecField_iff]
  exact hB.commutator hA

/-- Non-vacuity witness on neutral four-space `e42Sign`: a nonzero hyperbolic boost matrix
generating a nonzero linear Killing vector field. -/
theorem exists_nonzero_linearKillingVecField_e42Sign :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      A ≠ 0 ∧ IsSkewSignedMatrix e42Sign A ∧
        linearKillingVecField A ≠ 0 ∧ IsKillingVecField e42Sign (linearKillingVecField A) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h02 : A 0 2 = 0 := by simp [h0]
    norm_num [A] at h02
  have hskew : IsSkewSignedMatrix e42Sign A := by
    rw [isSkewSignedMatrix_iff_entry']
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  refine ⟨A, hA_ne, hskew, linearKillingVecField_eq_zero_iff.not.mpr hA_ne,
    isKillingVecField_linearKillingVecField_iff.mpr hskew⟩

/-- Separation witness on neutral four-space `e42Sign`: the smooth Euler radial scaling field
`p ↦ p` is $C^2$ (`ContDiff ℝ 2`) yet not a Killing vector field. -/
theorem exists_contDiff_two_not_isKillingVecField_e42Sign :
    ∃ W : (Fin 4 → ℝ) → Fin 4 → ℝ, ContDiff ℝ 2 W ∧ ¬ IsKillingVecField e42Sign W := by
  refine ⟨fun p ↦ p, contDiff_id, fun hK ↦ ?_⟩
  have h00 := isKillingVecField_iff_coordPartialScalar.mp hK |>.2 0 0 0
  norm_num at h00

end LieBracketAndWitnesses

end PseudoEuclidean
