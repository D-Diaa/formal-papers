module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Analysis.Calculus.Morse.Basic
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Calculus.Morse.LocalNormalForm
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Morse.Lemma
public import TauCeti.Geometry.Manifold.Morse.Sphere.Basic

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.Morse.NormalForm
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Morse Lemma and Critical-Point Index Theory

This module develops a self-contained, reusable API for nondegenerate critical points, Morse
indices, Hadamard second-order integral factorization, the smooth Morse lemma in diagonal
quadratic normal form, chart-invariance of the Morse index, strict local extremum
characterizations, isolation and finiteness of nondegenerate critical points on compact sets and
compact manifolds, and concrete non-vacuity witnesses (quadratic saddles and height functions on
spheres).

All results are proved under standard Lean axioms by extending the canonical `Mathlib` and
`TauCeti` Morse-theoretic carriers.

## Main Definitions

* `Geometry.MorsePoincare.IsNondegenerateCriticalPt`: nondegeneracy of a critical point of a
  real-valued function on a real normed space.
* `Geometry.MorsePoincare.morseIndex`: the Morse index of a real-valued function at a point.
* `Geometry.MorsePoincare.quadraticSaddle`: standard diagonal quadratic saddle of index `lam` on
  `EuclideanSpace ℝ (Fin n)`.

## Main Results

* `Geometry.MorsePoincare.morseIndex_eq_max_negDef_finrank`: characterization of the Morse index as
  the maximal dimension of a negative-definite subspace for the Hessian quadratic form.
* `Geometry.MorsePoincare.morseIndex_eq_card_neg_eigenvalues`: spectral characterization of the
  Morse index as the number of strictly negative eigenvalues of the Hessian operator.
* `Geometry.MorsePoincare.hadamard_taylor_quadratic_factorization` and
  `Geometry.MorsePoincare.hadamard_taylor_inner_factorization`: smooth Hadamard second-order
  integral factorizations in bilinear-form and self-adjoint-operator forms.
* `Geometry.MorsePoincare.morse_lemma_local_diffeomorph` and
  `Geometry.MorsePoincare.morse_lemma_local_diffeomorph_euclidean`: smooth Morse lemma yielding a
  local `C^r` diffeomorphism putting a `C^{r+2}` function into signed sum-of-squares normal form.
* `Geometry.MorsePoincare.morseIndex_chart_invariant` and
  `Geometry.MorsePoincare.morseIndex_manifold_chart_invariant`: invariance of the Morse index under
  `C^2` local diffeomorphisms and arbitrary charts of a `C^2` manifold.
* `Geometry.MorsePoincare.isStrictLocalMin_of_morseIndex_eq_zero` and
  `Geometry.MorsePoincare.isStrictLocalMax_of_morseIndex_eq_finrank`: strict local extremum
  characterizations via Morse index `0` and `Module.finrank ℝ E`.
* `Geometry.MorsePoincare.nondegenerate_criticalPt_isIsolated`,
  `Geometry.MorsePoincare.finite_criticalPts_on_compact`, and
  `Geometry.MorsePoincare.finite_criticalPts_on_compact_manifold`: isolation and finiteness of
  nondegenerate critical points.
* `Geometry.MorsePoincare.quadraticSaddle_morse_witness` and
  `Geometry.MorsePoincare.sphereHeight_morse_witness`: concrete non-vacuity witnesses.
-/

open Filter Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Manifold RealInnerProductSpace

public section

noncomputable section

namespace Geometry.MorsePoincare

/-! ### 1. Nondegenerate Critical Points and Morse Index -/

section NondegenerateAndIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {p : E}

/-- A point `p` is a nondegenerate critical point of `f : E → ℝ` if `f` is `C²` at `p`, its first
Fréchet derivative vanishes at `p`, and its second Fréchet derivative is invertible. -/
def IsNondegenerateCriticalPt (f : E → ℝ) (p : E) : Prop :=
  TauCeti.IsNondegenerateCriticalPoint f p

/-- Definitional unfolding of `IsNondegenerateCriticalPt` to the canonical `TauCeti` predicate. -/
theorem isNondegenerateCriticalPt_def :
    IsNondegenerateCriticalPt f p = TauCeti.IsNondegenerateCriticalPoint f p := by
  rfl

/-- Characterization of a nondegenerate critical point via regularity, vanishing differential, and
invertible second Fréchet derivative. -/
theorem isNondegenerateCriticalPt_iff :
    IsNondegenerateCriticalPt f p ↔
      ContDiffAt ℝ 2 f p ∧ fderiv ℝ f p = 0 ∧ (fderiv ℝ (fderiv ℝ f) p).IsInvertible :=
  ⟨fun h ↦ ⟨h.contDiffAt, h.fderiv_eq_zero, h.isInvertible⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Negating a function preserves nondegeneracy of critical points. -/
@[simp]
theorem isNondegenerateCriticalPt_neg :
    IsNondegenerateCriticalPt (-f) p ↔ IsNondegenerateCriticalPt f p :=
  TauCeti.isNondegenerateCriticalPoint_neg

/-- The Morse index of `f : E → ℝ` at `p`, defined as the negative signature of the Hessian
quadratic form. -/
def morseIndex (f : E → ℝ) (p : E) : ℕ :=
  TauCeti.morseIndex f p

/-- Definitional unfolding of `morseIndex` to the negative signature of the Hessian quadratic
form. -/
theorem morseIndex_def :
    morseIndex f p = sigNeg (TauCeti.hessianQuadraticForm f p) :=
  TauCeti.morseIndex_def

/-- The Morse index at any point is bounded above by the dimension of the ambient space. -/
theorem morseIndex_le_finrank :
    morseIndex f p ≤ Module.finrank ℝ E :=
  TauCeti.morseIndex_le_finrank

/-- At a nondegenerate critical point, the Morse indices of `-f` and `f` sum to the dimension of
the ambient space. -/
theorem morseIndex_neg_add (h : IsNondegenerateCriticalPt f p) :
    morseIndex (-f) p + morseIndex f p = Module.finrank ℝ E :=
  TauCeti.IsNondegenerateCriticalPoint.morseIndex_neg_add_morseIndex_eq_finrank h

/-- Characterization of the Morse index as the maximal dimension of a subspace on which the
negated Hessian quadratic form is positive definite. -/
theorem morseIndex_eq_max_negDef_finrank [FiniteDimensional ℝ E] :
    (∀ W : Submodule ℝ E,
      ((-TauCeti.hessianQuadraticForm f p).restrict W).PosDef →
        Module.finrank ℝ W ≤ morseIndex f p) ∧
    ∃ W : Submodule ℝ E,
      Module.finrank ℝ W = morseIndex f p ∧
        ((-TauCeti.hessianQuadraticForm f p).restrict W).PosDef := by
  rw [morseIndex_def]
  exact ⟨fun _ hW ↦ le_sigNeg_of_negDef _ hW, exists_finrank_eq_sigNeg_and_negDef _⟩

end NondegenerateAndIndex

section InnerProductIndex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {p : E}

/-- On a complete real inner product space, a point is a nondegenerate critical point iff `f` is
`C²` at `p`, its gradient vanishes at `p`, and its Hessian operator is invertible. -/
theorem isNondegenerateCriticalPt_iff_hessianOperator [CompleteSpace E] :
    IsNondegenerateCriticalPt f p ↔
      ContDiffAt ℝ 2 f p ∧ ∇ f p = 0 ∧ (TauCeti.hessianOperator f p).IsInvertible :=
  TauCeti.isNondegenerateCriticalPoint_iff_gradient

/-- At a point where `f` is `C²`, the Hessian operator is a symmetric linear endomorphism. -/
theorem isSymmetric_hessianOperator [CompleteSpace E] (hf : ContDiffAt ℝ 2 f p) :
    (TauCeti.hessianOperator f p).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪TauCeti.hessianOperator f p u, v⟫_ℝ = ⟪u, TauCeti.hessianOperator f p v⟫_ℝ
  rw [TauCeti.inner_hessianOperator_left, real_inner_comm, TauCeti.inner_hessianOperator_left]
  exact (hf.isSymmSndFDerivAt (by norm_num)) u v

/-- **Spectral characterization of the Morse index.** On a finite-dimensional real inner product
space, the Morse index equals the number of strictly negative eigenvalues of the symmetric Hessian
operator (counted with multiplicity). -/
theorem morseIndex_eq_card_neg_eigenvalues [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = n)
    (hA : (TauCeti.hessianOperator f p).toLinearMap.IsSymmetric) :
    morseIndex f p = (Finset.univ.filter fun i ↦ hA.eigenvalues hn i < 0).card := by
  let b := hA.eigenvectorBasis hn
  let μ := hA.eigenvalues hn
  have hQ : QuadraticMap.Equivalent (TauCeti.hessianQuadraticForm f p)
      (QuadraticMap.weightedSumSquares ℝ μ) := by
    refine ⟨{
      toLinearEquiv := b.toBasis.equivFun
      map_app' := fun v ↦ ?_
    }⟩
    change QuadraticMap.weightedSumSquares ℝ μ (b.toBasis.equivFun v) =
      TauCeti.hessianQuadraticForm f p v
    rw [QuadraticMap.weightedSumSquares_apply, TauCeti.hessianQuadraticForm_apply,
      ← TauCeti.inner_hessianOperator_left]
    have hinner : ⟪TauCeti.hessianOperator f p v, v⟫_ℝ =
        ⟪b.repr (TauCeti.hessianOperator f p v), b.repr v⟫_ℝ :=
      (b.repr.inner_map_map _ _).symm
    rw [hinner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig := hA.eigenvectorBasis_apply_self_apply hn v i
    change (b.repr (TauCeti.hessianOperator f p v)).ofLp i =
      μ i * (b.repr v).ofLp i at heig
    have hcoord : b.toBasis.equivFun v i = (b.repr v).ofLp i := by
      simp [b]
    rw [hcoord, RCLike.inner_apply, conj_trivial, heig]
    ring
  rw [morseIndex_def, QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ,
    Set.ncard_eq_toFinset_card']
  congr 1
  ext i
  simp [μ]

end InnerProductIndex

/-! ### 2. Hadamard's Second-Order Integral Factorization -/

section HadamardFactorization

variable {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} {p : E} {r : ℕ∞}

/-- **Hadamard's second-order integral factorization (bilinear form version).** If `f : E → ℝ` is
`C^{r+2}` and has vanishing derivative at `p`, then `f (p + h) = f p + B h h h` for a `C^r` family
of symmetric continuous bilinear forms `B : E → E →L[ℝ] E →L[ℝ] ℝ` with
`B 0 = (2 : ℝ)⁻¹ • D²f(p)`. -/
theorem hadamard_taylor_quadratic_factorization [NormedSpace ℝ E]
    (hf : ContDiff ℝ (r + 2) f) (hcrit : fderiv ℝ f p = 0) :
    ∃ B : E → E →L[ℝ] E →L[ℝ] ℝ,
      ContDiff ℝ r B ∧
      B 0 = (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) p ∧
      (∀ h u v, B h u v = B h v u) ∧
      ∀ h, f (p + h) = f p + B h h h := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast le_add_self)
  refine ⟨fun h ↦ (2 : ℝ)⁻¹ • TauCeti.hessianAverage f p h, ?_, ?_, ?_, ?_⟩
  · exact (TauCeti.contDiff_hessianAverage hf p).const_smul (2 : ℝ)⁻¹
  · simp [TauCeti.hessianAverage_zero]
  · intro h u v
    simp only [smul_apply, smul_eq_mul]
    rw [TauCeti.hessianAverage_symm hf2 p h u v]
  · intro h
    have ht := TauCeti.map_add_eq_add_hessianAverage hf2 p h
    simp only [hcrit, zero_apply, add_zero, smul_eq_mul] at ht
    simpa [smul_apply, smul_eq_mul] using ht

/-- **Hadamard's second-order integral factorization (self-adjoint operator version).** On a
complete real inner product space (in particular, any finite-dimensional real inner product space
or `EuclideanSpace ℝ (Fin n)`), a `C^{r+2}` function with critical point `p` admits a `C^r` family
of self-adjoint continuous linear operators `A : E → E →L[ℝ] E` such that
`A 0 = (2 : ℝ)⁻¹ • hessianOperator f p` and `f (p + h) = f p + ⟪A h h, h⟫_ℝ`. -/
theorem hadamard_taylor_inner_factorization [InnerProductSpace ℝ E] [CompleteSpace E]
    (hf : ContDiff ℝ (r + 2) f) (hcrit : fderiv ℝ f p = 0) :
    ∃ A : E → E →L[ℝ] E,
      ContDiff ℝ r A ∧
      A 0 = (2 : ℝ)⁻¹ • TauCeti.hessianOperator f p ∧
      (∀ h u v, ⟪A h u, v⟫_ℝ = ⟪u, A h v⟫_ℝ) ∧
      ∀ h, f (p + h) = f p + ⟪A h h, h⟫_ℝ := by
  obtain ⟨B, hB, hB0, hBsymm, hBf⟩ := hadamard_taylor_quadratic_factorization hf hcrit
  let dualInv : (StrongDual ℝ E) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let postComp : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E dualInv
  refine ⟨fun h ↦ postComp (B h), postComp.contDiff.comp hB, ?_, ?_, ?_⟩
  · ext u
    have h1 : (InnerProductSpace.toDual ℝ E) (postComp (B 0) u) =
        (InnerProductSpace.toDual ℝ E) (((2 : ℝ)⁻¹ • TauCeti.hessianOperator f p) u) := by
      ext v
      simp only [postComp, dualInv, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.apply_symm_apply, hB0,
        smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        inner_smul_left, RCLike.conj_to_real, TauCeti.inner_hessianOperator_left]
    exact (InnerProductSpace.toDual ℝ E).injective h1
  · intro h u v
    have hleft : ∀ w z : E, ⟪postComp (B h) w, z⟫_ℝ = B h w z := fun w z ↦ by
      change (InnerProductSpace.toDual ℝ E) (postComp (B h) w) z = B h w z
      simp [postComp, dualInv]
    rw [hleft u v, real_inner_comm, hleft v u, hBsymm h u v]
  · intro h
    have hleft : ⟪postComp (B h) h, h⟫_ℝ = B h h h := by
      change (InnerProductSpace.toDual ℝ E) (postComp (B h) h) h = B h h h
      simp [postComp, dualInv]
    rw [hleft, hBf h]

end HadamardFactorization

/-! ### 3. Smooth Morse Lemma (Diagonal Quadratic Normal Form) -/

section SmoothMorseLemma

private theorem sum_ite_lt_eq_sub_add {n k : ℕ} (y : Fin n → ℝ) :
    (∑ i : Fin n, (if i.val < k then (-1 : ℝ) else 1) * (y i) ^ 2) =
      -(∑ i : Fin n with i.val < k, (y i) ^ 2) +
        ∑ i : Fin n with k ≤ i.val, (y i) ^ 2 := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : Fin n ↦ i.val < k)
    (f := fun i : Fin n ↦ (if i.val < k then (-1 : ℝ) else 1) * (y i) ^ 2)).symm
  rw [hsplit]
  have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
      (if i.val < k then (-1 : ℝ) else 1) * (y i) ^ 2) =
      -(∑ i : Fin n with i.val < k, (y i) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_filter.mp hi).2]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < k),
      (if i.val < k then (-1 : ℝ) else 1) * (y i) ^ 2) =
      ∑ i : Fin n with k ≤ i.val, (y i) ^ 2 := by
    refine Finset.sum_congr (by ext i; simp) fun i hi ↦ ?_
    have hnot : ¬i.val < k := Nat.not_lt.mpr (Finset.mem_filter.mp hi).2
    simp [hnot]
  rw [h1, h2]

/-- **The smooth Morse lemma in diagonal quadratic normal form.** Let `E` be a finite-dimensional
real normed space, `U ∈ 𝓝 p`, `r : ℕ∞` with `r ≠ 0`, `f` of class `C^{r+2}` on `U`, and `p` a
nondegenerate critical point of `f`. Then there exists a local `C^r` diffeomorphism `φ` from a
neighborhood of `0` in `EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` into `U` mapping `0 ↦ p`
such that `f (φ y)` is `f p` minus the sum of the first `morseIndex f p` squared coordinates plus
the sum of the remaining squared coordinates. -/
theorem morse_lemma_local_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {p : E} {U : Set E} {r : ℕ∞}
    (hU : U ∈ 𝓝 p) (hr : r ≠ 0) (hf : ContDiffOn ℝ (r + 2) f U)
    (hcrit : IsNondegenerateCriticalPt f p) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) E,
      0 ∈ φ.source ∧
      φ 0 = p ∧
      φ.target ⊆ U ∧
      ContDiffOn ℝ r φ φ.source ∧
      ContDiffOn ℝ r φ.symm φ.target ∧
      ∀ y ∈ φ.source,
        f (φ y) =
          f p - ∑ i : Fin (Module.finrank ℝ E) with i.val < morseIndex f p, (y i) ^ 2 +
            ∑ i : Fin (Module.finrank ℝ E) with morseIndex f p ≤ i.val, (y i) ^ 2 := by
  obtain ⟨ψ, hψU, hpψ, hψp, hψC, hψsymmC, hψeq⟩ :=
    TauCeti.IsNondegenerateCriticalPoint.exists_morse_chart_of_contDiffOn hU hf hcrit hr
  obtain ⟨T, hT⟩ := TauCeti.exists_continuousLinearEquiv_inv_two_mul_fderiv_fderiv_eq_sum
    hcrit.contDiffAt hcrit.isInvertible
  let φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) E :=
    T.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ.symm
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 ∈ T.symm.toHomeomorph.toOpenPartialHomeomorph.source ∧
      T.symm 0 ∈ ψ.target
    refine ⟨Set.mem_univ _, ?_⟩
    rw [map_zero, ← hψp]
    exact ψ.map_source hpψ
  · change ψ.symm (T.symm 0) = p
    rw [map_zero, ← hψp, ψ.left_inv hpψ]
  · intro x hx
    exact hψU hx.1
  · have hcomp : ContDiffOn ℝ r (ψ.symm ∘ T.symm) φ.source := by
      refine hψsymmC.comp T.symm.contDiff.contDiffOn fun y hy ↦ ?_
      exact hy.2
    exact hcomp
  · have hcomp : ContDiffOn ℝ r (T ∘ ψ) φ.target := by
      refine T.contDiff.contDiffOn.comp (hψC.mono fun x hx ↦ hx.1) (Set.mapsTo_univ _ _)
    exact hcomp
  · intro y hy
    have hTy : T.symm y ∈ ψ.target := hy.2
    have hφy : ψ.symm (T.symm y) ∈ ψ.source := ψ.map_target hTy
    have heq := hψeq (ψ.symm (T.symm y)) hφy
    rw [ψ.right_inv hTy] at heq
    have hquad := hT (T.symm y)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hquad
    change f (ψ.symm (T.symm y)) = _
    rw [heq, hquad, sum_ite_lt_eq_sub_add]
    change f p + (-(∑ i : Fin (Module.finrank ℝ E) with i.val < morseIndex f p, (y i) ^ 2) +
      ∑ i : Fin (Module.finrank ℝ E) with morseIndex f p ≤ i.val, (y i) ^ 2) = _
    ring

/-- **Euclidean-space specialization of the smooth Morse lemma.** For a `C^{r+2}` function on a
neighborhood `U` of a nondegenerate critical point `p` in `EuclideanSpace ℝ (Fin n)`, there is a
local `C^r` diffeomorphism `φ` of `EuclideanSpace ℝ (Fin n)` sending `0 ↦ p` into `U` that puts
`f` into diagonal signed sum-of-squares form. -/
theorem morse_lemma_local_diffeomorph_euclidean {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ∞}
    (hU : U ∈ 𝓝 p) (hr : r ≠ 0) (hf : ContDiffOn ℝ (r + 2) f U)
    (hcrit : IsNondegenerateCriticalPt f p) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      0 ∈ φ.source ∧
      φ 0 = p ∧
      φ.target ⊆ U ∧
      ContDiffOn ℝ r φ φ.source ∧
      ContDiffOn ℝ r φ.symm φ.target ∧
      ∀ y ∈ φ.source,
        f (φ y) =
          f p - ∑ i : Fin n with i.val < morseIndex f p, (y i) ^ 2 +
            ∑ i : Fin n with morseIndex f p ≤ i.val, (y i) ^ 2 := by
  obtain ⟨φ, h0, hφ0, htgt, hC, hCsymm, hform⟩ :=
    morse_lemma_local_diffeomorph hU hr hf hcrit
  let eFin : Fin n ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    finCongr finrank_euclideanSpace_fin.symm
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eFin).toContinuousLinearEquiv
  let φ' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    L.toHomeomorph.toOpenPartialHomeomorph.trans φ
  refine ⟨φ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Set.mem_univ _, by simpa [L] using h0⟩
  · change φ (L 0) = p
    rw [map_zero, hφ0]
  · intro x hx
    exact htgt hx.1
  · exact hC.comp L.contDiff.contDiffOn fun y hy ↦ hy.2
  · exact L.symm.contDiff.contDiffOn.comp (hCsymm.mono fun x hx ↦ hx.1) (Set.mapsTo_univ _ _)
  · intro y hy
    change f (φ (L y)) = _
    rw [hform (L y) hy.2]
    have hLcoord : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        (L y) j = y (eFin.symm j) := fun j ↦ by
      simp [L, LinearIsometryEquiv.piLpCongrLeft]
    have hsum1 :
        (∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) with j.val < morseIndex f p,
          (L y j) ^ 2) =
        ∑ i : Fin n with i.val < morseIndex f p, (y i) ^ 2 := by
      refine Finset.sum_nbij' (fun j ↦ eFin.symm j) (fun i ↦ eFin i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simpa [eFin] using hj
      · intro i hi
        simpa [eFin] using hi
      · intro j _; exact eFin.apply_symm_apply j
      · intro i _; exact eFin.symm_apply_apply i
      · intro j _; rw [hLcoord j]
    have hsum2 :
        (∑ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) with morseIndex f p ≤ j.val,
          (L y j) ^ 2) =
        ∑ i : Fin n with morseIndex f p ≤ i.val, (y i) ^ 2 := by
      refine Finset.sum_nbij' (fun j ↦ eFin.symm j) (fun i ↦ eFin i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simpa [eFin] using hj
      · intro i hi
        simpa [eFin] using hi
      · intro j _; exact eFin.apply_symm_apply j
      · intro i _; exact eFin.symm_apply_apply i
      · intro j _; rw [hLcoord j]
    rw [hsum1, hsum2]

end SmoothMorseLemma

/-! ### 4. Chart-Invariance of the Morse Index -/

section ChartInvariance

/-- **Local diffeomorphism invariance of the Morse index.** Pulling back a `C²` function by a `C²`
map with invertible derivative at `b` preserves the Morse index at any critical point `φ b`. -/
theorem morseIndex_chart_invariant {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {φ : F → E} {b : F}
    (hf : ContDiffAt ℝ 2 f (φ b)) (hφ : ContDiffAt ℝ 2 φ b)
    (hcrit : fderiv ℝ f (φ b) = 0) (hinv : (fderiv ℝ φ b).IsInvertible) :
    morseIndex (f ∘ φ) b = morseIndex f (φ b) :=
  TauCeti.morseIndex_comp hf hφ hcrit hinv

/-- **Manifold chart invariance of the Morse index.** At a critical point of a `C²` function on a
boundaryless `C²` manifold, the manifold Morse index equals the Euclidean Morse index of the
coordinate representation in any chart of the `C²` maximal atlas. -/
theorem morseIndex_manifold_chart_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 2 M) (hx : x ∈ e.source)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hcrit : mvfderiv I f x = 0) :
    TauCeti.manifoldMorseIndex I f x = morseIndex (f ∘ (e.extend I).symm) (e.extend I x) :=
  TauCeti.manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas he hx hf hcrit

end ChartInvariance

/-! ### 5. Strict Local Extremum Characterizations -/

section StrictLocalExtrema

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {p : E}

private theorem exists_pos_quadratic_lower_bound
    (hpos : (TauCeti.hessianQuadraticForm f p).PosDef) :
    ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) p v v := by
  by_cases hnt : Nontrivial E
  · have hne : (Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
    let g : E → ℝ := fun v ↦ fderiv ℝ (fderiv ℝ f) p v v
    have hcont : Continuous g := by
      have h1 : Continuous fun v : E ↦ fderiv ℝ (fderiv ℝ f) p v :=
        (fderiv ℝ (fderiv ℝ f) p).continuous
      exact Continuous.clm_apply h1 continuous_id
    obtain ⟨u, huS, humin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0] at huS
      simp at huS
    have hc : 0 < g u := by
      simpa [g, TauCeti.hessianQuadraticForm_apply] using hpos u hu0
    refine ⟨g u, hc, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnv.ne']
      have hle : g u ≤ g (‖v‖⁻¹ • v) := humin hw
      have hhom : g (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * g v := by
        simp only [g, map_smul, smul_apply, smul_eq_mul]
        field_simp [hnv.ne']
      rw [hhom] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
      rw [mul_assoc, mul_comm (g v), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hnv.ne'),
        one_mul] at hmul
      exact hmul
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := not_nontrivial_iff_subsingleton.mp hnt |>.elim v 0
    simp [hv]

/-- **Strict local minimum at a nondegenerate critical point of Morse index `0`.** If `p` is a
nondegenerate critical point of `f` on a finite-dimensional real normed space and
`morseIndex f p = 0`, then `p` is a strict local minimum of `f`. -/
theorem isStrictLocalMin_of_morseIndex_eq_zero
    (hcrit : IsNondegenerateCriticalPt f p) (hidx : morseIndex f p = 0) :
    IsLocalMin f p ∧ ∀ᶠ y in 𝓝[≠] p, f p < f y := by
  have hpos : (TauCeti.hessianQuadraticForm f p).PosDef :=
    (TauCeti.IsNondegenerateCriticalPoint.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero
      hcrit).mpr hidx
  obtain ⟨c, hc, hlb⟩ := exists_pos_quadratic_lower_bound hpos
  obtain ⟨U, hUp, hfU⟩ := hcrit.contDiffAt.contDiffOn (m := 2) le_rfl (by simp)
  have hUopen : IsOpen (interior U) := isOpen_interior
  have hpU : p ∈ interior U := mem_interior_iff_mem_nhds.mpr hUp
  have hfInt : ContDiffOn ℝ 2 f (interior U) := hfU.mono interior_subset
  have hcontH : ContinuousAt (fderiv ℝ (fderiv ℝ f)) p :=
    (hcrit.contDiffAt.fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num) |>.continuousAt
  have hballH : ∀ᶠ z in 𝓝 p, ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) p‖ ≤ c / 2 :=
    (hcontH.eventually (Metric.closedBall_mem_nhds _ (half_pos hc))).mono fun z hz ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp
    (hballH.and (hUopen.mem_nhds hpU))
  have hstrict : ∀ y ∈ Metric.ball p δ, y ≠ p → f p < f y := by
    intro y hy hne
    set h := y - p with hh_def
    have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, hh_def] using hy
    have hseg_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, p + t • h ∈ Metric.ball p δ := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖h‖ := one_mul _
        _ < δ := hh_norm
    have hsegU : segment ℝ p (p + h) ⊆ interior U := by
      intro z hz
      rw [segment_eq_image'] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      dsimp only
      rw [add_sub_cancel_left]
      exact (hδball (hseg_ball t ht)).2
    have hrem := ContDiff.norm_taylorRemainder2_le_of_contDiffOn hUopen hfInt hsegU
      (M := c / 2) (fun t ht ↦ (hδball (hseg_ball t ht)).1)
    have hrem_abs : |ContDiff.taylorRemainder2 f p h| ≤ (1 / 2 : ℝ) * (c / 2) * ‖h‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using hrem
    have htaylor := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2_real f p h
    have hph : p + h = y := add_sub_cancel p y
    rw [hph, hcrit.fderiv_eq_zero, zero_apply, add_zero] at htaylor
    have hlower := hlb h
    have hneg_rem : -((1 / 2 : ℝ) * (c / 2) * ‖h‖ ^ 2) ≤ ContDiff.taylorRemainder2 f p h :=
      (abs_le.mp hrem_abs).1
    have hnorm_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hpos_prod : 0 < c * ‖h‖ ^ 2 := mul_pos hc hnorm_pos
    linarith
  refine ⟨?_, ?_⟩
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds p hδ) fun y hy ↦ ?_
    by_cases hEq : y = p
    · rw [hEq]
    · exact (hstrict y hy hEq).le
  · refine eventually_nhdsWithin_iff.mpr ?_
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds p hδ) fun y hy hne ↦
      hstrict y hy hne

/-- At a local minimum of a `C²` function, the Morse index is `0`. -/
theorem morseIndex_eq_zero_of_isLocalMin (hf : ContDiffAt ℝ 2 f p) (hmin : IsLocalMin f p) :
    morseIndex f p = 0 := by
  rw [morseIndex_def, ← QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero]
  intro v
  rw [TauCeti.hessianQuadraticForm_apply]
  have h0 : ContDiffAt ℝ 2 (fun _ : E ↦ (0 : ℝ)) p := contDiffAt_const
  have hsub : IsLocalMin (fun x ↦ f x - (0 : ℝ)) p := by simpa using hmin
  have hle := ContDiff.fderiv_two_le_of_isLocalMin hf h0 hsub v
  simpa using hle

/-- At a nondegenerate critical point, `f` attains a local minimum iff its Morse index is `0`. -/
theorem isLocalMin_iff_morseIndex_eq_zero (hcrit : IsNondegenerateCriticalPt f p) :
    IsLocalMin f p ↔ morseIndex f p = 0 :=
  ⟨morseIndex_eq_zero_of_isLocalMin hcrit.contDiffAt,
    fun h ↦ (isStrictLocalMin_of_morseIndex_eq_zero hcrit h).1⟩

/-- **Strict local maximum at a nondegenerate critical point of maximal Morse index.** If `p` is a
nondegenerate critical point of `f` on a finite-dimensional real normed space and
`morseIndex f p = Module.finrank ℝ E`, then `p` is a strict local maximum of `f`. -/
theorem isStrictLocalMax_of_morseIndex_eq_finrank
    (hcrit : IsNondegenerateCriticalPt f p) (hidx : morseIndex f p = Module.finrank ℝ E) :
    IsLocalMax f p ∧ ∀ᶠ y in 𝓝[≠] p, f y < f p := by
  have hcrit_neg : IsNondegenerateCriticalPt (-f) p := isNondegenerateCriticalPt_neg.mpr hcrit
  have hidx_neg : morseIndex (-f) p = 0 := by
    have hsum := morseIndex_neg_add hcrit
    omega
  obtain ⟨hmin, hstrict⟩ := isStrictLocalMin_of_morseIndex_eq_zero hcrit_neg hidx_neg
  refine ⟨hmin.mono fun y hy ↦ by simp only [Pi.neg_apply] at hy; linarith, ?_⟩
  exact hstrict.mono fun y hy ↦ by
    simp only [Pi.neg_apply] at hy
    linarith

/-- At a nondegenerate critical point that is a local maximum, the Morse index equals the dimension
of the ambient space. -/
theorem morseIndex_eq_finrank_of_isLocalMax
    (hcrit : IsNondegenerateCriticalPt f p) (hmax : IsLocalMax f p) :
    morseIndex f p = Module.finrank ℝ E := by
  have hmin : IsLocalMin (-f) p := hmax.mono fun y hy ↦ by simp only [Pi.neg_apply]; linarith
  have h0 : morseIndex (-f) p = 0 :=
    morseIndex_eq_zero_of_isLocalMin hcrit.contDiffAt.neg hmin
  have hsum := morseIndex_neg_add hcrit
  omega

/-- At a nondegenerate critical point, `f` attains a local maximum iff its Morse index equals the
dimension of the ambient space. -/
theorem isLocalMax_iff_morseIndex_eq_finrank (hcrit : IsNondegenerateCriticalPt f p) :
    IsLocalMax f p ↔ morseIndex f p = Module.finrank ℝ E :=
  ⟨morseIndex_eq_finrank_of_isLocalMax hcrit,
    fun h ↦ (isStrictLocalMax_of_morseIndex_eq_finrank hcrit h).1⟩

end StrictLocalExtrema

/-! ### 6. Isolation and Finiteness of Critical Points -/

section IsolationAndFiniteness

/-- Every nondegenerate critical point is isolated in the critical set. -/
theorem nondegenerate_criticalPt_isIsolated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} (h : IsNondegenerateCriticalPt f p) :
    ∀ᶠ y in 𝓝[≠] p, fderiv ℝ f y ≠ 0 :=
  TauCeti.IsNondegenerateCriticalPoint.eventually_fderiv_ne_zero h

/-- A `C¹` function on a compact subset whose critical points in that subset are all nondegenerate
has only finitely many critical points in the subset. -/
theorem finite_criticalPts_on_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {K : Set E} (hK : IsCompact K) (hcont : ContinuousOn (fderiv ℝ f) K)
    (hnd : ∀ x ∈ K, fderiv ℝ f x = 0 → IsNondegenerateCriticalPt f x) :
    {x ∈ K | fderiv ℝ f x = 0}.Finite :=
  TauCeti.HasNondegenerateCriticalPointsOn.finite_setOfPred_fderiv_eq_zero hK hcont
    (TauCeti.hasNondegenerateCriticalPointsOn_iff.mpr fun _ hx hc ↦ hnd _ hx hc)

/-- A Morse function on a compact smooth manifold has finitely many critical points. -/
theorem finite_criticalPts_on_compact_manifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
    {f : M → ℝ} (hf : TauCeti.IsMorse I f) :
    (TauCeti.criticalPoints I f).Finite :=
  hf.finite_criticalPoints

end IsolationAndFiniteness

/-! ### 7. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Standard diagonal quadratic saddle of index `lam` on `EuclideanSpace ℝ (Fin n)`, sending
`x ↦ -∑_{i < lam} (x i)^2 + ∑_{lam ≤ i} (x i)^2`. -/
def quadraticSaddle (n lam : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i : Fin n with i.val < lam, (x i) ^ 2) +
    ∑ i : Fin n with lam ≤ i.val, (x i) ^ 2

/-- Pointwise evaluation formula for `quadraticSaddle`. -/
@[simp]
theorem quadraticSaddle_apply (n lam : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    quadraticSaddle n lam x =
      -(∑ i : Fin n with i.val < lam, (x i) ^ 2) +
        ∑ i : Fin n with lam ≤ i.val, (x i) ^ 2 := by
  rfl

private def diagBilin (n : ℕ) (w : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, w i * x i * y i)
      (fun x₁ x₂ y ↦ by simp [Finset.sum_add_distrib, add_mul, mul_add])
      (fun c x y ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring)
      (fun x y₁ y₂ ↦ by simp [Finset.sum_add_distrib, mul_add])
      (fun c x y ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring))
    (∑ i : Fin n, |w i|)
    fun x y ↦ by
      calc |∑ i : Fin n, w i * x i * y i|
          ≤ ∑ i : Fin n, |w i * x i * y i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |w i| * (|x i| * |y i|) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_mul, mul_assoc]
        _ ≤ ∑ i : Fin n, |w i| * (‖x‖ * ‖y‖) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i)
              (abs_nonneg _) (norm_nonneg _)
        _ = (∑ i : Fin n, |w i|) * ‖x‖ * ‖y‖ := by
            rw [← Finset.sum_mul, mul_assoc]

private theorem diagBilin_apply (n : ℕ) (w : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    diagBilin n w x y = ∑ i : Fin n, w i * x i * y i :=
  rfl

/-- **Quadratic saddle non-vacuity witness.** For every `lam ≤ n`, the standard quadratic saddle on
`EuclideanSpace ℝ (Fin n)` has a nondegenerate critical point at `0` of Morse index `lam`. -/
theorem quadraticSaddle_morse_witness (n lam : ℕ) (hlam : lam ≤ n) :
    IsNondegenerateCriticalPt (quadraticSaddle n lam) 0 ∧
      morseIndex (quadraticSaddle n lam) 0 = lam := by
  let w : Fin n → ℝ := fun i ↦ if i.val < lam then (-1 : ℝ) else 1
  let B := diagBilin n w
  have hfun : quadraticSaddle n lam = fun x ↦ B x x := by
    ext x
    rw [quadraticSaddle_apply, diagBilin_apply]
    have hsq : (∑ i : Fin n, w i * x i * x i) =
        ∑ i : Fin n, (if i.val < lam then (-1 : ℝ) else 1) * (x i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ by simp [w, sq]
    rw [hsq, sum_ite_lt_eq_sub_add]
  have hflip : B.flip = B := by
    ext x y
    simp only [ContinuousLinearMap.flip_apply, B, diagBilin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hBinv : B.IsInvertible := by
    refine ContinuousLinearMap.isInvertible_of_injective ?_
    intro x₁ x₂ h
    ext i
    have hi := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦
      L (EuclideanSpace.single i 1)) h
    simp only [B, diagBilin_apply, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
    have hw : w i ≠ 0 := by simp only [w]; split_ifs <;> norm_num
    exact mul_left_cancel₀ hw hi
  have hcrit : IsNondegenerateCriticalPt (quadraticSaddle n lam) 0 := by
    rw [hfun]
    exact ContinuousLinearMap.isNondegenerateCriticalPoint_apply_self_of_flip_eq_self B hflip hBinv
  refine ⟨hcrit, ?_⟩
  have hH : fderiv ℝ (fderiv ℝ (quadraticSaddle n lam)) 0 = (2 : ℝ) • B := by
    rw [hfun, ContinuousLinearMap.fderiv_fderiv_apply_self, hflip, ← two_smul ℝ B]
  have hQeq : TauCeti.hessianQuadraticForm (quadraticSaddle n lam) 0 =
      (2 : ℝ) • (QuadraticMap.weightedSumSquares ℝ w).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap := by
    ext x
    rw [TauCeti.hessianQuadraticForm_apply, hH, smul_apply, smul_apply, smul_eq_mul,
      smul_apply, QuadraticMap.comp_apply, QuadraticMap.weightedSumSquares_apply, smul_eq_mul]
    congr 1
    simp only [B, diagBilin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [smul_eq_mul]
      change w i * x.ofLp i * x.ofLp i = w i * (x.ofLp i * x.ofLp i)
      ring
  rw [morseIndex_def, hQeq, QuadraticForm.sigNeg_smul_of_pos _ (by norm_num : (0 : ℝ) < 2)]
  have hEqv : QuadraticMap.Equivalent
      ((QuadraticMap.weightedSumSquares ℝ w).comp (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap)
      (QuadraticMap.weightedSumSquares ℝ w) :=
    ⟨{
      toLinearEquiv := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
      map_app' := fun _ ↦ rfl
    }⟩
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hEqv, Set.ncard_eq_toFinset_card']
  have hset : {i : Fin n | w i < 0}.toFinset = Finset.univ.filter fun i : Fin n ↦ i.val < lam := by
    ext i
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, w]
    split_ifs with hi <;> simp [hi]
  rw [hset]
  have hcard : (Finset.univ.filter fun i : Fin n ↦ i.val < lam).card = lam := by
    refine Finset.card_eq_of_equiv_fin ?_
    exact {
      toFun := fun ⟨i, hi⟩ ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, lt_of_lt_of_le hk hlam⟩, by simp [hk]⟩
      left_inv := fun ⟨i, _⟩ ↦ by ext; rfl
      right_inv := fun ⟨k, _⟩ ↦ by ext; rfl
    }
  exact hcard

/-- **Height function on the sphere non-vacuity witness.** On the unit `n`-sphere in an
`(n + 1)`-dimensional real inner product space, the height function in any unit direction `v` is a
Morse function whose critical points are precisely `{v, -v}`, with Morse index `0` at `-v` and `n`
at `v`. -/
theorem sphereHeight_morse_witness {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)] (v : Metric.sphere (0 : E) 1) :
    TauCeti.IsMorse (𝓡 n) (TauCeti.sphereHeight v) ∧
      TauCeti.criticalPoints (𝓡 n) (TauCeti.sphereHeight v) = {v, -v} ∧
      TauCeti.manifoldMorseIndex (𝓡 n) (TauCeti.sphereHeight v) (-v) = 0 ∧
      TauCeti.manifoldMorseIndex (𝓡 n) (TauCeti.sphereHeight v) v = n :=
  ⟨TauCeti.isMorse_sphereHeight v,
    TauCeti.criticalPoints_sphereHeight v,
    TauCeti.manifoldMorseIndex_sphereHeight_neg v,
    TauCeti.manifoldMorseIndex_sphereHeight_self v⟩

end Witnesses

end Geometry.MorsePoincare
