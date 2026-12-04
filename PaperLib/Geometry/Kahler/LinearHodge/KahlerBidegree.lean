module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.InnerProductSpace.HilbertComplexification
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.AlmostComplexType
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Complex.Complexification
public import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Complex.Projection
public import TauCeti.Geometry.Symplectic.Finrank
public import TauCeti.Geometry.Symplectic.Hermitian
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.LinearAlgebra.ExteriorPower.AlmostComplexType
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis

/-!
# Compatible Kähler Vector Spaces and Bidegree `(p, q)` Exterior Decomposition

Pointwise and linear-algebraic foundations of Kähler geometry on finite-dimensional real inner
product spaces:

1. **Compatible Kähler vector spaces (`KahlerVectorSpace`)**:
   packages a finite-dimensional real inner product space `(V, g)` with an almost complex structure
   `J` and a symplectic form `ω` satisfying `ω.Compatible J` and `g(u, v) = ω(u, J v)`, together
   with its induced complex structure `J.complexModule`, Hermitian inner product
   `h(u, v) = g(u, v) + i ω(u, v)`, Kähler bivector `ω_Biv ∈ ⋀² V`, and Kähler `2`-form.
2. **Unitary two-out-of-three compatibility (`hermitian_symplectic_complex_twoOfThree`)**:
   establishes the pairwise compatibility equivalences linking `(g, ω, J)` and reconstructions from
   any compatible pair `(g, J)`, `(ω, J)`, or `(g, ω)`.
3. **Bidegree `(p, q)` decomposition (`bidegreeDecomposition_exterior`)**:
   proves the internal direct-sum decomposition `ℂ ⊗[ℝ] ⋀^k V = ⨁_{p + q = k} ⋀^{p, q}`,
   projection idempotence and self-adjointness, Hodge conjugation symmetry `⋀^{p, q} ↔ ⋀^{q, p}`,
   orthogonality under the induced Hermitian Gram metric, and the dimension formula
   `dim_ℂ ⋀^{p, q} = binom(n, p) binom(n, q)`.

All results are proved under standard Lean axioms.

## Main declarations

- `Geometry.Kahler.LinearHodge.KahlerVectorSpace`, `KahlerVectorSpace.mkOfMetricJInvariant`,
  `KahlerVectorSpace.hermitianForm`, `KahlerVectorSpace.kahlerBivector`,
  `KahlerVectorSpace.kahlerTwoForm`: compatible Kähler triples `(g, ω, J)` and associated forms.
- `Geometry.Kahler.LinearHodge.hermitian_symplectic_complex_twoOfThree`,
  `twoOfThree_of_symplecticCompatible`, `twoOfThree_of_metricSkewSquareNeg`:
  two-out-of-three compatibility equivalences and unique reconstructions.
- `Geometry.Kahler.LinearHodge.ExteriorComplexSpace`, `bidegreeSubmodule`, `bidegreeSubspace`,
  `bidegreeProjection`, `bidegreeSubspace_orthogonal`, `bidegreeDecomposition_exterior`:
  complexified exterior bidegree spaces, projections, and direct-sum decomposition.
-/

@[expose] public section

noncomputable section

open Module exteriorPower TauCeti
open scoped ComplexConjugate ComplexOrder InnerProductSpace RealInnerProductSpace TensorProduct
  WithLp

namespace Geometry.Kahler.LinearHodge

/-! ### 1. Compatible Kähler Vector Spaces -/

section KahlerVectorSpace

/-- A finite-dimensional real inner product space `(V, g)` equipped with a compatible Kähler
triple `(g, ω, J)`, where `J` is an almost complex structure, `ω` is a symplectic form compatible
with `J`, and `g(u, v) = ω(u, J v)` agrees with the ambient real inner product. -/
@[ext]
structure KahlerVectorSpace (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] where
  /-- The almost complex structure `J` with `J² = -id`. -/
  J : TauCeti.AlmostComplexStructure V
  /-- The Kähler symplectic form `ω`. -/
  ω : TauCeti.SymplecticForm V
  /-- Compatibility of `ω` and `J` (`ω` is `J`-invariant and `ω(·, J ·)` is positive definite). -/
  compatible : ω.Compatible J
  /-- The ambient real inner product is `g(u, v) = ω(u, J v)`. -/
  inner_eq_associated : ∀ u v : V, ⟪u, v⟫_ℝ = ω u (J v)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace KahlerVectorSpace

variable (K : KahlerVectorSpace V)

/-- Evaluating `ω(u, J v)` recovers the real inner product `⟪u, v⟫_ℝ`. -/
@[simp]
theorem omega_apply_J_right (u v : V) : K.ω u (K.J v) = ⟪u, v⟫_ℝ :=
  (K.inner_eq_associated u v).symm

/-- Evaluating `ω` on `(u, v)` equals `⟪J u, v⟫_ℝ`. -/
@[simp]
theorem inner_J_left (u v : V) : ⟪K.J u, v⟫_ℝ = K.ω u v := by
  calc
    ⟪K.J u, v⟫_ℝ = K.ω (K.J u) (K.J v) := K.inner_eq_associated (K.J u) v
    _ = K.ω u v := K.compatible.invariant_apply u v

/-- Evaluating `⟪u, J v⟫_ℝ` equals `-ω(u, v)`. -/
@[simp]
theorem inner_J_right (u v : V) : ⟪u, K.J v⟫_ℝ = -K.ω u v := by
  rw [real_inner_comm, K.inner_J_left, K.ω.neg_eq]

/-- `J` preserves the real inner product: `⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ`. -/
theorem inner_J_J (u v : V) : ⟪K.J u, K.J v⟫_ℝ = ⟪u, v⟫_ℝ := by
  calc
    ⟪K.J u, K.J v⟫_ℝ = K.ω u (K.J v) := K.inner_J_left u (K.J v)
    _ = ⟪u, v⟫_ℝ := K.omega_apply_J_right u v

/-- `J` is a real linear isometry: `‖J v‖ = ‖v‖`. -/
@[simp]
theorem norm_J (v : V) : ‖K.J v‖ = ‖v‖ :=
  K.J.norm_apply K.inner_J_J v

/-- `ω` is `J`-invariant: `ω(J u, J v) = ω(u, v)`. -/
theorem omega_J_J (u v : V) : K.ω (K.J u) (K.J v) = K.ω u v :=
  K.compatible.invariant_apply u v

/-- The complex dimension `dim_ℂ V` of a Kähler vector space. -/
def complexDim : ℕ := K.J.complexFinrank

theorem complexDim_def : K.complexDim = K.J.complexFinrank := rfl

/-- The real dimension of `V` is twice its complex dimension. -/
theorem finrank_eq : Module.finrank ℝ V = 2 * K.complexDim :=
  K.J.finrank_real_eq_two_mul_complexFinrank

/-- The complex vector space structure on `V` induced by `J`. -/
@[implicit_reducible]
def complexModule : Module ℂ V := K.J.complexModule

/-- The complex inner product space structure on `V` induced by `K`. -/
@[implicit_reducible]
def complexInnerProductSpace : InnerProductSpace ℂ V :=
  K.J.complexInnerProductSpace K.norm_J

/-- The Hermitian inner product `h(u, v) = g(u, v) + i ω(u, v)` on `(V, J)`. -/
def hermitianForm (u v : V) : ℂ := K.ω.complexAssociatedForm K.J u v

theorem hermitianForm_def (u v : V) :
    K.hermitianForm u v = K.ω.complexAssociatedForm K.J u v := rfl

/-- Explicit real and imaginary parts of `K.hermitianForm`: `h(u, v) = ⟪u, v⟫_ℝ + i ω(u, v)`. -/
@[simp]
theorem hermitianForm_apply (u v : V) :
    K.hermitianForm u v = (⟪u, v⟫_ℝ : ℂ) + Complex.I * (K.ω u v : ℂ) := by
  simp [hermitianForm, K.omega_apply_J_right]

/-- The real part of `K.hermitianForm u v` is `⟪u, v⟫_ℝ`. -/
theorem hermitianForm_re (u v : V) : (K.hermitianForm u v).re = ⟪u, v⟫_ℝ := by
  simp [hermitianForm]

/-- The imaginary part of `K.hermitianForm u v` is `K.ω u v`. -/
theorem hermitianForm_im (u v : V) : (K.hermitianForm u v).im = K.ω u v := by
  simp [hermitianForm]

/-- `K.hermitianForm` agrees with the complex inner product `K.complexInnerProductSpace`. -/
theorem hermitianForm_eq_complexInner (u v : V) :
    let := K.complexInnerProductSpace
    K.hermitianForm u v = inner ℂ u v := by
  intro _
  rw [K.J.complexInnerProductSpace_inner K.norm_J, K.inner_J_left, K.hermitianForm_apply]

/-- The Kähler two-vector `ω_Biv ∈ ⋀[ℝ]^2 V` representing `K.ω`. -/
def kahlerBivector : ⋀[ℝ]^2 V := K.J.kahlerForm

theorem kahlerBivector_def : K.kahlerBivector = K.J.kahlerForm := rfl

/-- Pairing `K.kahlerBivector` with `u ∧ v` evaluates `K.ω u v`. -/
@[simp]
theorem inner_kahlerBivector_ιMulti (u v : V) :
    ⟪K.kahlerBivector, exteriorPower.ιMulti ℝ 2 ![u, v]⟫_ℝ = K.ω u v := by
  rw [kahlerBivector, K.J.inner_kahlerForm_ιMulti K.inner_J_J, K.inner_J_left]

/-- Squared norm of the Kähler bivector: `‖K.kahlerBivector‖² = dim_ℂ V`. -/
@[simp]
theorem norm_sq_kahlerBivector : ‖K.kahlerBivector‖ ^ 2 = (K.complexDim : ℝ) := by
  rw [kahlerBivector, K.J.norm_kahlerForm_sq K.inner_J_J, K.finrank_eq]
  push_cast
  ring

/-- The Kähler form bundled as a continuous alternating `2`-form `V [⋀^Fin 2]→L[ℝ] ℝ`. -/
def kahlerTwoForm : V [⋀^Fin 2]→L[ℝ] ℝ :=
  TauCeti.alternatingFormEquiv V 2 K.kahlerBivector

theorem kahlerTwoForm_def :
    K.kahlerTwoForm = TauCeti.alternatingFormEquiv V 2 K.kahlerBivector := rfl

/-- Evaluating `K.kahlerTwoForm` on `![u, v]` gives `K.ω u v`. -/
@[simp]
theorem kahlerTwoForm_apply (u v : V) : K.kahlerTwoForm ![u, v] = K.ω u v := by
  simp [kahlerTwoForm]

/-- Construct a `KahlerVectorSpace V` from an orthogonal almost complex structure `J` on `(V, g)`
by setting `ω(u, v) := ⟪J u, v⟫_ℝ`. -/
def mkOfMetricJInvariant (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v : V, ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ) : KahlerVectorSpace V :=
  let bilin : LinearMap.BilinForm ℝ V := (innerₗ V).compl₁₂ J.toLinearMap LinearMap.id
  have hAlt : bilin.IsAlt := fun u ↦ by
    simpa [bilin] using J.inner_apply_self hJ u
  have hNondeg : bilin.Nondegenerate := by
    refine (LinearMap.IsAlt.isRefl hAlt).nondegenerate_iff_separatingLeft.mpr fun u hu ↦ ?_
    have h0 : ⟪u, u⟫_ℝ = 0 := by
      have hu' := hu (J u)
      simpa [bilin, hJ] using hu'
    exact inner_self_eq_zero.mp h0
  let ω : TauCeti.SymplecticForm V := ⟨bilin, hAlt, hNondeg⟩
  have hCompatEq : ∀ u v : V, ω u v = ⟪J u, v⟫_ℝ := fun _ _ ↦ rfl
  have hInnerEq : ∀ u v : V, ⟪u, v⟫_ℝ = ω u (J v) := fun u v ↦ by
    rw [hCompatEq, hJ]
  have hInv : ω.Invariant J := TauCeti.SymplecticForm.invariant_of_apply_apply_eq_inner
    (fun u v ↦ (hInnerEq u v).symm)
  have hTames : ω.Tames J := fun v hv ↦ by
    rw [← hInnerEq]
    exact real_inner_self_pos.mpr hv
  ⟨J, ω, TauCeti.SymplecticForm.Compatible.of_tames hInv hTames, hInnerEq⟩

@[simp]
theorem mkOfMetricJInvariant_J (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v : V, ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ) :
    (mkOfMetricJInvariant J hJ).J = J := rfl

@[simp]
theorem mkOfMetricJInvariant_omega (J : TauCeti.AlmostComplexStructure V)
    (hJ : ∀ u v : V, ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ) (u v : V) :
    (mkOfMetricJInvariant J hJ).ω u v = ⟪J u, v⟫_ℝ := rfl

end KahlerVectorSpace

end KahlerVectorSpace

/-! ### 2. Unitary Two-Out-of-Three Compatibility Equivalences -/

section TwoOfThree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Unitary two-out-of-three compatibility theorem**: on a real inner product space `(V, g)` with
almost complex structure `J` and symplectic form `ω`, let `h(u, v) = g(u, v) + i ω(u, v)` be the
associated complex pairing. The compatibility equation `ω(u, v) = g(J u, v)` (equivalently
`g(u, v) = ω(u, J v)`) holds if and only if `ω` is compatible with `J`, `J` preserves `g`, `J`
preserves `ω`, and `h` is a Hermitian inner product on `(V, J.complexModule)` with real part `g`
and imaginary part `ω`. -/
theorem hermitian_symplectic_complex_twoOfThree
    (J : TauCeti.AlmostComplexStructure V) (ω : TauCeti.SymplecticForm V) :
    let h : V → V → ℂ := fun u v ↦ (⟪u, v⟫_ℝ : ℂ) + Complex.I * (ω u v : ℂ)
    (∀ u v : V, ω u v = ⟪J u, v⟫_ℝ) ↔
      (ω.Compatible J ∧
        (∀ u v : V, ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ) ∧
        ω.Invariant J ∧
        (∀ u v : V, h u v = ω.complexAssociatedForm J u v) ∧
        (∀ u v : V, starRingEnd ℂ (h v u) = h u v) ∧
        (∀ (z : ℂ) (u v : V), let := J.complexModule; h u (z • v) = z * h u v) ∧
        (∀ v : V, v ≠ 0 → 0 < (h v v).re)) := by
  intro h
  refine ⟨fun hcompat ↦ ?_, fun ⟨_, _, _, _, _, hsmul, _⟩ u v ↦ ?_⟩
  · have hinner : ∀ u v : V, ⟪u, v⟫_ℝ = ω u (J v) := fun u v ↦ by
      calc
        ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ := real_inner_comm v u
        _ = ⟪-(J (J v)), u⟫_ℝ := by rw [J.apply_apply, neg_neg]
        _ = -⟪J (J v), u⟫_ℝ := inner_neg_left _ _
        _ = -ω (J v) u := by rw [hcompat (J v) u]
        _ = ω u (J v) := ω.neg_eq (J v) u
    have hinv : ω.Invariant J :=
      TauCeti.SymplecticForm.invariant_of_apply_apply_eq_inner (fun u v ↦ (hinner u v).symm)
    have htames : ω.Tames J := fun v hv ↦ by
      rw [← hinner]
      exact real_inner_self_pos.mpr hv
    have hcomp : ω.Compatible J := TauCeti.SymplecticForm.Compatible.of_tames hinv htames
    have hgJ : ∀ u v : V, ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ := fun u v ↦ by
      rw [hinner (J u) (J v), hcomp.invariant_apply, hinner]
    have hh : ∀ u v : V, h u v = ω.complexAssociatedForm J u v := fun u v ↦ by
      simp [h, hinner u v]
    refine ⟨hcomp, hgJ, hinv, hh, fun u v ↦ ?_, fun z u v ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hh v u, hh u v]
      exact hinv.complexAssociatedForm_conj_symm u v
    · intro _
      rw [hh u (z • v), hh u v]
      exact ω.complexAssociatedForm_smul_right J z u v
    · simp only [h, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      exact real_inner_self_pos.mpr hv
  · have hre : ∀ x y : V, ⟪x, J y⟫_ℝ = -ω x y := fun x y ↦ by
      have hI := hsmul Complex.I x y
      simp only [J.complexModule_I_smul] at hI
      have hre' := congrArg Complex.re hI
      simpa [h] using hre'
    rw [real_inner_comm, hre v u, ω.neg_eq]

/-- Under the compatibility equation `ω(u, v) = g(J u, v)`, metric `J`-invariance and symplectic
`J`-invariance are equivalent (and both hold automatically). -/
theorem metric_J_invariant_iff_symplectic_J_invariant
    (J : TauCeti.AlmostComplexStructure V) (ω : TauCeti.SymplecticForm V)
    (hcompat : ∀ u v : V, ω u v = ⟪J u, v⟫_ℝ) :
    (∀ u v : V, ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ) ↔ ω.Invariant J := by
  have h := (hermitian_symplectic_complex_twoOfThree J ω).mp hcompat
  exact ⟨fun _ ↦ h.2.2.1, fun _ ↦ h.2.1⟩

/-- **Two-out-of-three reconstruction from `(ω, J)`**: given a symplectic form `ω` compatible with
an almost complex structure `J` on a finite-dimensional real vector space `W`,
`g(u, v) := ω(u, J v)` equips `W` with an inner product space structure making `(W, g, ω, J)` a
`KahlerVectorSpace` whose Hermitian form `h(u, v) = g(u, v) + i ω(u, v)` agrees with
`ω.complexAssociatedForm J`. -/
theorem twoOfThree_of_symplecticCompatible {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (ω : TauCeti.SymplecticForm W)
    (J : TauCeti.AlmostComplexStructure W) (h : ω.Compatible J) :
    let _ : NormedAddCommGroup W :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℝ W _ _ _ h.innerProductCore
    let _ : InnerProductSpace ℝ W :=
      InnerProductSpace.ofCore h.innerProductCore.toCore
    ∃ K : KahlerVectorSpace W, K.J = J ∧ K.ω = ω ∧
      ∀ u v : W, K.hermitianForm u v =
        ω.complexAssociatedForm J u v := by
  intro _ _
  refine ⟨⟨J, ω, h, fun u v ↦ (h.innerProductCore_inner u v).symm⟩, rfl, rfl, fun _ _ ↦ rfl⟩

/-- **Two-out-of-three reconstruction from `(g, ω)`**: given an alternating bilinear form `ω₀`
on `(V, g)` whose metric-skew operator `A` (`⟪A u, v⟫_ℝ = ω₀(u, v)`) satisfies `A ∘ₗ A = -id`,
`A` defines an almost complex structure `J` and `ω₀` defines a symplectic form `ω` compatible with
`J` such that `(V, g, ω, J)` is a `KahlerVectorSpace`. -/
theorem twoOfThree_of_metricSkewSquareNeg [FiniteDimensional ℝ V]
    (ω₀ : LinearMap.BilinForm ℝ V) (hAlt : ω₀.IsAlt)
    (A : V →ₗ[ℝ] V) (hA_inner : ∀ u v : V, ⟪A u, v⟫_ℝ = ω₀ u v)
    (hA_sq : A.comp A = -LinearMap.id) :
    ∃! K : KahlerVectorSpace V,
      K.J.toLinearMap = A ∧ K.ω.toBilinForm = ω₀ := by
  let J : TauCeti.AlmostComplexStructure V := ⟨A, hA_sq⟩
  have hNondeg : ω₀.Nondegenerate := by
    refine (LinearMap.IsAlt.isRefl hAlt).nondegenerate_iff_separatingLeft.mpr fun u hu ↦ ?_
    have h0 : ⟪u, u⟫_ℝ = 0 := by
      have hu' := hu (A u)
      have hskew : ⟪A u, A u⟫_ℝ = ⟪u, u⟫_ℝ := by
        have h1 : ⟪A (A u), u⟫_ℝ = -⟪u, u⟫_ℝ := by
          have hAA : A (A u) = -u := by
            simpa using LinearMap.congr_fun hA_sq u
          rw [hAA, inner_neg_left]
        have h2 : ⟪A (A u), u⟫_ℝ = -⟪A u, A u⟫_ℝ := by
          have hskew_ω := hAlt.neg_eq (A u) u
          linarith [hA_inner (A u) u, hA_inner u (A u), hskew_ω]
        linarith
      rw [← hA_inner u (A u), hskew] at hu'
      exact hu'
    exact inner_self_eq_zero.mp h0
  let ω : TauCeti.SymplecticForm V := ⟨ω₀, hAlt, hNondeg⟩
  have hcompat : ∀ u v : V, ω u v = ⟪J u, v⟫_ℝ := fun u v ↦ (hA_inner u v).symm
  have htwo := (hermitian_symplectic_complex_twoOfThree J ω).mp hcompat
  refine ⟨⟨J, ω, htwo.1, fun u v ↦ ?_⟩, ⟨rfl, rfl⟩, fun K' ⟨hKJ, hKω⟩ ↦ ?_⟩
  · rw [hcompat u (J v), htwo.2.1]
  · apply KahlerVectorSpace.ext
    · rcases K' with ⟨⟨J', hJ'⟩, ⟨ω', hω1, hω2⟩, hc', hi'⟩
      dsimp only at hKJ ⊢; subst hKJ; rfl
    · rcases K' with ⟨⟨J', hJ'⟩, ⟨ω', hω1, hω2⟩, hc', hi'⟩
      dsimp only at hKω ⊢; subst hKω; rfl

end TwoOfThree

/-! ### 3. Bidegree `(p, q)` Decomposition of Complexified Exterior Powers -/

section BidegreeDecomposition

/-- The Hilbert space complexification `ℂ ⊗[ℝ] ⋀[ℝ]^k V` equipped with the induced Hermitian
Gram inner product. -/
abbrev ExteriorComplexSpace (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (k : ℕ) : Type _ :=
  WithLp 2 (Complexification (⋀[ℝ]^k V))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The `(p, q)`-bidegree submodule `⋀^{p, q} V ⊆ ℂ ⊗[ℝ] ⋀[ℝ]^k V` for a Kähler vector space `K`. -/
def bidegreeSubmodule (K : KahlerVectorSpace V) (k p q : ℕ) :
    Submodule ℂ (ℂ ⊗[ℝ] ⋀[ℝ]^k V) :=
  exteriorPower.typeSubmodule k K.J.toLinearMap p q

theorem bidegreeSubmodule_def (K : KahlerVectorSpace V) (k p q : ℕ) :
    bidegreeSubmodule K k p q = exteriorPower.typeSubmodule k K.J.toLinearMap p q := rfl

/-- Membership in `bidegreeSubmodule K k p q` when `p + q = k`. -/
theorem mem_bidegreeSubmodule_iff (K : KahlerVectorSpace V) {k p q : ℕ} (hpq : p + q = k)
    (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    x ∈ bidegreeSubmodule K k p q ↔
      (exteriorPower.lieMap k K.J.toLinearMap).baseChange ℂ x =
        (((p : ℂ) - q) * Complex.I) • x :=
  exteriorPower.mem_typeSubmodule hpq

/-- `bidegreeSubmodule K k p q` vanishes unless `p + q = k`. -/
@[simp]
theorem bidegreeSubmodule_eq_bot (K : KahlerVectorSpace V) {k p q : ℕ} (hpq : p + q ≠ k) :
    bidegreeSubmodule K k p q = ⊥ :=
  exteriorPower.typeSubmodule_eq_bot hpq

/-- The `(p, q)`-bidegree subspace inside the Hilbert space `ExteriorComplexSpace V k`. -/
def bidegreeSubspace (K : KahlerVectorSpace V) (k p q : ℕ) :
    Submodule ℂ (ExteriorComplexSpace V k) :=
  (bidegreeSubmodule K k p q).map WithLp.complexificationEquivTensorLeft.toLinearMap

theorem bidegreeSubspace_def (K : KahlerVectorSpace V) (k p q : ℕ) :
    bidegreeSubspace K k p q =
      (bidegreeSubmodule K k p q).map WithLp.complexificationEquivTensorLeft.toLinearMap := rfl

@[simp]
theorem mem_bidegreeSubspace_iff (K : KahlerVectorSpace V) (k p q : ℕ)
    (z : ExteriorComplexSpace V k) :
    z ∈ bidegreeSubspace K k p q ↔
      WithLp.complexificationEquivTensorLeft.symm z ∈ bidegreeSubmodule K k p q := by
  simp [bidegreeSubspace]

/-- Orthogonal projection onto the `(p, q)`-bidegree subspace in `ExteriorComplexSpace V k`. -/
def bidegreeProjection (K : KahlerVectorSpace V) (k p q : ℕ) :
    ExteriorComplexSpace V k →L[ℂ] ExteriorComplexSpace V k :=
  (bidegreeSubspace K k p q).starProjection

theorem bidegreeProjection_def (K : KahlerVectorSpace V) (k p q : ℕ) :
    bidegreeProjection K k p q = (bidegreeSubspace K k p q).starProjection := rfl

@[simp]
theorem bidegreeProjection_apply_of_mem (K : KahlerVectorSpace V) {k p q : ℕ}
    {z : ExteriorComplexSpace V k} (hz : z ∈ bidegreeSubspace K k p q) :
    bidegreeProjection K k p q z = z :=
  Submodule.starProjection_eq_self_iff.mpr hz

@[simp]
theorem bidegreeProjection_idem (K : KahlerVectorSpace V) (k p q : ℕ) :
    bidegreeProjection K k p q ∘L bidegreeProjection K k p q = bidegreeProjection K k p q := by
  ext z
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (bidegreeSubspace K k p q) z)

/-- Orthogonal bidegree projections are self-adjoint on `ExteriorComplexSpace V k`. -/
theorem isSelfAdjoint_bidegreeProjection (K : KahlerVectorSpace V) (k p q : ℕ) :
    IsSelfAdjoint (bidegreeProjection K k p q) :=
  isSelfAdjoint_starProjection (bidegreeSubspace K k p q)

/-- The `L²` Hilbert inner product on `WithLp 2 (Complexification E)` agrees with the sesquilinear
complexification of the real inner product under `WithLp.complexificationEquivTensorLeft`. -/
theorem inner_complexificationEquivTensorLeft (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : ℂ ⊗[ℝ] E) :
    ⟪WithLp.complexificationEquivTensorLeft x, WithLp.complexificationEquivTensorLeft y⟫_ℂ =
      LinearMap.BilinForm.sesqComplexification (innerₗ E) x y := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [map_add, inner_add_left, LinearMap.add_apply, h₁, h₂]
  | tmul c₁ u₁ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul c₂ u₂ =>
      rw [WithLp.complexificationEquivTensorLeft_tmul_ofRealLI,
        WithLp.complexificationEquivTensorLeft_tmul_ofRealLI,
        WithLp.inner_smul_complexificationOfRealLI,
        LinearMap.BilinForm.sesqComplexification_tmul_tmul]
      rfl

private lemma equivBaseChange_lieMap_baseChange {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] (d : ℕ) (f : Module.End R M)
    (x : ⋀[A]^d (A ⊗[R] M)) :
    TauCeti.exteriorPower.equivBaseChange A d (exteriorPower.lieMap d (f.baseChange A) x) =
      (exteriorPower.lieMap d f).baseChange A (TauCeti.exteriorPower.equivBaseChange A d x) := by
  suffices hsymm : ∀ y : A ⊗[R] ⋀[R]^d M,
      exteriorPower.lieMap d (f.baseChange A)
          ((TauCeti.exteriorPower.equivBaseChange A d).symm y) =
        (TauCeti.exteriorPower.equivBaseChange A d).symm
          ((exteriorPower.lieMap d f).baseChange A y) by
    simpa using congrArg (TauCeti.exteriorPower.equivBaseChange A d)
      (hsymm (TauCeti.exteriorPower.equivBaseChange A d x))
  suffices h1 : ∀ w : ⋀[R]^d M,
      exteriorPower.lieMap d (f.baseChange A)
          ((TauCeti.exteriorPower.equivBaseChange A d).symm ((1 : A) ⊗ₜ[R] w)) =
        (TauCeti.exteriorPower.equivBaseChange A d).symm
          ((exteriorPower.lieMap d f).baseChange A ((1 : A) ⊗ₜ[R] w)) by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a w =>
      have haw : a ⊗ₜ[R] w = a • ((1 : A) ⊗ₜ[R] w) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [haw]
      simp only [map_smul, h1 w]
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, hy₁, hy₂]
  intro w
  have hw : w ∈ (⊤ : Submodule R (⋀[R]^d M)) := trivial
  rw [← exteriorPower.ιMulti_span R d M] at hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m, rfl⟩ := hz
    rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul,
      exteriorPower.lieMap_apply_ιMulti, LinearMap.baseChange_tmul,
      exteriorPower.lieMap_apply_ιMulti, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hupd : Function.update (fun j ↦ (1 : A) ⊗ₜ[R] m j) i
        (f.baseChange A ((1 : A) ⊗ₜ[R] m i)) =
        fun j ↦ (1 : A) ⊗ₜ[R] Function.update m i (f (m i)) j := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [LinearMap.baseChange_tmul]
      · simp [hj]
    rw [hupd, ← one_smul A (exteriorPower.ιMulti A d _),
      ← TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti]
  | zero => simp
  | add z₁ z₂ _ _ hz₁ hz₂ => simp [TensorProduct.tmul_add, map_add, hz₁, hz₂]
  | smul r z _ hz =>
    have hrz : (1 : A) ⊗ₜ[R] (r • z) = algebraMap R A r • ((1 : A) ⊗ₜ[R] z) := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [hrz]
    simp only [map_smul, hz]

private def complexAdaptedBasis (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) :
    Fin (2 * K.complexDim) → ℂ ⊗[ℝ] V :=
  fun r ↦
    let a : Fin K.complexDim := ⟨r.val / 2, by omega⟩
    if Even r.val then
      ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ -
        Complex.I ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩)
    else
      ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ +
        Complex.I ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩)

private lemma complexAdaptedBasis_even (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim) :
    complexAdaptedBasis K b ⟨2 * a.val, by omega⟩ =
      ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ -
        Complex.I ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩) := by
  dsimp [complexAdaptedBasis]
  split_ifs with h
  · have ha : (2 * a.val) / 2 = a.val := by omega
    simp [ha]
  · exact False.elim (h ⟨a.val, by omega⟩)

private lemma complexAdaptedBasis_odd (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim) :
    complexAdaptedBasis K b ⟨2 * a.val + 1, by omega⟩ =
      ((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩ +
        Complex.I ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩) := by
  dsimp [complexAdaptedBasis]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    omega
  · have ha : (2 * a.val + 1) / 2 = a.val := by omega
    simp [ha]

private lemma J_baseChange_complexAdaptedBasis_even (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ k : Fin K.complexDim,
      b ⟨2 * k.val + 1, by omega⟩ = K.J (b ⟨2 * k.val, by omega⟩))
    (a : ℕ) (ha : 2 * a + 1 < 2 * K.complexDim) :
    K.J.toLinearMap.baseChange ℂ (complexAdaptedBasis K b ⟨2 * a, by omega⟩) =
      Complex.I • complexAdaptedBasis K b ⟨2 * a, by omega⟩ := by
  have ha' : a < K.complexDim := by omega
  have heq : (⟨2 * a, by omega⟩ : Fin (2 * K.complexDim)) = ⟨2 * (⟨a, ha'⟩ : Fin K.complexDim).val,
      by omega⟩ := rfl
  rw [heq, complexAdaptedBasis_even]
  have h1 : K.J.toLinearMap (b ⟨2 * a, by omega⟩) = b ⟨2 * a + 1, by omega⟩ :=
    (hb ⟨a, ha'⟩).symm
  have h2 : K.J.toLinearMap (b ⟨2 * a + 1, by omega⟩) = -b ⟨2 * a, by omega⟩ := by
    change K.J (b ⟨2 * a + 1, by omega⟩) = -b ⟨2 * a, by omega⟩
    rw [hb ⟨a, ha'⟩, K.J.apply_apply]
  rw [map_smul, map_sub, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h1, h2,
    TensorProduct.tmul_neg, smul_comm Complex.I ((Real.sqrt 2)⁻¹ : ℂ)]
  congr 1
  rw [sub_neg_eq_add, smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    smul_eq_mul, smul_eq_mul, mul_one, Complex.I_mul_I, TensorProduct.neg_tmul, sub_neg_eq_add,
    add_comm]

private lemma J_baseChange_complexAdaptedBasis_odd (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ k : Fin K.complexDim,
      b ⟨2 * k.val + 1, by omega⟩ = K.J (b ⟨2 * k.val, by omega⟩))
    (a : ℕ) (ha : 2 * a + 1 < 2 * K.complexDim) :
    K.J.toLinearMap.baseChange ℂ (complexAdaptedBasis K b ⟨2 * a + 1, ha⟩) =
      (-Complex.I) • complexAdaptedBasis K b ⟨2 * a + 1, ha⟩ := by
  have ha' : a < K.complexDim := by omega
  have heq : (⟨2 * a + 1, ha⟩ : Fin (2 * K.complexDim)) =
      ⟨2 * (⟨a, ha'⟩ : Fin K.complexDim).val + 1, by omega⟩ := rfl
  rw [heq, complexAdaptedBasis_odd]
  have h1 : K.J.toLinearMap (b ⟨2 * a, by omega⟩) = b ⟨2 * a + 1, ha⟩ := (hb ⟨a, ha'⟩).symm
  have h2 : K.J.toLinearMap (b ⟨2 * a + 1, ha⟩) = -b ⟨2 * a, by omega⟩ := by
    change K.J (b ⟨2 * a + 1, ha⟩) = -b ⟨2 * a, by omega⟩
    rw [hb ⟨a, ha'⟩, K.J.apply_apply]
  rw [map_smul, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h1, h2,
    TensorProduct.tmul_neg, smul_comm (-Complex.I) ((Real.sqrt 2)⁻¹ : ℂ)]
  congr 1
  have hII : (-Complex.I) * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [smul_add, ← TensorProduct.neg_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    smul_eq_mul, smul_eq_mul, mul_one, hII, add_comm]

private lemma sesq_complexAdaptedBasis (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (r s : Fin (2 * K.complexDim)) :
    LinearMap.BilinForm.sesqComplexification (innerₗ V)
        (complexAdaptedBasis K b r) (complexAdaptedBasis K b s) = if r = s then 1 else 0 := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = (2⁻¹ : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num)
    rw [sq, ← mul_inv, h2]
  have hneI : (Complex.I : ℂ) ≠ -Complex.I := fun h ↦ by
    have := congrArg Complex.im h; norm_num at this
  have hpair : ∀ (a c : ℕ) (ha : 2 * a + 1 < 2 * K.complexDim) (hc : 2 * c + 1 < 2 * K.complexDim)
      (ε₁ ε₂ : ℂ), (ε₁ = Complex.I ∨ ε₁ = -Complex.I) → (ε₂ = Complex.I ∨ ε₂ = -Complex.I) →
      LinearMap.BilinForm.sesqComplexification (innerₗ V)
        (((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ +
          ε₁ ⊗ₜ[ℝ] b ⟨2 * a + 1, ha⟩))
        (((Real.sqrt 2)⁻¹ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * c, by omega⟩ +
          ε₂ ⊗ₜ[ℝ] b ⟨2 * c + 1, hc⟩)) = if a = c ∧ ε₁ = ε₂ then 1 else 0 := by
    intro a c ha hc ε₁ ε₂ hε₁ hε₂
    have h12 : (⟨2 * a, by omega⟩ : Fin (2 * K.complexDim)) ≠ ⟨2 * c + 1, hc⟩ := by
      simp [Fin.ext_iff]; omega
    have h21 : (⟨2 * a + 1, ha⟩ : Fin (2 * K.complexDim)) ≠ ⟨2 * c, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp only [map_smulₛₗ, LinearMap.smul_apply, map_add, LinearMap.add_apply,
      LinearMap.BilinForm.sesqComplexification_tmul_tmul, map_one, smul_eq_mul,
      innerₗ_apply_apply, b.inner_eq_ite, h12, h21, ↓reduceIte]
    rcases eq_or_ne a c with rfl | hac
    · simp only [↓reduceIte, true_and]
      rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
        simp [Complex.conj_I, Complex.conj_ofReal, hneI, hneI.symm] <;> ring_nf <;> simp [hsq]
    · have h11 : (⟨2 * a, by omega⟩ : Fin (2 * K.complexDim)) ≠ ⟨2 * c, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have h22 : (⟨2 * a + 1, ha⟩ : Fin (2 * K.complexDim)) ≠ ⟨2 * c + 1, hc⟩ := by
        simp [Fin.ext_iff]; omega
      simp [h11, h22, hac]
  rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Nat.even_or_odd s.val with ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [show r = ⟨2 * a, by omega⟩ from Fin.ext (by dsimp; omega),
      show s = ⟨2 * c, by omega⟩ from Fin.ext (by dsimp; omega),
      complexAdaptedBasis_even K b ⟨a, by omega⟩, complexAdaptedBasis_even K b ⟨c, by omega⟩]
    simp only [sub_eq_add_neg, ← TensorProduct.neg_tmul]
    rw [hpair a c (by omega) (by omega) (-Complex.I) (-Complex.I) (Or.inr rfl) (Or.inr rfl)]
    simp only [and_true, Fin.mk.injEq]; split_ifs <;> first | rfl | exact False.elim (by omega)
  · rw [show r = ⟨2 * a, by omega⟩ from Fin.ext (by dsimp; omega),
      show s = ⟨2 * c + 1, by omega⟩ from Fin.ext (by dsimp; omega),
      complexAdaptedBasis_even K b ⟨a, by omega⟩, complexAdaptedBasis_odd K b ⟨c, by omega⟩]
    simp only [sub_eq_add_neg, ← TensorProduct.neg_tmul]
    rw [hpair a c (by omega) (by omega) (-Complex.I) Complex.I (Or.inr rfl) (Or.inl rfl)]
    have hner : (⟨2 * a, by omega⟩ : Fin (2 * K.complexDim)) ≠ ⟨2 * c + 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp [hneI.symm, hner]
  · rw [show r = ⟨2 * a + 1, by omega⟩ from Fin.ext (by dsimp; omega),
      show s = ⟨2 * c, by omega⟩ from Fin.ext (by dsimp; omega),
      complexAdaptedBasis_odd K b ⟨a, by omega⟩, complexAdaptedBasis_even K b ⟨c, by omega⟩]
    simp only [sub_eq_add_neg, ← TensorProduct.neg_tmul]
    rw [hpair a c (by omega) (by omega) Complex.I (-Complex.I) (Or.inl rfl) (Or.inr rfl)]
    have hner : (⟨2 * a + 1, by omega⟩ : Fin (2 * K.complexDim)) ≠ ⟨2 * c, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    simp [hneI, hner]
  · rw [show r = ⟨2 * a + 1, by omega⟩ from Fin.ext (by dsimp; omega),
      show s = ⟨2 * c + 1, by omega⟩ from Fin.ext (by dsimp; omega),
      complexAdaptedBasis_odd K b ⟨a, by omega⟩, complexAdaptedBasis_odd K b ⟨c, by omega⟩]
    rw [hpair a c (by omega) (by omega) Complex.I Complex.I (Or.inl rfl) (Or.inl rfl)]
    simp only [and_true, Fin.mk.injEq]; split_ifs <;> first | rfl | exact False.elim (by omega)

private noncomputable def complexAdaptedModuleBasis (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) :
    Module.Basis (Fin (2 * K.complexDim)) ℂ (ℂ ⊗[ℝ] V) := by
  have hli : LinearIndependent ℂ (complexAdaptedBasis K b) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrArg (LinearMap.BilinForm.sesqComplexification (innerₗ V)
      (complexAdaptedBasis K b i)) hc
    simp only [map_zero, map_sum, map_smul, sesq_complexAdaptedBasis K b i, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at h0
    simpa using h0
  refine Module.Basis.mk hli (fun x _ ↦ ?_)
  have hspan_b : ∀ r : Fin (2 * K.complexDim),
      (1 : ℂ) ⊗ₜ[ℝ] b r ∈ Submodule.span ℂ (Set.range (complexAdaptedBasis K b)) := by
    intro r; have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by positivity
    rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [show r = ⟨2 * a, by omega⟩ from Fin.ext (by dsimp; omega)]
      have heq : (1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ = ((Real.sqrt 2 / 2 : ℂ)) •
          (complexAdaptedBasis K b ⟨2 * a, by omega⟩ +
            complexAdaptedBasis K b ⟨2 * a + 1, by omega⟩) := by
        rw [complexAdaptedBasis_even K b ⟨a, by omega⟩, complexAdaptedBasis_odd K b ⟨a, by omega⟩,
          ← smul_add, smul_smul, show ((Real.sqrt 2 / 2 : ℂ)) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ by
            field_simp]
        have hsum : ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ -
            Complex.I ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩) + ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ +
            Complex.I ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩) =
            (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩) := by rw [two_smul]; abel
        rw [hsum, smul_smul]; norm_num
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
    · rw [show r = ⟨2 * a + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      have heq : (1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩ = ((-Complex.I * Real.sqrt 2 / 2 : ℂ)) •
          (complexAdaptedBasis K b ⟨2 * a + 1, by omega⟩ -
            complexAdaptedBasis K b ⟨2 * a, by omega⟩) := by
        rw [complexAdaptedBasis_even K b ⟨a, by omega⟩, complexAdaptedBasis_odd K b ⟨a, by omega⟩,
          ← smul_sub, smul_smul, show ((-Complex.I * Real.sqrt 2 / 2 : ℂ)) *
            ((Real.sqrt 2)⁻¹ : ℂ) = -(2⁻¹ : ℂ) * Complex.I by field_simp]
        have hdiff : ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ +
            Complex.I ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩) - ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a, by omega⟩ -
            Complex.I ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩) =
            (2 : ℂ) • (Complex.I ⊗ₜ[ℝ] b ⟨2 * a + 1, by omega⟩) := by rw [two_smul]; abel
        rw [hdiff, smul_smul, show (-(2⁻¹ : ℂ) * Complex.I) * 2 = -Complex.I by ring,
          TensorProduct.smul_tmul', smul_eq_mul, neg_mul, Complex.I_mul_I, neg_neg]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [(b.sum_repr v).symm, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [show c ⊗ₜ[ℝ] ((b.repr v).ofLp r • b r) =
        (c * ((b.repr v).ofLp r : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] b r) by
      rw [← TensorProduct.smul_tmul]; simp [TensorProduct.smul_tmul', mul_comm]]
    exact Submodule.smul_mem _ _ (hspan_b r)
  | add x₁ x₂ hx₁ hx₂ => exact Submodule.add_mem _ (hx₁ trivial) (hx₂ trivial)

@[simp]
private lemma coe_complexAdaptedModuleBasis (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) :
    ⇑(complexAdaptedModuleBasis K b) = complexAdaptedBasis K b := by
  simp [complexAdaptedModuleBasis]

private def isEvenIdx {n : ℕ} (r : Fin (2 * n)) : Bool := r.val % 2 == 0

private lemma isEvenIdx_eq_true_iff {n : ℕ} (r : Fin (2 * n)) :
    isEvenIdx r = true ↔ Even r.val := by simp [isEvenIdx, Nat.even_iff]

private lemma card_filter_even_add_not_even {n k : ℕ} (s : Set.powersetCard (Fin (2 * n)) k) :
    (s.1.filter (fun r ↦ isEvenIdx r)).card + (s.1.filter (fun r ↦ !isEvenIdx r)).card = k := by
  have hpart := s.1.card_filter_add_card_filter_not (fun r ↦ isEvenIdx r = true)
  have hfilter : s.1.filter (fun r ↦ ¬(isEvenIdx r = true)) =
      s.1.filter (fun r ↦ !isEvenIdx r) := by
    ext r; simp only [Finset.mem_filter]; cases isEvenIdx r <;> simp
  rw [← hfilter, hpart, s.2]

private lemma complexAdaptedModuleBasis_mem_typeSubmodule (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ k : Fin K.complexDim, b ⟨2 * k.val + 1, by omega⟩ = K.J (b ⟨2 * k.val, by omega⟩))
    (k : ℕ) (s : Set.powersetCard (Fin (2 * K.complexDim)) k) :
    TauCeti.exteriorPower.equivBaseChange ℂ k ((complexAdaptedModuleBasis K b).exteriorPower k s) ∈
      bidegreeSubmodule K k
        ((s.1.filter (fun r ↦ isEvenIdx r)).card) ((s.1.filter (fun r ↦ !isEvenIdx r)).card) := by
  set p := (s.1.filter (fun r ↦ isEvenIdx r)).card
  set q := (s.1.filter (fun r ↦ !isEvenIdx r)).card
  have hpq : p + q = k := card_filter_even_add_not_even s
  rw [mem_bidegreeSubmodule_iff K hpq, ← equivBaseChange_lieMap_baseChange, ← map_smul]
  congr 1
  change exteriorPower.lieMap k (K.J.toLinearMap.baseChange ℂ)
      ((complexAdaptedModuleBasis K b).exteriorPower k s) =
    (((p : ℂ) - q) * Complex.I) • ((complexAdaptedModuleBasis K b).exteriorPower k s)
  rw [exteriorPower.coe_basis, exteriorPower.ιMulti_family, exteriorPower.lieMap_apply_ιMulti]
  set f := (Set.powersetCard.ofFinEmbEquiv.symm s : Fin k → Fin (2 * K.complexDim))
  have hterm : ∀ i : Fin k,
      exteriorPower.ιMulti ℂ k (Function.update ((complexAdaptedModuleBasis K b) ∘ f) i
          ((K.J.toLinearMap.baseChange ℂ) (((complexAdaptedModuleBasis K b) ∘ f) i))) =
        (if isEvenIdx (f i) then Complex.I else -Complex.I) •
          exteriorPower.ιMulti ℂ k ((complexAdaptedModuleBasis K b) ∘ f) := by
    intro i
    have hJfi : (K.J.toLinearMap.baseChange ℂ) (((complexAdaptedModuleBasis K b) ∘ f) i) =
        (if isEvenIdx (f i) then Complex.I else -Complex.I) •
          ((complexAdaptedModuleBasis K b) ∘ f) i := by
      change (K.J.toLinearMap.baseChange ℂ) ((complexAdaptedModuleBasis K b) (f i)) =
        (if isEvenIdx (f i) then Complex.I else -Complex.I) • (complexAdaptedModuleBasis K b) (f i)
      rw [coe_complexAdaptedModuleBasis]
      rcases Nat.even_or_odd (f i).val with ⟨a, ha⟩ | ⟨a, ha⟩
      · have hev : isEvenIdx (f i) = true := (isEvenIdx_eq_true_iff _).mpr ⟨a, ha⟩
        have hfi : f i = ⟨2 * a, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev)), hfi]
        exact J_baseChange_complexAdaptedBasis_even K b hb a (by omega)
      · have hnev : isEvenIdx (f i) = false := by
          by_contra h
          obtain ⟨m, hm⟩ := (isEvenIdx_eq_true_iff _).mp (Bool.eq_true_of_not_eq_false h); omega
        have hfi : f i = ⟨2 * a + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ite_eq_right_iff.mpr (fun h ↦ by simp [h] at hnev), hfi]
        exact J_baseChange_complexAdaptedBasis_odd K b hb a (by omega)
    rw [hJfi, AlternatingMap.map_update_smul]
    congr 1; exact congrArg (exteriorPower.ιMulti ℂ k)
      (Function.update_eq_self i ((complexAdaptedModuleBasis K b) ∘ f))
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.sum_smul]
  congr 1
  have himg : Finset.univ.image f = s.1 := by
    change Finset.univ.image ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = s.1
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; exact Finset.image_orderEmbOfFin_univ s.1 s.2
  have hsum_img : ∑ i : Fin k, (if isEvenIdx (f i) then Complex.I else -Complex.I) =
      ∑ r ∈ s.1, (if isEvenIdx r then Complex.I else -Complex.I) := by
    rw [← himg, Finset.sum_image (fun x _ y _ hxy ↦
      (Set.powersetCard.ofFinEmbEquiv.symm s).injective hxy)]
  rw [hsum_img, ← Finset.sum_filter_add_sum_filter_not s.1 (fun r ↦ isEvenIdx r = true)]
  have hs1 : ∑ r ∈ s.1.filter (fun r ↦ isEvenIdx r = true),
      (if isEvenIdx r then Complex.I else -Complex.I) = (p : ℂ) * Complex.I := by
    rw [Finset.sum_congr rfl (fun r hr ↦
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_filter.mp hr).2)))]; simp [p]
  have hs2 : ∑ r ∈ s.1.filter (fun r ↦ ¬(isEvenIdx r = true)),
      (if isEvenIdx r then Complex.I else -Complex.I) = -((q : ℂ) * Complex.I) := by
    have hcongr : ∑ r ∈ s.1.filter (fun r ↦ ¬(isEvenIdx r = true)),
        (if isEvenIdx r then Complex.I else -Complex.I) =
        ∑ _r ∈ s.1.filter (fun r ↦ ¬(isEvenIdx r = true)), -Complex.I :=
      Finset.sum_congr rfl fun r hr ↦
        ite_eq_right_iff.mpr (fun h ↦ False.elim ((Finset.mem_filter.mp hr).2 h))
    rw [hcongr]
    have hqeq : s.1.filter (fun r ↦ ¬(isEvenIdx r = true)) = s.1.filter (fun r ↦ !isEvenIdx r) := by
      ext r; simp only [Finset.mem_filter]; cases isEvenIdx r <;> simp
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, hqeq, q]
  rw [hs1, hs2]; ring

private def powersetSplitEquiv (n k p q : ℕ) (hpq : p + q = k) :
    {s : Set.powersetCard (Fin (2 * n)) k // (s.1.filter (fun r ↦ isEvenIdx r)).card = p} ≃
      Set.powersetCard (Fin n) p × Set.powersetCard (Fin n) q where
  toFun s :=
    let fE : Fin n → Fin (2 * n) := fun a ↦ ⟨2 * a.val, by omega⟩
    let fO : Fin n → Fin (2 * n) := fun a ↦ ⟨2 * a.val + 1, by omega⟩
    let sE := Finset.univ.filter fun a : Fin n ↦ fE a ∈ s.1.1
    let sO := Finset.univ.filter fun a : Fin n ↦ fO a ∈ s.1.1
    have hsE : sE.card = p := by
      have himg : sE.image fE = s.1.1.filter (fun r ↦ isEvenIdx r) := by
        ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, sE]
        refine ⟨?_, fun ⟨hr, hev⟩ ↦ ?_⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨ha, (isEvenIdx_eq_true_iff _).mpr ⟨a.val, by dsimp [fE]; omega⟩⟩
        · obtain ⟨a, ha⟩ := (isEvenIdx_eq_true_iff _).mp hev
          have hlt : r.val < 2 * n := r.isLt
          have hreq : fE ⟨a, by omega⟩ = r := Fin.ext (by dsimp [fE]; omega)
          exact ⟨⟨a, by omega⟩, by rwa [hreq], hreq⟩
      rw [← s.2, ← himg, Finset.card_image_of_injective _
        (fun a b h ↦ Fin.ext (by simp [fE] at h; omega))]
    have hsO : sO.card = q := by
      have himg : sO.image fO = s.1.1.filter (fun r ↦ !isEvenIdx r) := by
        ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, sO]
        refine ⟨?_, fun ⟨hr, hnev⟩ ↦ ?_⟩
        · rintro ⟨a, ha, rfl⟩
          refine ⟨ha, ?_⟩
          by_contra h
          obtain ⟨m, hm⟩ := (isEvenIdx_eq_true_iff _).mp (by simpa using h)
          dsimp [fO] at hm; omega
        · obtain ⟨a, (ha : r.val = 2 * a + 1)⟩ := Nat.not_even_iff_odd.mp
            (fun h ↦ by simp [(isEvenIdx_eq_true_iff r).mpr h] at hnev)
          have hlt : r.val < 2 * n := r.isLt
          have han : a < n := by omega
          have hreq : fO ⟨a, han⟩ = r := Fin.ext (by dsimp [fO]; omega)
          exact ⟨⟨a, han⟩, by rwa [hreq], hreq⟩
      have hpart := card_filter_even_add_not_even s.1
      have h1 : (s.1.1.filter (fun r ↦ isEvenIdx r)).card = p := s.2
      rw [← show (s.1.1.filter (fun r ↦ !isEvenIdx r)).card = q by omega, ← himg,
        Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by simp [fO] at h; omega))]
    (⟨sE, hsE⟩, ⟨sO, hsO⟩)
  invFun pq :=
    let fE : Fin n → Fin (2 * n) := fun a ↦ ⟨2 * a.val, by omega⟩
    let fO : Fin n → Fin (2 * n) := fun a ↦ ⟨2 * a.val + 1, by omega⟩
    let s := pq.1.1.image fE ∪ pq.2.1.image fO
    have hdisj : Disjoint (pq.1.1.image fE) (pq.2.1.image fO) := by
      rw [Finset.disjoint_left]; rintro r hr1 hr2
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hr1
      obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp hr2; simp only [fE, fO, Fin.mk.injEq] at h2; omega
    have hcard1 : (pq.1.1.image fE).card = p := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by simp [fE] at h; omega)), pq.1.2]
    have hcard2 : (pq.2.1.image fO).card = q := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by simp [fO] at h; omega)), pq.2.2]
    have hfilt : s.filter (fun r ↦ isEvenIdx r) = pq.1.1.image fE := by
      ext r; simp only [s, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      refine ⟨fun ⟨h, hev⟩ ↦ ?_, ?_⟩
      · rcases h with ⟨a, ha, rfl⟩ | ⟨a, _, rfl⟩
        · exact ⟨a, ha, rfl⟩
        · obtain ⟨m, hm⟩ := (isEvenIdx_eq_true_iff _).mp hev; dsimp [fO] at hm; omega
      · rintro ⟨a, ha, rfl⟩
        exact ⟨Or.inl ⟨a, ha, rfl⟩,
          (isEvenIdx_eq_true_iff _).mpr ⟨a.val, by dsimp [fE]; omega⟩⟩
    ⟨⟨s, show s.card = k by rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2, hpq]⟩,
      by rw [hfilt, hcard1]⟩
  left_inv s := by
    ext1; ext1; ext r
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ by rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> exact ha, fun hr ↦ ?_⟩
    have hlt : r.val < 2 * n := r.isLt
    rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hreq : (⟨2 * a, by omega⟩ : Fin (2 * n)) = r := Fin.ext (by dsimp; omega)
      exact Or.inl ⟨⟨a, by omega⟩, by rwa [hreq], hreq⟩
    · have hreq : (⟨2 * a + 1, by omega⟩ : Fin (2 * n)) = r := Fin.ext (by dsimp; omega)
      exact Or.inr ⟨⟨a, by omega⟩, by rwa [hreq], hreq⟩
  right_inv pq := by
    ext1 <;> ext a <;>
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, Finset.mem_image,
        true_and] <;> constructor
    · rintro (⟨a', ha', h⟩ | ⟨a', _, h⟩) <;> simp only [Fin.mk.injEq] at h
      · rwa [← Fin.ext (by omega : a'.val = a.val)]
      · omega
    · exact fun ha ↦ Or.inl ⟨a, ha, rfl⟩
    · rintro (⟨a', _, h⟩ | ⟨a', ha', h⟩) <;> simp only [Fin.mk.injEq] at h
      · omega
      · rwa [← Fin.ext (by omega : a'.val = a.val)]
    · exact fun ha ↦ Or.inr ⟨a, ha, rfl⟩

private lemma bidegreeSubmodule_iSupIndep (K : KahlerVectorSpace V) (k : ℕ) :
    iSupIndep (fun p : Fin (k + 1) ↦ bidegreeSubmodule K k p.val (k - p.val)) := by
  have heig := Module.End.eigenspaces_iSupIndep
    ((exteriorPower.lieMap k K.J.toLinearMap).baseChange ℂ)
  have hinj : Function.Injective
      (fun p : Fin (k + 1) ↦ (((p.val : ℂ) - ((k - p.val : ℕ) : ℂ)) * Complex.I)) := by
    intro p₁ p₂ hp
    have him := congrArg Complex.im hp
    simp only [Complex.mul_im, Complex.sub_re, Complex.natCast_re, Complex.I_im, mul_one,
      Complex.sub_im, Complex.natCast_im, sub_self, Complex.I_re, mul_zero, add_zero] at him
    have hle1 : p₁.val ≤ k := by omega
    have hle2 : p₂.val ≤ k := by omega
    have hsub : (p₁.val : ℝ) - ((k : ℝ) - p₁.val) = (p₂.val : ℝ) - ((k : ℝ) - p₂.val) := by
      simpa [Nat.cast_sub hle1, Nat.cast_sub hle2] using him
    exact Fin.ext (by exact_mod_cast (by linarith : (p₁.val : ℝ) = p₂.val))
  refine (heig.comp hinj).mono fun p x hx ↦ ?_
  have hp : p.val + (k - p.val) = k := by have := p.isLt; omega
  exact Module.End.mem_eigenspace_iff.mpr ((mem_bidegreeSubmodule_iff K hp x).mp hx)

private lemma bidegreeSubmodule_iSup_eq_top (K : KahlerVectorSpace V) (k : ℕ) :
    (⨆ p : Fin (k + 1), bidegreeSubmodule K k p.val (k - p.val)) = ⊤ := by
  obtain ⟨b, hb⟩ := K.J.exists_adapted_orthonormalBasis K.norm_J K.complexDim K.finrank_eq
  let B := ((complexAdaptedModuleBasis K b).exteriorPower k).map
    (TauCeti.exteriorPower.equivBaseChange ℂ k)
  rw [eq_top_iff]; intro x _; rw [← B.sum_repr x]
  refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
  set p := (s.1.filter (fun r ↦ isEvenIdx r)).card
  have hpq := card_filter_even_add_not_even s
  exact Submodule.mem_iSup_of_mem ⟨p, by omega⟩
    (by simpa [B, p, show k - p = (s.1.filter (fun r ↦ !isEvenIdx r)).card by omega] using
      complexAdaptedModuleBasis_mem_typeSubmodule K b hb k s)

private lemma bidegreeSubmodule_finrank (K : KahlerVectorSpace V) (k p q : ℕ) :
    Module.finrank ℂ (bidegreeSubmodule K k p q) =
      if p + q = k then K.complexDim.choose p * K.complexDim.choose q else 0 := by
  by_cases hpq : p + q = k
  swap
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hpq h)),
      bidegreeSubmodule_eq_bot K hpq, finrank_bot]
  simp only [hpq, ↓reduceIte]
  obtain ⟨b, hb⟩ := K.J.exists_adapted_orthonormalBasis K.norm_J K.complexDim K.finrank_eq
  let B := ((complexAdaptedModuleBasis K b).exteriorPower k).map
    (TauCeti.exteriorPower.equivBaseChange ℂ k)
  have hind_mod := bidegreeSubmodule_iSupIndep K k
  let S : ℕ → Type := fun p' ↦ {s : Set.powersetCard (Fin (2 * K.complexDim)) k //
    (s.1.filter (fun r ↦ isEvenIdx r)).card = p'}
  let W : ℕ → Submodule ℂ (ℂ ⊗[ℝ] ⋀[ℝ]^k V) := fun p' ↦
    Submodule.span ℂ (Set.range fun s : S p' ↦ B s.1)
  have hW_le : ∀ p' : Fin (k + 1), W p'.val ≤ bidegreeSubmodule K k p'.val (k - p'.val) := by
    intro p'; rw [Submodule.span_le]; rintro x ⟨⟨s, hs⟩, rfl⟩
    have hmem := complexAdaptedModuleBasis_mem_typeSubmodule K b hb k s
    have hpart := card_filter_even_add_not_even s
    have hq' : (s.1.filter (fun r ↦ !isEvenIdx r)).card = k - p'.val := by omega
    rwa [hs, hq'] at hmem
  have hW_top : (⨆ p' : Fin (k + 1), W p'.val) = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [← B.sum_repr x]
    refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
    set p' := (s.1.filter (fun r ↦ isEvenIdx r)).card
    have hp'_le : p' ≤ k := by
      have hle := Finset.card_filter_le s.1 (fun r ↦ isEvenIdx r); have hsc : s.1.card = k := s.2
      omega
    exact Submodule.mem_iSup_of_mem ⟨p', by omega⟩ (Submodule.subset_span ⟨⟨s, rfl⟩, rfl⟩)
  have hW_eq : W p = bidegreeSubmodule K k p q := by
    set p₀ : Fin (k + 1) := ⟨p, by omega⟩
    have hsub_eq : W p₀.val = bidegreeSubmodule K k p₀.val (k - p₀.val) := by
      refine le_antisymm (hW_le p₀) fun x hx ↦ ?_
      have hx_sup : x ∈ ⨆ j : Fin (k + 1), W j.val := by rw [hW_top]; trivial
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hx_sup
      obtain ⟨f, hfmem, hfsum⟩ := hx_sup
      have hdiff : x - f p₀ ∈ ⨆ j ≠ p₀, bidegreeSubmodule K k j.val (k - j.val) := by
        rw [show x - f p₀ = ∑ j ∈ Finset.univ.erase p₀, f j by
          rw [← hfsum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
            ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p₀)]; abel]
        exact Submodule.sum_mem _ fun j hj ↦ Submodule.mem_iSup_of_mem j
          (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hj) (hW_le j (hfmem j)))
      have hzero := Submodule.disjoint_def.mp (hind_mod p₀) (x - f p₀)
        (Submodule.sub_mem _ hx (hW_le p₀ (hfmem p₀))) hdiff
      rw [sub_eq_zero.mp hzero]; exact hfmem p₀
    have hqp : k - p₀.val = q := by dsimp [p₀]; omega
    simpa [p₀, hqp] using hsub_eq
  have hli_S : LinearIndependent ℂ (fun s : S p ↦ B s.1) :=
    B.linearIndependent.comp (fun s : S p ↦ s.1) (fun _ _ h ↦ Subtype.ext h)
  have hcard : ∀ m, Fintype.card (Set.powersetCard (Fin K.complexDim) m) = K.complexDim.choose m :=
    fun m ↦ by
      rw [Fintype.card_of_subtype (Finset.powersetCard m (Finset.univ : Finset (Fin K.complexDim)))
        (fun x ↦ by simp [Set.powersetCard]), Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
  rw [← hW_eq, finrank_span_eq_card hli_S,
    Fintype.card_congr (powersetSplitEquiv K.complexDim k p q hpq), Fintype.card_prod,
    hcard p, hcard q]

/-- Distinct `(p, q)`-bidegree subspaces are mutually orthogonal in `ExteriorComplexSpace V k`. -/
theorem bidegreeSubspace_orthogonal (K : KahlerVectorSpace V) (k : ℕ) {p q r s : ℕ}
    (hne : (p, q) ≠ (r, s)) :
    bidegreeSubspace K k p q ⟂ bidegreeSubspace K k r s := by
  intro x hx y hy
  rw [mem_bidegreeSubspace_iff, bidegreeSubmodule_def] at hx hy
  have hxy := exteriorPower.sesqComplexification_eq_zero_of_mem_typeSubmodule
    (K.J.inner_apply_left K.inner_J_J) hne.symm hy hx
  have hx' := WithLp.complexificationEquivTensorLeft.apply_symm_apply x
  have hy' := WithLp.complexificationEquivTensorLeft.apply_symm_apply y
  rw [← hx', ← hy', inner_complexificationEquivTensorLeft]
  exact hxy

/-- **Bidegree `(p, q)` direct-sum decomposition of complexified exterior powers**:
1. Internal direct sum of `bidegreeSubmodule K k p (k - p)` over `p : Fin (k + 1)` in
   `ℂ ⊗[ℝ] ⋀[ℝ]^k V`,
2. Internal direct sum of `bidegreeSubspace K k p (k - p)` over `p : Fin (k + 1)` in
   `ExteriorComplexSpace V k`,
3. Orthogonal projections sum to the identity:
   `∑ p : Fin (k + 1), bidegreeProjection K k p (k - p) = 1`,
4. Hodge conjugation symmetry:
   `tmulConj _ x ∈ bidegreeSubmodule K k q p ↔ x ∈ bidegreeSubmodule K k p q`,
5. Orthogonality of distinct bidegrees, and
6. Complex dimension formula: `dim_ℂ ⋀^{p, q} V = binom(n, p) binom(n, q)` for `p + q = k`. -/
theorem bidegreeDecomposition_exterior (K : KahlerVectorSpace V) (k : ℕ) :
    DirectSum.IsInternal (fun p : Fin (k + 1) ↦ bidegreeSubmodule K k p.val (k - p.val)) ∧
      DirectSum.IsInternal (fun p : Fin (k + 1) ↦ bidegreeSubspace K k p.val (k - p.val)) ∧
      (∑ p : Fin (k + 1), bidegreeProjection K k p.val (k - p.val) =
        ContinuousLinearMap.id ℂ (ExteriorComplexSpace V k)) ∧
      (∀ (p q : ℕ) (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V),
        TauCeti.tmulConj _ x ∈ bidegreeSubmodule K k q p ↔ x ∈ bidegreeSubmodule K k p q) ∧
      (∀ (p q r s : ℕ), (p, q) ≠ (r, s) →
        Disjoint (bidegreeSubspace K k p q) (bidegreeSubspace K k r s)) ∧
      (∀ (p q : ℕ), Module.finrank ℂ (bidegreeSubmodule K k p q) =
        if p + q = k then K.complexDim.choose p * K.complexDim.choose q else 0) := by
  have hind_mod := bidegreeSubmodule_iSupIndep K k
  have hsup_mod := bidegreeSubmodule_iSup_eq_top K k
  have hint_mod := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind_mod hsup_mod
  let φ := WithLp.complexificationEquivTensorLeft (E := ⋀[ℝ]^k V)
  have hind_sub := LinearMap.iSupIndep_map φ.toLinearMap φ.injective hind_mod
  have hsup_sub : (⨆ p : Fin (k + 1), bidegreeSubspace K k p.val (k - p.val)) = ⊤ := by
    simp only [bidegreeSubspace, ← Submodule.map_iSup, hsup_mod, Submodule.map_top]; exact φ.range
  have hint_sub := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind_sub hsup_sub
  have hortho : ∀ (p q r s : ℕ), (p, q) ≠ (r, s) →
      bidegreeSubspace K k p q ⟂ bidegreeSubspace K k r s := by
    intro p q r s hne x hx y hy
    rw [mem_bidegreeSubspace_iff, bidegreeSubmodule_def] at hx hy
    have hxy := exteriorPower.sesqComplexification_eq_zero_of_mem_typeSubmodule
      (K.J.inner_apply_left K.inner_J_J) hne.symm hy hx
    have hx' : φ (WithLp.complexificationEquivTensorLeft.symm x) = x :=
      WithLp.complexificationEquivTensorLeft.apply_symm_apply x
    have hy' : φ (WithLp.complexificationEquivTensorLeft.symm y) = y :=
      WithLp.complexificationEquivTensorLeft.apply_symm_apply y
    rw [← hx', ← hy', inner_complexificationEquivTensorLeft]
    exact hxy
  have hproj_sum : ∑ p : Fin (k + 1), bidegreeProjection K k p.val (k - p.val) =
      ContinuousLinearMap.id ℂ (ExteriorComplexSpace V k) := by
    ext z
    have hz : z ∈ (⨆ p : Fin (k + 1), bidegreeSubspace K k p.val (k - p.val)) := by
      rw [hsup_sub]; trivial
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hz
    obtain ⟨f, hfmem, hfsum⟩ := hz
    rw [← hfsum, sum_apply, ContinuousLinearMap.coe_id', id_eq,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · exact bidegreeProjection_apply_of_mem K (hfmem p)
    · intro q _ hqp
      rw [bidegreeProjection_def]
      exact (Submodule.starProjection_apply_eq_zero_iff _).mpr fun x hx ↦
        (hortho _ _ _ _ (fun h ↦ hqp (Fin.ext (congrArg Prod.fst h)))).inner_eq hx (hfmem p)
    · simp
  exact ⟨hint_mod, hint_sub, hproj_sum,
    fun _ _ _ ↦ exteriorPower.tmulConj_mem_typeSubmodule_iff,
    fun p q r s hne ↦ (hortho p q r s hne).disjoint,
    bidegreeSubmodule_finrank K k⟩

end BidegreeDecomposition


end Geometry.Kahler.LinearHodge
