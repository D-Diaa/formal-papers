module

public import PaperLib.NumericalAnalysis.Approximation.PositiveQuadrature
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.MvPolynomial
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polynomial Spaces, Moment Equations, and Tensor-Product Cubature

Reusable multivariate polynomial space and moment-equation infrastructure on $\Omega \subseteq
\mathbb{R}^d$:

1. **Continuous polynomial restriction spaces**: `Quadrature.polyEvalContLM`,
   `Quadrature.polySubmodule d p Ω`, membership characterization, monotonicity, and dimension bounds
   via `TauCeti.polynomialEvalₗ`, `TauCeti.polynomialsDegLE`, and
   `TauCeti.finrank_restrictTotalDegree`.
2. **Multivariate polynomial Vandermonde matrices and moment equations**:
   `Quadrature.polyVandermonde`, `Quadrature.momentVec`, `Quadrature.momentResidual`,
   characterization of exactness on `restrictTotalDegree` and `Quadrature.IsExactQuadrature`,
   basis-change covariance and vanishing invariance, and zero-weight node elimination.
3. **Tensor-product polynomial decomposition and product cubature**: coordinate splitting via
   `Fin.append`, algebraic and evaluation decompositions on `Fin (d₁ + d₂)`, product exactness
   via `Quadrature.isExactQuadrature_prod`, and strict-inclusion witnesses.
4. **Non-vacuity and sharpness witnesses**: `Fin 2` witnesses on $[0, 1]^2$ for $p = 1$.

## Main declarations

* `Quadrature.polyEvalContLM`, `Quadrature.polySubmodule`, `Quadrature.mem_polySubmodule_iff`,
  `Quadrature.polySubmodule_mono`, `Quadrature.one_mem_polySubmodule`,
  `Quadrature.finrank_polySubmodule_le`, `Quadrature.finrank_polySubmodule_univ`.
* `Quadrature.polyVandermonde`, `Quadrature.momentVec`, `Quadrature.momentResidual`,
  `Quadrature.momentResidual_eq_zero_iff_forall_restrictTotalDegree`,
  `Quadrature.isExactQuadrature_polySubmodule_iff_momentResidual_eq_zero`,
  `Quadrature.momentResidual_changeOfBasis`,
  `Quadrature.momentResidual_changeOfBasis_eq_zero_iff`, `Quadrature.drop_zero_weight_exact`.
* `Quadrature.exists_sum_rename_mul_of_mem_restrictTotalDegree`,
  `Quadrature.exists_sum_mul_eval_of_mem_restrictTotalDegree`,
  `Quadrature.isExact_tensorProduct_restrictTotalDegree`,
  `Quadrature.isExact_tensorProduct_restrictTotalDegree_of_integrable`,
  `Quadrature.strict_inclusion_block_monomial`.
* `Quadrature.isExactQuadrature_midpoint_unitSquare`,
  `Quadrature.isExactQuadrature_tensorTrapezoid_unitSquare`,
  `Quadrature.drop_zero_weight_unitSquare_witness`,
  `Quadrature.not_isExactQuadrature_origin_unitSquare`,
  `Quadrature.not_isExactQuadrature_midpoint_deg_two_unitSquare`,
  `Quadrature.bilinear_monomial_not_mem_polySubmodule_one_unitSquare`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Quadrature

/-! ### 1. Domain polynomial restriction and continuous polynomial subspaces -/

section PolySubmodule

/-- Continuous restriction of real multivariate polynomials in `d` variables to `Ω`. -/
def polyEvalContLM (d : ℕ) (Ω : Set (Fin d → ℝ)) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] C(Ω, ℝ) where
  toFun P := ⟨fun x ↦ P.eval x.1, (MvPolynomial.continuous_eval P).comp continuous_subtype_val⟩
  map_add' P Q := by ext x; simp
  map_smul' c P := by ext x; simp

/-- Definitional equation for `Quadrature.polyEvalContLM`. -/
theorem polyEvalContLM_def (d : ℕ) (Ω : Set (Fin d → ℝ)) (P : MvPolynomial (Fin d) ℝ) :
    polyEvalContLM d Ω P =
      ⟨fun x : Ω ↦ P.eval x.1, (MvPolynomial.continuous_eval P).comp continuous_subtype_val⟩ := rfl

@[simp, grind =] theorem polyEvalContLM_apply (d : ℕ) (Ω : Set (Fin d → ℝ))
    (P : MvPolynomial (Fin d) ℝ) (x : Ω) : polyEvalContLM d Ω P x = P.eval x.1 := rfl

@[simp] theorem polyEvalContLM_C (d : ℕ) (Ω : Set (Fin d → ℝ)) (c : ℝ) :
    polyEvalContLM d Ω (MvPolynomial.C c) = ContinuousMap.const Ω c := by ext x; simp

@[simp] theorem polyEvalContLM_one (d : ℕ) (Ω : Set (Fin d → ℝ)) :
    polyEvalContLM d Ω 1 = 1 := by ext x; simp

@[simp] theorem polyEvalContLM_X (d : ℕ) (Ω : Set (Fin d → ℝ)) (i : Fin d) :
    polyEvalContLM d Ω (MvPolynomial.X i) =
      ⟨fun x : Ω ↦ x.1 i, (continuous_apply i).comp continuous_subtype_val⟩ := by ext x; simp

/-- `polyEvalContLM` agrees with `TauCeti.polynomialEvalₗ` via `EuclideanSpace.equiv`. -/
theorem polyEvalContLM_eval_eq_polynomialEvalₗ (d : ℕ) (Ω : Set (Fin d → ℝ))
    (P : MvPolynomial (Fin d) ℝ) (x : Ω) :
    polyEvalContLM d Ω P x =
      TauCeti.polynomialEvalₗ (Fin d) P ((EuclideanSpace.equiv (Fin d) ℝ).symm x.1) := by
  simp [TauCeti.polynomialEvalₗ_apply]

/-- On `Set.univ`, `polyEvalContLM` is injective. -/
theorem polyEvalContLM_univ_injective (d : ℕ) :
    Function.Injective (polyEvalContLM d Set.univ) := fun _ _ hPQ ↦
  MvPolynomial.funext fun x ↦ by simpa using DFunLike.congr_fun hPQ ⟨x, Set.mem_univ x⟩

/-- Subspace of `C(Ω, ℝ)` of restrictions of multivariate polynomials of total degree `≤ p`. -/
def polySubmodule (d p : ℕ) (Ω : Set (Fin d → ℝ)) : Submodule ℝ C(Ω, ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin d) ℝ p).map (polyEvalContLM d Ω)

/-- Definitional unfolding of `Quadrature.polySubmodule`. -/
theorem polySubmodule_def (d p : ℕ) (Ω : Set (Fin d → ℝ)) :
    polySubmodule d p Ω =
      (MvPolynomial.restrictTotalDegree (Fin d) ℝ p).map (polyEvalContLM d Ω) := rfl

@[simp, grind =] theorem mem_polySubmodule_iff {d p : ℕ} {Ω : Set (Fin d → ℝ)} {f : C(Ω, ℝ)} :
    f ∈ polySubmodule d p Ω ↔
      ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ p ∧ ∀ x : Ω, f x = P.eval x.1 := by
  rw [polySubmodule_def, Submodule.mem_map]; refine ⟨?_, ?_⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, (MvPolynomial.mem_restrictTotalDegree (Fin d) p P).mp hP, fun _ ↦ rfl⟩
  · rintro ⟨P, hP, hfeq⟩
    exact ⟨P, (MvPolynomial.mem_restrictTotalDegree (Fin d) p P).mpr hP,
      ContinuousMap.ext fun x ↦ (hfeq x).symm⟩

/-- Equality-form membership characterization for `Quadrature.polySubmodule`. -/
theorem mem_polySubmodule_iff_eq {d p : ℕ} {Ω : Set (Fin d → ℝ)} {f : C(Ω, ℝ)} :
    f ∈ polySubmodule d p Ω ↔
      ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ p ∧ polyEvalContLM d Ω P = f := by
  rw [polySubmodule_def, Submodule.mem_map]; simp only [MvPolynomial.mem_restrictTotalDegree]

/-- If `P.totalDegree ≤ p`, then `polyEvalContLM d Ω P ∈ polySubmodule d p Ω`. -/
theorem polyEvalContLM_mem_polySubmodule {d p : ℕ} (Ω : Set (Fin d → ℝ))
    {P : MvPolynomial (Fin d) ℝ} (hP : P.totalDegree ≤ p) :
    polyEvalContLM d Ω P ∈ polySubmodule d p Ω :=
  mem_polySubmodule_iff.mpr ⟨P, hP, fun _ ↦ rfl⟩

/-- Monotonicity of `polySubmodule` in the total-degree bound `p`. -/
theorem polySubmodule_mono {d p₁ p₂ : ℕ} {Ω : Set (Fin d → ℝ)} (hp : p₁ ≤ p₂) :
    polySubmodule d p₁ Ω ≤ polySubmodule d p₂ Ω :=
  Submodule.map_mono (MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ hp)

/-- Constant functions belong to `polySubmodule d p Ω` for every degree bound `p`. -/
theorem const_mem_polySubmodule (d p : ℕ) (Ω : Set (Fin d → ℝ)) (c : ℝ) :
    ContinuousMap.const Ω c ∈ polySubmodule d p Ω :=
  mem_polySubmodule_iff.mpr ⟨MvPolynomial.C c, by simp, fun _ ↦ by simp⟩

/-- The constant function `1 : C(Ω, ℝ)` belongs to `polySubmodule d p Ω` for every `p`. -/
theorem one_mem_polySubmodule (d p : ℕ) (Ω : Set (Fin d → ℝ)) :
    (1 : C(Ω, ℝ)) ∈ polySubmodule d p Ω :=
  mem_polySubmodule_iff.mpr ⟨1, by simp, fun _ ↦ by simp⟩

/-- Every coordinate projection `x ↦ x.1 i` belongs to `polySubmodule d p Ω` when `1 ≤ p`. -/
theorem coord_mem_polySubmodule {d p : ℕ} (hp : 1 ≤ p) (Ω : Set (Fin d → ℝ)) (i : Fin d) :
    (⟨fun x : Ω ↦ x.1 i, (continuous_apply i).comp continuous_subtype_val⟩ : C(Ω, ℝ)) ∈
      polySubmodule d p Ω :=
  mem_polySubmodule_iff.mpr
    ⟨MvPolynomial.X i, (MvPolynomial.totalDegree_X i).le.trans hp, fun _ ↦ by simp⟩

instance instFiniteDimensionalPolySubmodule (d p : ℕ) (Ω : Set (Fin d → ℝ)) :
    FiniteDimensional ℝ (polySubmodule d p Ω) :=
  inferInstanceAs
    (Module.Finite ℝ ((MvPolynomial.restrictTotalDegree (Fin d) ℝ p).map (polyEvalContLM d Ω)))

/-- Upper bound on `Module.finrank ℝ (polySubmodule d p Ω)` via
`TauCeti.finrank_restrictTotalDegree`. -/
theorem finrank_polySubmodule_le (d p : ℕ) (Ω : Set (Fin d → ℝ)) :
    Module.finrank ℝ (polySubmodule d p Ω) ≤ (p + d).choose d := by
  have hle : Module.finrank ℝ (polySubmodule d p Ω) ≤
      Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p) := by
    rw [polySubmodule_def]; exact Submodule.finrank_map_le (polyEvalContLM d Ω) _
  simpa [TauCeti.finrank_restrictTotalDegree] using hle

/-- On `Set.univ`, `polySubmodule d p Set.univ` is linearly equivalent to
`TauCeti.polynomialsDegLE (Fin d) p`. -/
def polySubmoduleUnivEquivPolynomialsDegLE (d p : ℕ) :
    polySubmodule d p Set.univ ≃ₗ[ℝ] TauCeti.polynomialsDegLE (Fin d) p where
  toFun f := ⟨fun u ↦ f.1 ⟨u, Set.mem_univ _⟩, by
    obtain ⟨P, hP, hfeq⟩ := mem_polySubmodule_iff.mp f.2
    rw [TauCeti.mem_polynomialsDegLE_iff]
    exact ⟨P, hP, funext fun u ↦ by simp [TauCeti.polynomialEvalₗ_apply, hfeq]⟩⟩
  invFun g := ⟨⟨fun x ↦ g.1 ((EuclideanSpace.equiv (Fin d) ℝ).symm x.1), by
    obtain ⟨P, -, hPg⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin d)).mp g.2
    rw [show (fun x : (Set.univ : Set (Fin d → ℝ)) ↦ (g : EuclideanSpace ℝ (Fin d) → ℝ)
        ((EuclideanSpace.equiv (Fin d) ℝ).symm x.1)) = fun x ↦ P.eval x.1 from
      funext fun x ↦ by simp [← hPg, TauCeti.polynomialEvalₗ_apply]]
    exact (MvPolynomial.continuous_eval P).comp continuous_subtype_val⟩, by
    obtain ⟨P, hP, hPg⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin d)).mp g.2
    exact mem_polySubmodule_iff.mpr
      ⟨P, hP, fun x ↦ by simp [← hPg, TauCeti.polynomialEvalₗ_apply]⟩⟩
  left_inv _ := Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext <| funext fun _ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On `Set.univ`, `polySubmodule d p Set.univ` has dimension `(p + d).choose d`. -/
theorem finrank_polySubmodule_univ (d p : ℕ) :
    Module.finrank ℝ (polySubmodule d p Set.univ) = (p + d).choose d := by
  rw [(polySubmoduleUnivEquivPolynomialsDegLE d p).finrank_eq,
    TauCeti.finrank_polynomialsDegLE, Fintype.card_fin]

end PolySubmodule

/-! ### 2. Multivariate polynomial Vandermonde matrices and moment equations -/

section MomentEquations

/-- The multivariate polynomial Vandermonde matrix `(φ i).eval (x k)`. -/
def polyVandermonde {d : ℕ} {ι κ : Type*} (φ : ι → MvPolynomial (Fin d) ℝ)
    (x : κ → (Fin d → ℝ)) : Matrix ι κ ℝ := Matrix.of fun i k ↦ (φ i).eval (x k)

/-- Definitional equation for `Quadrature.polyVandermonde`. -/
theorem polyVandermonde_def {d : ℕ} {ι κ : Type*} (φ : ι → MvPolynomial (Fin d) ℝ)
    (x : κ → (Fin d → ℝ)) : polyVandermonde φ x = Matrix.of fun i k ↦ (φ i).eval (x k) := rfl

@[simp, grind =] theorem polyVandermonde_apply {d : ℕ} {ι κ : Type*}
    (φ : ι → MvPolynomial (Fin d) ℝ) (x : κ → (Fin d → ℝ)) (i : ι) (k : κ) :
    polyVandermonde φ x i k = (φ i).eval (x k) := rfl

/-- Applying `polyVandermonde φ x *ᵥ w` evaluates the quadrature sum at each basis polynomial. -/
theorem polyVandermonde_mulVec_apply {d : ℕ} {ι κ : Type*} [Fintype κ]
    (φ : ι → MvPolynomial (Fin d) ℝ) (x : κ → (Fin d → ℝ)) (w : κ → ℝ) (i : ι) :
    (polyVandermonde φ x *ᵥ w) i = ∑ k : κ, w k * (φ i).eval (x k) := by
  simp only [Matrix.mulVec, dotProduct, polyVandermonde_apply, mul_comm]

/-- The moment vector `i ↦ ∫ x, (φ i).eval x ∂μ`. -/
def momentVec {d : ℕ} {ι : Type*} (μ : Measure (Fin d → ℝ))
    (φ : ι → MvPolynomial (Fin d) ℝ) : ι → ℝ := fun i ↦ ∫ x, (φ i).eval x ∂μ

/-- Definitional equation for `Quadrature.momentVec`. -/
theorem momentVec_def {d : ℕ} {ι : Type*} (μ : Measure (Fin d → ℝ))
    (φ : ι → MvPolynomial (Fin d) ℝ) : momentVec μ φ = fun i ↦ ∫ x, (φ i).eval x ∂μ := rfl

@[simp, grind =] theorem momentVec_apply {d : ℕ} {ι : Type*} (μ : Measure (Fin d → ℝ))
    (φ : ι → MvPolynomial (Fin d) ℝ) (i : ι) : momentVec μ φ i = ∫ x, (φ i).eval x ∂μ := rfl

/-- The moment residual vector `polyVandermonde φ x *ᵥ w - momentVec μ φ`. -/
def momentResidual {d : ℕ} {ι κ : Type*} [Fintype κ] (μ : Measure (Fin d → ℝ))
    (φ : ι → MvPolynomial (Fin d) ℝ) (x : κ → (Fin d → ℝ)) (w : κ → ℝ) : ι → ℝ :=
  polyVandermonde φ x *ᵥ w - momentVec μ φ

/-- Definitional equation for `Quadrature.momentResidual`. -/
theorem momentResidual_def {d : ℕ} {ι κ : Type*} [Fintype κ] (μ : Measure (Fin d → ℝ))
    (φ : ι → MvPolynomial (Fin d) ℝ) (x : κ → (Fin d → ℝ)) (w : κ → ℝ) :
    momentResidual μ φ x w = polyVandermonde φ x *ᵥ w - momentVec μ φ := rfl

@[simp, grind =] theorem momentResidual_apply {d : ℕ} {ι κ : Type*} [Fintype κ]
    (μ : Measure (Fin d → ℝ)) (φ : ι → MvPolynomial (Fin d) ℝ) (x : κ → (Fin d → ℝ))
    (w : κ → ℝ) (i : ι) :
    momentResidual μ φ x w i = (∑ k : κ, w k * (φ i).eval (x k)) - ∫ y, (φ i).eval y ∂μ := by
  simp [momentResidual_def, polyVandermonde_mulVec_apply]

/-- Integrability on a spanning family `φ` of `restrictTotalDegree (Fin d) ℝ p` transfers to all
polynomials of total degree at most `p`. -/
theorem integrable_eval_of_mem_restrictTotalDegree {d p : ℕ} {ι : Type*}
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    (hspan : Submodule.span ℝ (Set.range φ) = MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hint : ∀ i, Integrable (fun y ↦ (φ i).eval y) μ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    Integrable (fun y ↦ P.eval y) μ := by
  rw [← hspan] at hP
  induction hP using Submodule.span_induction with
  | mem Q hQ => obtain ⟨i, rfl⟩ := hQ; exact hint i
  | zero => simp
  | add Q R _ _ ihQ ihR =>
    rw [show (fun y ↦ (Q + R).eval y) = (fun y ↦ Q.eval y) + fun y ↦ R.eval y from
      funext fun _ ↦ by simp]; exact ihQ.add ihR
  | smul c Q _ ihQ =>
    rw [show (fun y ↦ (c • Q).eval y) = fun y ↦ c * Q.eval y from
      funext fun _ ↦ by simp [Algebra.smul_def]]; exact ihQ.const_mul c

/-- Zero moment residual on a spanning family `φ` of `restrictTotalDegree (Fin d) ℝ p` is
equivalent to exact integration of every polynomial of total degree at most `p`. -/
theorem momentResidual_eq_zero_iff_forall_restrictTotalDegree {d p : ℕ} {ι κ : Type*} [Fintype κ]
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    {x : κ → (Fin d → ℝ)} {w : κ → ℝ}
    (hspan : Submodule.span ℝ (Set.range φ) = MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hint : ∀ i, Integrable (fun y ↦ (φ i).eval y) μ) :
    momentResidual μ φ x w = 0 ↔
      ∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
        ∑ k : κ, w k * P.eval (x k) = ∫ y, P.eval y ∂μ := by
  refine ⟨fun hres P hP ↦ ?_, fun hexact ↦ by
    ext i; rw [Pi.zero_apply, momentResidual_apply, sub_eq_zero]
    exact hexact (φ i) (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)⟩
  rw [← hspan] at hP
  suffices Integrable (fun y ↦ P.eval y) μ ∧ ∑ k : κ, w k * P.eval (x k) = ∫ y, P.eval y ∂μ
    from this.2
  induction hP using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨i, rfl⟩ := hQ; exact ⟨hint i, sub_eq_zero.mp (by simpa using congrFun hres i)⟩
  | zero => exact ⟨by simp, by simp⟩
  | add Q R _ _ ihQ ihR =>
    refine ⟨(show (fun y ↦ (Q + R).eval y) = (fun y ↦ Q.eval y) + fun y ↦ R.eval y from
      funext fun _ ↦ by simp) ▸ ihQ.1.add ihR.1, ?_⟩
    simp only [map_add, mul_add, Finset.sum_add_distrib, ihQ.2, ihR.2, ← integral_add ihQ.1 ihR.1]
  | smul c Q _ ihQ =>
    refine ⟨(show (fun y ↦ (c • Q).eval y) = fun y ↦ c * Q.eval y from
      funext fun _ ↦ by simp [Algebra.smul_def]) ▸ ihQ.1.const_mul c, ?_⟩
    rw [show ∑ k : κ, w k * (c • Q).eval (x k) = c * ∑ k : κ, w k * Q.eval (x k) by
        simp [Algebra.smul_def, Finset.mul_sum, mul_left_comm (w _) c],
      show ∫ y, (c • Q).eval y ∂μ = c * ∫ y, Q.eval y ∂μ by
        simp [Algebra.smul_def, integral_const_mul], ihQ.2]

/-- Bridge between `Quadrature.IsExactQuadrature` on `polySubmodule d p Ω` for `ν : Measure Ω` and
vanishing of `momentResidual (ν.map Subtype.val)`. -/
theorem isExactQuadrature_polySubmodule_iff_momentResidual_map_eq_zero
    {d p : ℕ} {ι κ : Type*} [Fintype κ] {Ω : Set (Fin d → ℝ)}
    {ν : Measure Ω} {φ : ι → MvPolynomial (Fin d) ℝ} {x : κ → Ω} {w : κ → ℝ}
    (hspan : Submodule.span ℝ (Set.range φ) = MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hint : ∀ i, Integrable (fun y : Ω ↦ (φ i).eval y.1) ν) :
    IsExactQuadrature ν (polySubmodule d p Ω) x w ↔
      momentResidual (ν.map Subtype.val) φ (fun k ↦ (x k : Fin d → ℝ)) w = 0 := by
  have hint_map : ∀ i, Integrable (fun y ↦ (φ i).eval y) (ν.map Subtype.val) := fun i ↦ by
    rw [integrable_map_measure (MvPolynomial.continuous_eval (φ i)).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable]; exact hint i
  rw [momentResidual_eq_zero_iff_forall_restrictTotalDegree hspan hint_map, isExactQuadrature_iff]
  refine ⟨fun h P hP ↦ ?_, fun h f hf ↦ ?_⟩
  · have hmem : polyEvalContLM d Ω P ∈ polySubmodule d p Ω :=
      polyEvalContLM_mem_polySubmodule Ω ((MvPolynomial.mem_restrictTotalDegree (Fin d) p P).mp hP)
    simpa only [polyEvalContLM_apply, RCLike.ofReal_real_eq_id, id_eq,
      integral_map_of_stronglyMeasurable measurable_subtype_coe
        (MvPolynomial.continuous_eval P).stronglyMeasurable] using h (polyEvalContLM d Ω P) hmem
  · obtain ⟨P, hP, hfeq⟩ := mem_polySubmodule_iff.mp hf
    have hq := h P ((MvPolynomial.mem_restrictTotalDegree (Fin d) p P).mpr hP)
    have hsum : ∑ k : κ, (w k : ℝ) * f (x k) = ∑ k : κ, w k * P.eval (x k : Fin d → ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hfeq (x k)]
    have hint_eq : ∫ y : Ω, f y ∂ν = ∫ y, P.eval y ∂(ν.map Subtype.val) := by
      rw [integral_map_of_stronglyMeasurable measurable_subtype_coe
        (MvPolynomial.continuous_eval P).stronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall hfeq)
    simp only [RCLike.ofReal_real_eq_id, id_eq, hsum, hint_eq, hq]

/-- Bridge between `Quadrature.IsExactQuadrature` on `polySubmodule d p Ω` with `Measure.comap
Subtype.val μ` and vanishing of `momentResidual (μ.restrict Ω) φ x w` when all nodes lie in `Ω`.
-/
theorem isExactQuadrature_polySubmodule_iff_momentResidual_eq_zero
    {d p : ℕ} {ι κ : Type*} [Fintype κ] {Ω : Set (Fin d → ℝ)} (hΩ : MeasurableSet Ω)
    {μ : Measure (Fin d → ℝ)} {φ : ι → MvPolynomial (Fin d) ℝ}
    {x : κ → (Fin d → ℝ)} (hx : ∀ k, x k ∈ Ω) {w : κ → ℝ}
    (hspan : Submodule.span ℝ (Set.range φ) = MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hint : ∀ i, IntegrableOn (fun y ↦ (φ i).eval y) Ω μ) :
    IsExactQuadrature (Measure.comap Subtype.val μ) (polySubmodule d p Ω)
        (fun k ↦ ⟨x k, hx k⟩) w ↔ momentResidual (μ.restrict Ω) φ x w = 0 := by
  have hint_comap :
      ∀ i, Integrable (fun y : Ω ↦ (φ i).eval y.1) (Measure.comap Subtype.val μ) := fun i ↦ by
    change Integrable ((fun y ↦ (φ i).eval y) ∘ Subtype.val) (Measure.comap Subtype.val μ)
    rw [← (MeasurableEmbedding.subtype_coe hΩ).integrable_map_iff, map_comap_subtype_coe hΩ]
    exact hint i
  have hbridge := isExactQuadrature_polySubmodule_iff_momentResidual_map_eq_zero
    (ν := Measure.comap Subtype.val μ) (x := fun k ↦ (⟨x k, hx k⟩ : Ω)) (w := w) hspan hint_comap
  simpa only [map_comap_subtype_coe hΩ] using hbridge

/-- Vandermonde matrix transformation under linear basis change `φ' i = ∑ j, C i j • φ j`. -/
theorem polyVandermonde_changeOfBasis {d : ℕ} {ι ι' κ : Type*} [Fintype ι]
    (C : Matrix ι' ι ℝ) {φ : ι → MvPolynomial (Fin d) ℝ} {φ' : ι' → MvPolynomial (Fin d) ℝ}
    (hφ' : ∀ i, φ' i = ∑ j, C i j • φ j) (x : κ → (Fin d → ℝ)) :
    polyVandermonde φ' x = C * polyVandermonde φ x := by
  ext i k; simp [polyVandermonde_apply, Matrix.mul_apply, hφ' i]

/-- Moment vector transformation under linear basis change when `φ` is `μ`-integrable. -/
theorem momentVec_changeOfBasis {d : ℕ} {ι ι' : Type*} [Fintype ι]
    {μ : Measure (Fin d → ℝ)} (C : Matrix ι' ι ℝ)
    {φ : ι → MvPolynomial (Fin d) ℝ} {φ' : ι' → MvPolynomial (Fin d) ℝ}
    (hφ' : ∀ i, φ' i = ∑ j, C i j • φ j) (hint : ∀ j, Integrable (fun y ↦ (φ j).eval y) μ) :
    momentVec μ φ' = C *ᵥ momentVec μ φ := by
  ext i
  rw [momentVec_apply, show (fun y ↦ (φ' i).eval y) = fun y ↦ ∑ j, C i j * (φ j).eval y from
    funext fun y ↦ by simp [hφ' i], integral_finsetSum _ fun j _ ↦ (hint j).const_mul (C i j)]
  simp [Matrix.mulVec, dotProduct, integral_const_mul]

/-- Moment residual covariance under a change of polynomial basis `φ' i = ∑ j, C i j • φ j`. -/
theorem momentResidual_changeOfBasis {d : ℕ} {ι ι' κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (Fin d → ℝ)} (C : Matrix ι' ι ℝ)
    {φ : ι → MvPolynomial (Fin d) ℝ} {φ' : ι' → MvPolynomial (Fin d) ℝ}
    (hφ' : ∀ i, φ' i = ∑ j, C i j • φ j) (hint : ∀ j, Integrable (fun y ↦ (φ j).eval y) μ)
    (x : κ → (Fin d → ℝ)) (w : κ → ℝ) :
    momentResidual μ φ' x w = C *ᵥ momentResidual μ φ x w := by
  rw [momentResidual_def, momentResidual_def, polyVandermonde_changeOfBasis C hφ' x,
    momentVec_changeOfBasis C hφ' hint, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]

/-- Vanishing of the moment residual is invariant under an invertible change of basis. -/
theorem momentResidual_changeOfBasis_eq_zero_iff {d : ℕ} {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {μ : Measure (Fin d → ℝ)} {C : Matrix ι ι ℝ} (hC : IsUnit C)
    {φ φ' : ι → MvPolynomial (Fin d) ℝ} (hφ' : ∀ i, φ' i = ∑ j, C i j • φ j)
    (hint : ∀ j, Integrable (fun y ↦ (φ j).eval y) μ) (x : κ → (Fin d → ℝ)) (w : κ → ℝ) :
    momentResidual μ φ' x w = 0 ↔ momentResidual μ φ x w = 0 := by
  rw [momentResidual_changeOfBasis C hφ' hint x w]; obtain ⟨U, rfl⟩ := hC
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  calc momentResidual μ φ x w
      = ((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) *ᵥ
          ((U : Matrix ι ι ℝ) *ᵥ momentResidual μ φ x w) := by
          rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    _ = 0 := by simp [h]

/-- Dropping a node `k` with weight `w k = 0` via `k.succAbove` leaves `momentResidual` unchanged.
-/
theorem momentResidual_succAbove_of_weight_zero {d n : ℕ} {ι : Type*} {μ : Measure (Fin d → ℝ)}
    {φ : ι → MvPolynomial (Fin d) ℝ} {x : Fin (n + 1) → (Fin d → ℝ)} {w : Fin (n + 1) → ℝ}
    (k : Fin (n + 1)) (hwk : w k = 0) :
    momentResidual μ φ (x ∘ k.succAbove) (w ∘ k.succAbove) = momentResidual μ φ x w := by
  ext i; simp only [momentResidual_apply, Function.comp_apply, sub_left_inj]
  rw [Fin.sum_univ_succAbove (fun j ↦ w j * (φ i).eval (x j)) k, hwk, zero_mul, zero_add]

/-- Dropping a node `k` with weight `w k = 0` preserves `Quadrature.IsExactQuadrature`. -/
theorem isExactQuadrature_succAbove_of_weight_zero {X 𝕜 : Type*} {n : ℕ} [TopologicalSpace X]
    [MeasurableSpace X] [RCLike 𝕜] {μ : Measure X} {V : Submodule 𝕜 C(X, 𝕜)}
    {x : Fin (n + 1) → X} {w : Fin (n + 1) → ℝ} (k : Fin (n + 1)) (hwk : w k = 0) :
    IsExactQuadrature μ V (x ∘ k.succAbove) (w ∘ k.succAbove) ↔ IsExactQuadrature μ V x w := by
  simp only [isExactQuadrature_iff]; refine forall₂_congr fun f _ ↦ ?_
  rw [Fin.sum_univ_succAbove (fun j ↦ (w j : 𝕜) * f (x j)) k, hwk]; simp

/-- Removing a zero-weight node `k` (`w k = 0`) from `(x, w)` via `k.succAbove` preserves node
membership in `Ω`, weight nonnegativity, and exactness on `restrictTotalDegree`. -/
theorem drop_zero_weight_exact {d p n : ℕ} {Ω : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)}
    {x : Fin (n + 1) → (Fin d → ℝ)} {w : Fin (n + 1) → ℝ} (k : Fin (n + 1)) (hwk : w k = 0)
    (hx : ∀ i, x i ∈ Ω) (hw : ∀ i, 0 ≤ w i)
    (hexact : ∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
      ∑ i : Fin (n + 1), w i * P.eval (x i) = ∫ y, P.eval y ∂μ) :
    (∀ i : Fin n, x (k.succAbove i) ∈ Ω) ∧ (∀ i : Fin n, 0 ≤ w (k.succAbove i)) ∧
      (∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
        ∑ i : Fin n, w (k.succAbove i) * P.eval (x (k.succAbove i)) = ∫ y, P.eval y ∂μ) := by
  refine ⟨fun i ↦ hx (k.succAbove i), fun i ↦ hw (k.succAbove i), fun P hP ↦ ?_⟩
  rw [← zero_add (∑ i : Fin n, _), ← zero_mul (P.eval (x k)), ← hwk,
    ← Fin.sum_univ_succAbove (fun j ↦ w j * P.eval (x j)) k]
  exact hexact P hP

end MomentEquations

/-! ### 3. Tensor-product polynomial decomposition and product cubature -/

section TensorProduct

private lemma fin_castAdd_ne_natAdd {d₁ d₂ : ℕ} (i : Fin d₁) (j : Fin d₂) :
    Fin.castAdd d₂ i ≠ Fin.natAdd d₁ j := fun h ↦ by
  have hv := congrArg Fin.val h; simp at hv; omega

private lemma aeval_finAddCases_left_mem_restrictTotalDegree {d₁ d₂ p : ℕ}
    {P : MvPolynomial (Fin (d₁ + d₂)) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p) (y : Fin d₂ → ℝ) :
    MvPolynomial.aeval (Fin.addCases (fun i ↦ MvPolynomial.X i) (fun j ↦ MvPolynomial.C (y j))) P ∈
      MvPolynomial.restrictTotalDegree (Fin d₁) ℝ p :=
  MvPolynomial.aeval_mem_restrictTotalDegree
    (fun k ↦ by cases k using Fin.addCases <;> simp [MvPolynomial.totalDegree_X]) hP

private lemma eval_aeval_finAddCases_left {d₁ d₂ : ℕ} (P : MvPolynomial (Fin (d₁ + d₂)) ℝ)
    (x : Fin d₁ → ℝ) (y : Fin d₂ → ℝ) :
    (MvPolynomial.aeval (Fin.addCases (fun i ↦ MvPolynomial.X i)
      (fun j ↦ MvPolynomial.C (y j))) P).eval x = P.eval (Fin.append x y) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => simp [ihp, ihq]
  | mul_X _ k ih => cases k using Fin.addCases <;> simp [ih]

private lemma aeval_finAddCases_right_mem_restrictTotalDegree {d₁ d₂ p : ℕ}
    {P : MvPolynomial (Fin (d₁ + d₂)) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p) (x : Fin d₁ → ℝ) :
    MvPolynomial.aeval (Fin.addCases (fun i ↦ MvPolynomial.C (x i)) (fun j ↦ MvPolynomial.X j)) P ∈
      MvPolynomial.restrictTotalDegree (Fin d₂) ℝ p :=
  MvPolynomial.aeval_mem_restrictTotalDegree
    (fun k ↦ by cases k using Fin.addCases <;> simp [MvPolynomial.totalDegree_X]) hP

private lemma eval_aeval_finAddCases_right {d₁ d₂ : ℕ} (P : MvPolynomial (Fin (d₁ + d₂)) ℝ)
    (x : Fin d₁ → ℝ) (y : Fin d₂ → ℝ) :
    (MvPolynomial.aeval (Fin.addCases (fun i ↦ MvPolynomial.C (x i))
      (fun j ↦ MvPolynomial.X j)) P).eval y = P.eval (Fin.append x y) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ihp ihq => simp [ihp, ihq]
  | mul_X _ k ih => cases k using Fin.addCases <;> simp [ih]

private lemma monomial_split_finAdd {d₁ d₂ : ℕ} (s : Fin (d₁ + d₂) →₀ ℕ) (c : ℝ) :
    let s₁ : Fin d₁ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ s (Fin.castAdd d₂ i))
    let s₂ : Fin d₂ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j ↦ s (Fin.natAdd d₁ j))
    s₁.degree ≤ s.degree ∧ s₂.degree ≤ s.degree ∧
      MvPolynomial.monomial s c =
        MvPolynomial.rename (Fin.castAdd d₂) (MvPolynomial.monomial s₁ c) *
          MvPolynomial.rename (Fin.natAdd d₁) (MvPolynomial.monomial s₂ 1) := by
  intro s₁ s₂
  have hdeg : s.degree = s₁.degree + s₂.degree := by
    simp only [Finsupp.degree_eq_sum, Fin.sum_univ_add, s₁, s₂, Finsupp.coe_equivFunOnFinite_symm]
  have hmap : s₁.mapDomain (Fin.castAdd d₂) + s₂.mapDomain (Fin.natAdd d₁) = s := by
    ext k; simp only [Finsupp.add_apply]
    cases k using Fin.addCases with
    | left i =>
      rw [Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective d₁ d₂),
        Finsupp.mapDomain_of_notMem_range s₂ (Fin.castAdd d₂ i)
          fun ⟨j, hj⟩ ↦ fin_castAdd_ne_natAdd i j hj.symm, add_zero]; simp [s₁]
    | right j =>
      rw [Finsupp.mapDomain_of_notMem_range s₁ (Fin.natAdd d₁ j)
          fun ⟨i, hi⟩ ↦ fin_castAdd_ne_natAdd i j hi,
        Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective d₂ d₁), zero_add]; simp [s₂]
  refine ⟨by omega, by omega, ?_⟩
  rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, hmap]

/-- Algebraic tensor-product decomposition: every `P ∈ MvPolynomial.restrictTotalDegree (Fin (d₁ +
d₂)) ℝ p` is a finite sum of products of renamed polynomials of total degree at most `p` in the
first `d₁` and last `d₂` variables. -/
theorem exists_sum_rename_mul_of_mem_restrictTotalDegree {d₁ d₂ p : ℕ}
    {P : MvPolynomial (Fin (d₁ + d₂)) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p) :
    ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Fin d₁) ℝ) (R : Fin m → MvPolynomial (Fin d₂) ℝ),
      (∀ j, (Q j).totalDegree ≤ p) ∧ (∀ j, (R j).totalDegree ≤ p) ∧
        P = ∑ j : Fin m,
          MvPolynomial.rename (Fin.castAdd d₂) (Q j) *
            MvPolynomial.rename (Fin.natAdd d₁) (R j) := by
  classical
  let e := P.support.equivFin
  have hdeg_s (j : Fin P.support.card) : (e.symm j).1.degree ≤ p := by
    rw [Finsupp.degree_apply]
    exact (MvPolynomial.le_totalDegree (e.symm j).2).trans
      ((MvPolynomial.mem_restrictTotalDegree (Fin (d₁ + d₂)) p P).mp hP)
  refine ⟨P.support.card,
    fun j ↦ MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i ↦ (e.symm j).1 (Fin.castAdd d₂ i))
      (P.coeff (e.symm j).1),
    fun j ↦ MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun l ↦ (e.symm j).1 (Fin.natAdd d₁ l)) 1,
    fun j ↦ (MvPolynomial.totalDegree_monomial_le _ _).trans
      ((monomial_split_finAdd (e.symm j).1 (P.coeff (e.symm j).1)).1.trans (hdeg_s j)),
    fun j ↦ (MvPolynomial.totalDegree_monomial_le _ _).trans
      ((monomial_split_finAdd (e.symm j).1 (1 : ℝ)).2.1.trans (hdeg_s j)), ?_⟩
  conv_lhs => rw [P.as_sum]
  rw [← Finset.sum_coe_sort P.support, ← Equiv.sum_comp e.symm]
  exact Finset.sum_congr rfl fun j _ ↦
    (monomial_split_finAdd (e.symm j).1 (P.coeff (e.symm j).1)).2.2

/-- Evaluation tensor-product decomposition: every `P ∈ MvPolynomial.restrictTotalDegree
(Fin (d₁ + d₂)) ℝ p` evaluates on `Fin.append x y` as `∑ j, (Q j).eval x * (R j).eval y` with
`(Q j).totalDegree ≤ p` and `(R j).totalDegree ≤ p`. -/
theorem exists_sum_mul_eval_of_mem_restrictTotalDegree {d₁ d₂ p : ℕ}
    {P : MvPolynomial (Fin (d₁ + d₂)) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p) :
    ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Fin d₁) ℝ) (R : Fin m → MvPolynomial (Fin d₂) ℝ),
      (∀ j, (Q j).totalDegree ≤ p) ∧ (∀ j, (R j).totalDegree ≤ p) ∧
        ∀ x y, P.eval (Fin.append x y) = ∑ j : Fin m, (Q j).eval x * (R j).eval y := by
  obtain ⟨m, Q, R, hQ, hR, hPeq⟩ := exists_sum_rename_mul_of_mem_restrictTotalDegree hP
  refine ⟨m, Q, R, hQ, hR, fun x y ↦ ?_⟩
  conv_lhs => rw [hPeq]
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_rename]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show Fin.append x y ∘ Fin.castAdd d₂ = x from funext fun _ ↦ by simp,
      show Fin.append x y ∘ Fin.natAdd d₁ = y from funext fun _ ↦ by simp]

/-- Product-measure integrability on `restrictTotalDegree (Fin (d₁ + d₂)) ℝ p` follows from
marginal integrability on `restrictTotalDegree (Fin d₁) ℝ p` and
`restrictTotalDegree (Fin d₂) ℝ p`. -/
theorem integrable_prod_eval_append_of_mem_restrictTotalDegree {d₁ d₂ p : ℕ}
    {μ₁ : Measure (Fin d₁ → ℝ)} {μ₂ : Measure (Fin d₂ → ℝ)}
    (hint₁ : ∀ Q ∈ MvPolynomial.restrictTotalDegree (Fin d₁) ℝ p, Integrable (fun a ↦ Q.eval a) μ₁)
    (hint₂ : ∀ R ∈ MvPolynomial.restrictTotalDegree (Fin d₂) ℝ p, Integrable (fun b ↦ R.eval b) μ₂)
    {P : MvPolynomial (Fin (d₁ + d₂)) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p) :
    Integrable (fun z : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ P.eval (Fin.append z.1 z.2))
      (μ₁.prod μ₂) := by
  obtain ⟨m, Q, R, hQ, hR, hsplit⟩ := exists_sum_mul_eval_of_mem_restrictTotalDegree hP
  rw [show (fun z : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ P.eval (Fin.append z.1 z.2)) =
    fun z ↦ ∑ j : Fin m, (Q j).eval z.1 * (R j).eval z.2 from funext fun z ↦ hsplit z.1 z.2]
  exact integrable_finsetSum _ fun j _ ↦
    (hint₁ (Q j) ((MvPolynomial.mem_restrictTotalDegree (Fin d₁) p (Q j)).mpr (hQ j))).mul_prod
      (hint₂ (R j) ((MvPolynomial.mem_restrictTotalDegree (Fin d₂) p (R j)).mpr (hR j)))

private def evalProdLM (d₁ d₂ : ℕ) :
    MvPolynomial (Fin (d₁ + d₂)) ℝ →ₗ[ℝ] C((Fin d₁ → ℝ) × (Fin d₂ → ℝ), ℝ) where
  toFun P := ⟨fun z ↦ P.eval (Fin.append z.1 z.2),
    (MvPolynomial.continuous_eval P).comp (Fin.continuous_append d₁ d₂)⟩
  map_add' P Q := by ext z; simp
  map_smul' c P := by ext z; simp [Algebra.smul_def]

private def evalSpaceLM (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] C(Fin d → ℝ, ℝ) where
  toFun P := ⟨fun a ↦ P.eval a, MvPolynomial.continuous_eval P⟩
  map_add' P Q := by ext a; simp
  map_smul' c P := by ext a; simp [Algebra.smul_def]

/-- **Product Cubature Exactness on `restrictTotalDegree`**: if `(x, w)` is exact on
`restrictTotalDegree (Fin d₁) ℝ p` for `μ₁` and `(y, v)` is exact on
`restrictTotalDegree (Fin d₂) ℝ p` for `μ₂`, and polynomials in `restrictTotalDegree (Fin (d₁ +
d₂)) ℝ p` are `(μ₁.prod μ₂)`-integrable along `Fin.append`, then the tensor-product rule is exact
on `restrictTotalDegree (Fin (d₁ + d₂)) ℝ p` for `(μ₁.prod μ₂).map (Function.uncurry Fin.append)`,
preserving product node membership and weight positivity. -/
theorem isExact_tensorProduct_restrictTotalDegree {d₁ d₂ p : ℕ} {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] {μ₁ : Measure (Fin d₁ → ℝ)} {μ₂ : Measure (Fin d₂ → ℝ)}
    [SFinite μ₁] [SFinite μ₂] {x : κ₁ → (Fin d₁ → ℝ)} {w : κ₁ → ℝ}
    {y : κ₂ → (Fin d₂ → ℝ)} {v : κ₂ → ℝ}
    (hx_exact : ∀ Q ∈ MvPolynomial.restrictTotalDegree (Fin d₁) ℝ p,
      ∑ k : κ₁, w k * Q.eval (x k) = ∫ a, Q.eval a ∂μ₁)
    (hy_exact : ∀ R ∈ MvPolynomial.restrictTotalDegree (Fin d₂) ℝ p,
      ∑ l : κ₂, v l * R.eval (y l) = ∫ b, R.eval b ∂μ₂)
    (hint : ∀ P ∈ MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p,
      Integrable (fun z : (Fin d₁ → ℝ) × (Fin d₂ → ℝ) ↦ P.eval (Fin.append z.1 z.2))
        (μ₁.prod μ₂)) :
    (∀ P ∈ MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p,
      ∑ q : κ₁ × κ₂, (w q.1 * v q.2) * P.eval (Fin.append (x q.1) (y q.2)) =
        ∫ z, P.eval z ∂((μ₁.prod μ₂).map (Function.uncurry Fin.append))) ∧
      (∀ (Ω₁ : Set (Fin d₁ → ℝ)) (Ω₂ : Set (Fin d₂ → ℝ)),
        (∀ k, x k ∈ Ω₁) → (∀ l, y l ∈ Ω₂) →
          ∀ q : κ₁ × κ₂, Fin.append (x q.1) (y q.2) ∈ Fin.appendEquiv d₁ d₂ '' (Ω₁ ×ˢ Ω₂)) ∧
      ((∀ k, 0 < w k) → (∀ l, 0 < v l) → ∀ q : κ₁ × κ₂, 0 < w q.1 * v q.2) := by
  refine ⟨fun P hP ↦ ?_, fun Ω₁ Ω₂ hxΩ hyΩ q ↦ ⟨(x q.1, y q.2), ⟨hxΩ q.1, hyΩ q.2⟩, rfl⟩,
    fun hw hv q ↦ mul_pos (hw q.1) (hv q.2)⟩
  let V₁ := (MvPolynomial.restrictTotalDegree (Fin d₁) ℝ p).map (evalSpaceLM d₁)
  let V₂ := (MvPolynomial.restrictTotalDegree (Fin d₂) ℝ p).map (evalSpaceLM d₂)
  let W := (MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p).map (evalProdLM d₁ d₂)
  have h1 : IsExactQuadrature μ₁ V₁ x w := by
    rw [isExactQuadrature_iff]; rintro f ⟨Q, hQ, rfl⟩; exact hx_exact Q hQ
  have h2 : IsExactQuadrature μ₂ V₂ y v := by
    rw [isExactQuadrature_iff]; rintro f ⟨R, hR, rfl⟩; exact hy_exact R hR
  have hW_int : ∀ f ∈ W, Integrable f (μ₁.prod μ₂) := by rintro f ⟨Q, hQ, rfl⟩; exact hint Q hQ
  have hW_left : ∀ f ∈ W, ∀ b : Fin d₂ → ℝ,
      (⟨fun a ↦ f (a, b), f.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
        C(Fin d₁ → ℝ, ℝ)) ∈ V₁ := fun f hf b ↦ by
    rcases hf with ⟨Q, hQ, rfl⟩
    exact ⟨_, aeval_finAddCases_left_mem_restrictTotalDegree hQ b,
      ContinuousMap.ext fun a ↦ eval_aeval_finAddCases_left Q a b⟩
  have hW_right : ∀ f ∈ W, ∀ a : Fin d₁ → ℝ,
      (⟨fun b ↦ f (a, b), f.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
        C(Fin d₂ → ℝ, ℝ)) ∈ V₂ := fun f hf a ↦ by
    rcases hf with ⟨Q, hQ, rfl⟩
    exact ⟨_, aeval_finAddCases_right_mem_restrictTotalDegree hQ a,
      ContinuousMap.ext fun b ↦ eval_aeval_finAddCases_right Q a b⟩
  have hq := (isExactQuadrature_prod h1 h2 hW_int hW_left hW_right).apply
    (Submodule.mem_map_of_mem hP : evalProdLM d₁ d₂ P ∈ W)
  rw [integral_map_of_stronglyMeasurable (by fun_prop : Measurable
      (Function.uncurry (Fin.append : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → Fin (d₁ + d₂) → ℝ)))
    (MvPolynomial.continuous_eval P).stronglyMeasurable]
  simpa [evalProdLM, Function.uncurry] using hq

/-- Product cubature exactness on `restrictTotalDegree` assuming marginal polynomial integrability
on `μ₁` and `μ₂`. -/
theorem isExact_tensorProduct_restrictTotalDegree_of_integrable {d₁ d₂ p : ℕ} {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂] {μ₁ : Measure (Fin d₁ → ℝ)} {μ₂ : Measure (Fin d₂ → ℝ)}
    [SFinite μ₁] [SFinite μ₂] {x : κ₁ → (Fin d₁ → ℝ)} {w : κ₁ → ℝ}
    {y : κ₂ → (Fin d₂ → ℝ)} {v : κ₂ → ℝ}
    (hx_exact : ∀ Q ∈ MvPolynomial.restrictTotalDegree (Fin d₁) ℝ p,
      ∑ k : κ₁, w k * Q.eval (x k) = ∫ a, Q.eval a ∂μ₁)
    (hy_exact : ∀ R ∈ MvPolynomial.restrictTotalDegree (Fin d₂) ℝ p,
      ∑ l : κ₂, v l * R.eval (y l) = ∫ b, R.eval b ∂μ₂)
    (hint₁ : ∀ Q ∈ MvPolynomial.restrictTotalDegree (Fin d₁) ℝ p, Integrable (fun a ↦ Q.eval a) μ₁)
    (hint₂ : ∀ R ∈ MvPolynomial.restrictTotalDegree (Fin d₂) ℝ p,
      Integrable (fun b ↦ R.eval b) μ₂) :
    (∀ P ∈ MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p,
      ∑ q : κ₁ × κ₂, (w q.1 * v q.2) * P.eval (Fin.append (x q.1) (y q.2)) =
        ∫ z, P.eval z ∂((μ₁.prod μ₂).map (Function.uncurry Fin.append))) ∧
      (∀ (Ω₁ : Set (Fin d₁ → ℝ)) (Ω₂ : Set (Fin d₂ → ℝ)),
        (∀ k, x k ∈ Ω₁) → (∀ l, y l ∈ Ω₂) →
          ∀ q : κ₁ × κ₂, Fin.append (x q.1) (y q.2) ∈ Fin.appendEquiv d₁ d₂ '' (Ω₁ ×ˢ Ω₂)) ∧
      ((∀ k, 0 < w k) → (∀ l, 0 < v l) → ∀ q : κ₁ × κ₂, 0 < w q.1 * v q.2) :=
  isExact_tensorProduct_restrictTotalDegree hx_exact hy_exact
    (fun _ hP ↦ integrable_prod_eval_append_of_mem_restrictTotalDegree hint₁ hint₂ hP)

/-- **Strict inclusion witness**: for `1 ≤ d₁`, `1 ≤ d₂`, `1 ≤ p`, the block-diagonal monomial
`X (Fin.castAdd d₂ 0) ^ p * X (Fin.natAdd d₁ 0) ^ p` has degree at most `p` in every individual
coordinate (and in every slice), yet has total degree `2 * p > p` and lies outside
`MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p` and
`Quadrature.polySubmodule (d₁ + d₂) p Set.univ`. -/
theorem strict_inclusion_block_monomial {d₁ d₂ p : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hp : 1 ≤ p) :
    let i₀ : Fin (d₁ + d₂) := Fin.castAdd d₂ ⟨0, hd₁⟩
    let j₀ : Fin (d₁ + d₂) := Fin.natAdd d₁ ⟨0, hd₂⟩
    let P : MvPolynomial (Fin (d₁ + d₂)) ℝ := MvPolynomial.X i₀ ^ p * MvPolynomial.X j₀ ^ p
    P ∈ MvPolynomial.restrictDegree (Fin (d₁ + d₂)) ℝ p ∧
      (∀ y : Fin d₂ → ℝ,
        MvPolynomial.aeval (Fin.addCases MvPolynomial.X (fun j ↦ MvPolynomial.C (y j))) P ∈
          MvPolynomial.restrictTotalDegree (Fin d₁) ℝ p) ∧
      (∀ x : Fin d₁ → ℝ,
        MvPolynomial.aeval (Fin.addCases (fun i ↦ MvPolynomial.C (x i)) MvPolynomial.X) P ∈
          MvPolynomial.restrictTotalDegree (Fin d₂) ℝ p) ∧
      P.totalDegree = 2 * p ∧ P ∉ MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p ∧
      polyEvalContLM (d₁ + d₂) Set.univ P ∉ polySubmodule (d₁ + d₂) p Set.univ := by
  classical
  intro i₀ j₀ P
  let s : Fin (d₁ + d₂) →₀ ℕ := Finsupp.single i₀ p + Finsupp.single j₀ p
  have hij : i₀ ≠ j₀ := fin_castAdd_ne_natAdd ⟨0, hd₁⟩ ⟨0, hd₂⟩
  have hP_mon : P = MvPolynomial.monomial s (1 : ℝ) := by
    simp only [P, s, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  have hdeg_P : P.totalDegree = 2 * p := by
    rw [hP_mon, MvPolynomial.totalDegree_monomial _ one_ne_zero]
    change s.degree = 2 * p; simp [s]; omega
  have hnot_mem : P ∉ MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p := by
    rw [MvPolynomial.mem_restrictTotalDegree, hdeg_P]; omega
  refine ⟨?_, fun y ↦ ?_, fun x ↦ ?_, hdeg_P, hnot_mem, fun hmem ↦ ?_⟩
  · rw [hP_mon, MvPolynomial.mem_restrictDegree]; intro t ht k
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)]
    simp only [s, Finsupp.add_apply, Finsupp.single_apply]
    by_cases h1 : i₀ = k <;> by_cases h2 : j₀ = k
    · exact False.elim (hij (h1.trans h2.symm))
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  · rw [MvPolynomial.mem_restrictTotalDegree]
    have haeval : MvPolynomial.aeval
        (Fin.addCases MvPolynomial.X (fun j ↦ MvPolynomial.C (y j))) P =
        MvPolynomial.C (y ⟨0, hd₂⟩ ^ p) * MvPolynomial.X ⟨0, hd₁⟩ ^ p := by
      dsimp only [P, i₀, j₀]; rw [map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, Fin.addCases_left, Fin.addCases_right, ← map_pow, mul_comm]
    rw [haeval]; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  · rw [MvPolynomial.mem_restrictTotalDegree]
    have haeval : MvPolynomial.aeval
        (Fin.addCases (fun i ↦ MvPolynomial.C (x i)) MvPolynomial.X) P =
        MvPolynomial.C (x ⟨0, hd₁⟩ ^ p) * MvPolynomial.X ⟨0, hd₂⟩ ^ p := by
      dsimp only [P, i₀, j₀]; rw [map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, Fin.addCases_left, Fin.addCases_right, ← map_pow]
    rw [haeval]; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simp [MvPolynomial.totalDegree_X])
  · obtain ⟨Q, hQ, hQeq⟩ := mem_polySubmodule_iff_eq.mp hmem
    exact hnot_mem ((MvPolynomial.mem_restrictTotalDegree (Fin (d₁ + d₂)) p P).mpr
      (polyEvalContLM_univ_injective (d₁ + d₂) hQeq ▸ hQ))

/-- Strict inclusion `restrictTotalDegree (Fin (d₁ + d₂)) ℝ p < restrictDegree (Fin (d₁ + d₂)) ℝ p`
whenever `1 ≤ d₁`, `1 ≤ d₂`, and `1 ≤ p`. -/
theorem restrictTotalDegree_lt_restrictDegree_add {d₁ d₂ p : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hp : 1 ≤ p) :
    MvPolynomial.restrictTotalDegree (Fin (d₁ + d₂)) ℝ p <
      MvPolynomial.restrictDegree (Fin (d₁ + d₂)) ℝ p := by
  refine lt_of_le_of_ne (MvPolynomial.restrictTotalDegree_le_restrictDegree _ ℝ p) fun heq ↦ ?_
  have hw := strict_inclusion_block_monomial hd₁ hd₂ hp
  exact hw.2.2.2.2.1 (heq ▸ hw.1)

end TensorProduct

/-! ### 4. Non-vacuity and sharpness witnesses on `[0, 1]²` -/

section Witnesses

/-- The unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `Quadrature.unitSquare`. -/
theorem unitSquare_def : unitSquare = Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =] theorem mem_unitSquare_iff {x : Fin 2 → ℝ} :
    x ∈ unitSquare ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unitSquare_def, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two]

private lemma measurableSet_unitSquare : MeasurableSet unitSquare :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma isCompact_unitSquare : IsCompact unitSquare :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma integrableOn_eval_unitSquare (P : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x ↦ P.eval x) unitSquare volume :=
  (MvPolynomial.continuous_eval P).continuousOn.integrableOn_compact isCompact_unitSquare

private lemma volume_unitSquare_eq_prod_map :
    let μ₁ : Measure (Fin 1 → ℝ) := (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t _ ↦ t)
    (μ₁.prod μ₁).map (Function.uncurry Fin.append) = volume.restrict unitSquare := by
  intro μ₁
  let e1 : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hm_app : Measurable
      (Function.uncurry (Fin.append : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ)) :=
    (Fin.continuous_append 1 1).measurable
  have he2 : (Function.uncurry Fin.append ∘ Prod.map e1 e1) =
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by ext ⟨a, b⟩ i; fin_cases i <;> rfl
  rw [show μ₁.prod μ₁ = ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
      (volume.restrict (Set.Icc (0 : ℝ) 1))).map (Prod.map e1 e1) from
    Measure.map_prod_map _ _ e1.measurable e1.measurable,
    Measure.map_map hm_app (e1.measurable.prodMap e1.measurable), he2, Measure.prod_restrict]
  have hpre : MeasurableEquiv.finTwoArrow.symm ⁻¹' unitSquare =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨a, b⟩; simp only [Set.mem_preimage, mem_unitSquare_iff, Set.mem_prod]; rfl
  rw [← (volume_preserving_finTwoArrow ℝ).symm.map_eq,
    MeasurableEquiv.finTwoArrow.symm.measurableEmbedding.restrict_map volume unitSquare, hpre,
    Measure.volume_eq_prod ℝ ℝ]

private lemma integral_unitSquare_eq {f : (Fin 2 → ℝ) → ℝ} (hf : ContinuousOn f unitSquare) :
    ∫ x in unitSquare, f x ∂volume = ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, f ![a, b] := by
  have hpre : MeasurableEquiv.finTwoArrow.symm ⁻¹' unitSquare =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨a, b⟩; simp only [Set.mem_preimage, mem_unitSquare_iff, Set.mem_prod]; rfl
  have hset := (volume_preserving_finTwoArrow ℝ).symm.setIntegral_preimage_emb
    MeasurableEquiv.finTwoArrow.symm.measurableEmbedding f unitSquare
  rw [hpre] at hset; rw [← hset]
  have hprod_res : (volume : Measure (ℝ × ℝ)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]; exact (Measure.prod_restrict _ _).symm
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ f ![p.1, p.2])
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [← hprod_res]
    exact (hf.comp (Continuous.continuousOn (continuous_pi fun i ↦ by
      fin_cases i <;> [exact continuous_fst; exact continuous_snd]))
      (fun p hp ↦ by simp [mem_unitSquare_iff, hp.1, hp.2])).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hsymm : ∀ p : ℝ × ℝ, f (MeasurableEquiv.finTwoArrow.symm p) = f ![p.1, p.2] := fun p ↦
    congrArg f (funext fun i ↦ by fin_cases i <;> rfl)
  rw [hprod_res]; simp_rw [hsymm]; rw [integral_prod _ hint_prod]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- The standard affine basis `![1, X 0, X 1]` spans `MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`.
-/
theorem span_affineBasisFinTwo_eq_restrictTotalDegree_one :
    Submodule.span ℝ (Set.range ![1, MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1]) =
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]
  · rw [MvPolynomial.restrictTotalDegree_eq_span, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩; dsimp only
    have hs' : s 0 + s 1 ≤ 1 := by
      have hs0 := Set.mem_ofPred_eq.mp hs
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hs0; exact hs0
    rcases (by omega : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [show s = 0 by ext i; fin_cases i <;> simp [h0, h1], MvPolynomial.monomial_zero']
      exact Submodule.subset_span ⟨0, rfl⟩
    · rw [show s = Finsupp.single 0 1 by ext i; fin_cases i <;> simp [h0, h1],
        ← MvPolynomial.X_pow_eq_monomial, pow_one]; exact Submodule.subset_span ⟨1, rfl⟩
    · rw [show s = Finsupp.single 1 1 by ext i; fin_cases i <;> simp [h0, h1],
        ← MvPolynomial.X_pow_eq_monomial, pow_one]; exact Submodule.subset_span ⟨2, rfl⟩

/-- On $[0, 1]^2$, `polySubmodule 2 1 unitSquare` has dimension `3`. -/
theorem finrank_polySubmodule_two_one_unitSquare :
    Module.finrank ℝ (polySubmodule 2 1 unitSquare) = 3 := by
  refine le_antisymm (by simpa using finrank_polySubmodule_le 2 1 unitSquare) ?_
  let φ : Fin 3 → MvPolynomial (Fin 2) ℝ := ![1, MvPolynomial.X 0, MvPolynomial.X 1]
  have hli : LinearIndependent ℝ
      (fun i : Fin 3 ↦ (⟨polyEvalContLM 2 unitSquare (φ i),
        polyEvalContLM_mem_polySubmodule unitSquare
          (by fin_cases i <;> simp [φ, MvPolynomial.totalDegree_X])⟩ :
        polySubmodule 2 1 unitSquare)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have heval : ∀ (x : Fin 2 → ℝ) (hx : x ∈ unitSquare),
        c 0 + c 1 * x 0 + c 2 * x 1 = 0 := fun x hx ↦ by
      have h0 := congrArg (fun g : polySubmodule 2 1 unitSquare ↦ g.1 ⟨x, hx⟩) hc
      simp [φ, Fin.sum_univ_three] at h0; linarith
    have h00 := heval ![0, 0] (by simp)
    have h10 := heval ![1, 0] (by simp)
    have h01 := heval ![0, 1] (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero]
      at h00 h10 h01
    fin_cases i <;> dsimp <;> linarith
  simpa using hli.fintype_card_le_finrank

/-- Exact moment vector `![1, 1/2, 1/2]` for the affine basis `![1, X 0, X 1]` on $[0, 1]^2$. -/
theorem momentVec_unitSquare_affine :
    momentVec (volume.restrict unitSquare)
      ![1, MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1] = ![1, 1 / 2, 1 / 2] := by
  ext i; rw [momentVec_apply]; fin_cases i <;> dsimp
  · simp_rw [map_one]; rw [integral_unitSquare_eq continuousOn_const]; simp
  · simp only [MvPolynomial.eval_X]
    rw [integral_unitSquare_eq (continuous_apply 0).continuousOn]; simp
  · simp only [MvPolynomial.eval_X]
    rw [integral_unitSquare_eq (continuous_apply 1).continuousOn]; simp

/-- **Positive non-vacuity witness**: the 1-node midpoint rule `(1/2, 1/2)` with weight `1` has
zero affine moment residual and is exact on `polySubmodule 2 1 unitSquare`. -/
theorem isExactQuadrature_midpoint_unitSquare :
    IsExactQuadrature (Measure.comap Subtype.val volume) (polySubmodule 2 1 unitSquare)
      (fun _ : Fin 1 ↦ (⟨fun _ ↦ (1 / 2 : ℝ), by simp; norm_num⟩ : unitSquare))
      (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  rw [isExactQuadrature_polySubmodule_iff_momentResidual_eq_zero measurableSet_unitSquare
    (fun _ ↦ by simp; norm_num) span_affineBasisFinTwo_eq_restrictTotalDegree_one
    (fun i ↦ integrableOn_eval_unitSquare _)]
  ext i; rw [Pi.zero_apply, momentResidual_apply]
  have hm := congrFun momentVec_unitSquare_affine i
  rw [momentVec_apply] at hm; rw [hm]; fin_cases i <;> simp

private lemma integral_Icc_unit_eval (Q : MvPolynomial (Fin 1) ℝ) :
    ∫ a, Q.eval a ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t _ ↦ t)) =
      ∫ t in (0 : ℝ)..1, Q.eval (fun _ ↦ t) := by
  have hm : Measurable (fun (t : ℝ) (_ : Fin 1) ↦ t) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  rw [integral_map_of_stronglyMeasurable hm (MvPolynomial.continuous_eval Q).stronglyMeasurable,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma integrable_Icc_unit_eval (Q : MvPolynomial (Fin 1) ℝ) :
    Integrable (fun a ↦ Q.eval a) ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t _ ↦ t)) := by
  have hm : Measurable (fun (t : ℝ) (_ : Fin 1) ↦ t) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  rw [integrable_map_measure (MvPolynomial.continuous_eval Q).aestronglyMeasurable hm.aemeasurable]
  exact ((MvPolynomial.continuous_eval Q).comp
    (continuous_pi fun _ ↦ continuous_id)).continuousOn.integrableOn_compact isCompact_Icc

/-- **Positive tensor-product witness**: the $2 \times 2$ trapezoidal rule on $[0, 1]^2$ obtained
via `isExact_tensorProduct_restrictTotalDegree` is exact on `polySubmodule 2 1 unitSquare` with
strictly positive weights `1/4`. -/
theorem isExactQuadrature_tensorTrapezoid_unitSquare :
    let nodes : Fin 2 × Fin 2 → unitSquare := fun q ↦
      ⟨Fin.append (n := 1) (m := 1) (fun _ ↦ ((q.1 : ℕ) : ℝ)) (fun _ ↦ ((q.2 : ℕ) : ℝ)), by
        rcases q with ⟨i, j⟩
        simp only [mem_unitSquare_iff, Set.mem_Icc, Fin.append, Fin.addCases]
        fin_cases i <;> fin_cases j <;> norm_num⟩
    IsExactQuadrature (Measure.comap Subtype.val volume) (polySubmodule 2 1 unitSquare)
      nodes (fun _ ↦ (1 / 4 : ℝ)) := by
  intro nodes
  let μ₁ : Measure (Fin 1 → ℝ) := (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t _ ↦ t)
  let x₁ : Fin 2 → (Fin 1 → ℝ) := fun k _ ↦ ((k : ℕ) : ℝ)
  let w₁ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hex1 : ∀ Q ∈ MvPolynomial.restrictTotalDegree (Fin 1) ℝ 1,
      ∑ k : Fin 2, w₁ k * Q.eval (x₁ k) = ∫ a, Q.eval a ∂μ₁ := by
    intro Q hQ; rw [MvPolynomial.restrictTotalDegree_eq_span] at hQ
    induction hQ using Submodule.span_induction with
    | mem R hR =>
      obtain ⟨s, hs, rfl⟩ := hR; dsimp only
      have hs0 : s 0 ≤ 1 := by
        have h := Set.mem_ofPred_eq.mp hs
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at h; exact h
      rw [integral_Icc_unit_eval]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs0 with h0 | h1
      · have hs' : s = 0 := Finsupp.ext fun i ↦ by fin_cases i; exact h0
        rw [hs', MvPolynomial.monomial_zero']; simp [x₁, w₁]
      · have hs' : s = Finsupp.single 0 1 := Finsupp.ext fun i ↦ by fin_cases i; simp [h1]
        rw [hs', ← MvPolynomial.X_pow_eq_monomial, pow_one]; simp [x₁, w₁, Fin.sum_univ_two]
    | zero => simp
    | add Q₁ Q₂ _ _ ih₁ ih₂ =>
      rw [show ∑ k : Fin 2, w₁ k * (Q₁ + Q₂).eval (x₁ k) =
          (∑ k : Fin 2, w₁ k * Q₁.eval (x₁ k)) + ∑ k : Fin 2, w₁ k * Q₂.eval (x₁ k) by
          simp [mul_add, Finset.sum_add_distrib], ih₁, ih₂,
        show (fun a ↦ (Q₁ + Q₂).eval a) = fun a ↦ Q₁.eval a + Q₂.eval a from
          funext fun _ ↦ by simp,
        integral_add (integrable_Icc_unit_eval Q₁) (integrable_Icc_unit_eval Q₂)]
    | smul c Q₁ _ ih₁ =>
      rw [show ∑ k : Fin 2, w₁ k * (c • Q₁).eval (x₁ k) = c * ∑ k : Fin 2, w₁ k * Q₁.eval (x₁ k)
          by simp [Algebra.smul_def, mul_left_comm (w₁ _) c]; ring, ih₁,
        show (fun a ↦ (c • Q₁).eval a) = fun a ↦ c * Q₁.eval a from
          funext fun _ ↦ by simp [Algebra.smul_def], integral_const_mul]
  have hprod := (isExact_tensorProduct_restrictTotalDegree_of_integrable
    hex1 hex1 (fun Q _ ↦ integrable_Icc_unit_eval Q) (fun Q _ ↦ integrable_Icc_unit_eval Q)).1
  rw [volume_unitSquare_eq_prod_map] at hprod
  rw [isExactQuadrature_iff]; intro f hf
  obtain ⟨P, hP, hfeq⟩ := mem_polySubmodule_iff.mp hf
  have hq := hprod P ((MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 P).mpr hP)
  have hsum : ∑ q : Fin 2 × Fin 2, (1 / 4 : ℝ) * f (nodes q) =
      ∑ q : Fin 2 × Fin 2, (w₁ q.1 * w₁ q.2) * P.eval (Fin.append (x₁ q.1) (x₁ q.2)) :=
    Finset.sum_congr rfl fun q _ ↦ by rw [hfeq (nodes q)]; norm_num [w₁, x₁, nodes]
  have hint_eq : ∫ y : unitSquare, f y ∂(Measure.comap Subtype.val volume) =
      ∫ z, P.eval z ∂(volume.restrict unitSquare) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hfeq)]
    exact integral_subtype_comap measurableSet_unitSquare (fun z ↦ P.eval z)
  simp only [RCLike.ofReal_real_eq_id, id_eq]; rw [hsum, hint_eq, hq]

/-- **Zero-weight elimination witness**: dropping `(0, 0)` from the 2-node rule
`![![1/2, 1/2], ![0, 0]]` with weights `![1, 0]` on $[0, 1]^2$ yields the 1-node exact midpoint
rule. -/
theorem drop_zero_weight_unitSquare_witness :
    let x : Fin 2 → (Fin 2 → ℝ) := ![fun _ ↦ 1 / 2, fun _ ↦ 0]
    let w : Fin 2 → ℝ := ![1, 0]
    (∀ i : Fin 1, x ((1 : Fin 2).succAbove i) ∈ unitSquare) ∧
      (∀ i : Fin 1, 0 ≤ w ((1 : Fin 2).succAbove i)) ∧
      (∀ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1,
        ∑ i : Fin 1, w ((1 : Fin 2).succAbove i) * P.eval (x ((1 : Fin 2).succAbove i)) =
          ∫ y, P.eval y ∂(volume.restrict unitSquare)) := by
  intro x w
  refine drop_zero_weight_exact (Ω := unitSquare) (μ := volume.restrict unitSquare)
    (1 : Fin 2) rfl (fun i ↦ by fin_cases i <;> simp [x]; norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [w]) fun P hP ↦ ?_
  have hq := isExactQuadrature_midpoint_unitSquare.apply
    (polyEvalContLM_mem_polySubmodule unitSquare
      ((MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 P).mp hP))
  simp only [polyEvalContLM_apply] at hq
  rw [integral_subtype_comap measurableSet_unitSquare (fun y : Fin 2 → ℝ ↦ P.eval y)] at hq
  simpa [x, w, Fin.sum_univ_two] using hq

/-- **Negative non-vacuity witness (mislocated node)**: the 1-node rule at `(0, 0)` with weight `1`
fails `IsExactQuadrature` on `polySubmodule 2 1 unitSquare`. -/
theorem not_isExactQuadrature_origin_unitSquare :
    ¬ IsExactQuadrature (Measure.comap Subtype.val volume) (polySubmodule 2 1 unitSquare)
      (fun _ : Fin 1 ↦ (⟨fun _ ↦ (0 : ℝ), by simp⟩ : unitSquare))
      (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  intro h
  have hq := h.apply (coord_mem_polySubmodule (p := 1) le_rfl unitSquare 0)
  have hint : ∫ x : unitSquare, x.1 0 ∂(Measure.comap Subtype.val volume) = 1 / 2 := by
    have hm := congrFun momentVec_unitSquare_affine 1
    rw [momentVec_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hm
    simp only [MvPolynomial.eval_X] at hm
    rwa [integral_subtype_comap measurableSet_unitSquare (fun x : Fin 2 → ℝ ↦ x 0)]
  simp only [ContinuousMap.coe_mk, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    RCLike.ofReal_real_eq_id, id_eq, one_mul, hint] at hq
  norm_num at hq

/-- **Degree-sharpness witness**: the 1-node midpoint rule `(1/2, 1/2)` with weight `1` fails
`IsExactQuadrature` on `polySubmodule 2 2 unitSquare`, since $(1/2)^2 = 1/4 \ne 1/3$. -/
theorem not_isExactQuadrature_midpoint_deg_two_unitSquare :
    ¬ IsExactQuadrature (Measure.comap Subtype.val volume) (polySubmodule 2 2 unitSquare)
      (fun _ : Fin 1 ↦ (⟨fun _ ↦ (1 / 2 : ℝ), by simp; norm_num⟩ : unitSquare))
      (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  intro h
  have hq := h.apply (polyEvalContLM_mem_polySubmodule unitSquare
    (P := MvPolynomial.X 0 ^ 2) (by simp [MvPolynomial.totalDegree_X_pow]))
  have hint : ∫ x : unitSquare, (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).eval x.1
      ∂(Measure.comap Subtype.val volume) = 1 / 3 := by
    rw [integral_subtype_comap measurableSet_unitSquare
        (fun x : Fin 2 → ℝ ↦ (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).eval x),
      integral_unitSquare_eq (MvPolynomial.continuous_eval _).continuousOn]
    simp only [map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, one_mul, integral_pow]; norm_num
  simp only [polyEvalContLM_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    RCLike.ofReal_real_eq_id, id_eq, one_mul, hint] at hq
  simp only [map_pow, MvPolynomial.eval_X] at hq; norm_num at hq

/-- **Strict inclusion on $[0, 1]^2$**: the bilinear monomial $x_0 x_1$ lies outside
`polySubmodule 2 1 unitSquare`. -/
theorem bilinear_monomial_not_mem_polySubmodule_one_unitSquare :
    polyEvalContLM 2 unitSquare (MvPolynomial.X 0 * MvPolynomial.X 1) ∉
      polySubmodule 2 1 unitSquare := by
  intro hmem; obtain ⟨P, hP, hPeq⟩ := mem_polySubmodule_iff.mp hmem
  have hP1 : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 P).mpr hP
  rw [← span_affineBasisFinTwo_eq_restrictTotalDegree_one, Submodule.mem_span_range_iff_exists_fun]
    at hP1
  obtain ⟨c, hc⟩ := hP1
  have heval : ∀ (x : Fin 2 → ℝ) (hx : x ∈ unitSquare),
      c 0 + c 1 * x 0 + c 2 * x 1 = x 0 * x 1 := fun x hx ↦ by
    have h0 := (hPeq ⟨x, hx⟩).symm
    simp only [polyEvalContLM_apply, map_mul, MvPolynomial.eval_X] at h0
    rw [← hc] at h0; simp [Fin.sum_univ_three, Algebra.smul_def] at h0; linarith
  have h00 := heval ![0, 0] (by simp)
  have h10 := heval ![1, 0] (by simp)
  have h01 := heval ![0, 1] (by simp)
  have h11 := heval ![1, 1] (by simp)
  norm_num at h00 h10 h01 h11; linarith

end Witnesses

end Quadrature

end
