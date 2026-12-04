module

public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicAlgebra
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.TietzeExtension

/-!
# Shilov Boundary Realization of the Polydisc Algebra and Rudin's Duality Theorem

This module develops the distinguished (Shilov) boundary theory of the polydisc algebra
`Complex.DomainAlg (Metric.ball (0 : Fin n → ℂ) 1)` on the polytorus `Fin n → Circle`:
* the isometric $\mathbb{C}$-algebra embedding `PaperLib.PolydiscBoundary.polydiscToBoundary` into
  `C(Fin n → Circle, ℂ)` with norm-closed image `PaperLib.PolydiscBoundary.polydiscBoundaryAlg`
($A(\mathbb{T}^n)$);
* the coordinate-vanishing boundary ideal `PaperLib.PolydiscBoundary.polydiscZeroAxesSubmodule`
  ($A_{\vec{0}}(\mathbb{T}^n)$), polytorus monomials `PaperLib.PolydiscBoundary.polytorusMonomial`,
uniform polynomial
  density, and ideal-shift invariance of interpolation and annihilator-null sets;
* the isotropic Gaussian boundary peaking function `PaperLib.PolydiscBoundary.polydiscGaussianPeak`;
  and
* Rudin's interpolation--annihilator duality characterizing compact interpolation sets
  $K \subseteq \mathbb{T}^n$ for $A(\mathbb{T}^n)$ by $|\mu|(K) = 0$ for all
  $\mu \in A(\mathbb{T}^n)^\perp$, together with general closed-subspace $(1 + \varepsilon)$-norm
  interpolation and concrete singleton and full-circle witnesses.

## Main declarations

* `PaperLib.PolydiscBoundary.polytorusCoe`, `PaperLib.PolydiscBoundary.polydiscToBoundary`,
  `PaperLib.PolydiscBoundary.norm_polydiscToBoundary`,
  `PaperLib.PolydiscBoundary.isometry_polydiscToBoundary`,
`PaperLib.PolydiscBoundary.polydiscBoundaryAlg`,
  `PaperLib.PolydiscBoundary.isClosed_polydiscBoundaryAlg`.
* `PaperLib.PolydiscBoundary.polytorusDiagChar`,
  `PaperLib.PolydiscBoundary.polydiscZeroAxesSubmodule`,
  `PaperLib.PolydiscBoundary.isClosed_polydiscZeroAxesSubmodule`,
`PaperLib.PolydiscBoundary.polytorusMonomial`,
  `PaperLib.PolydiscBoundary.topologicalClosure_span_natMonomial_eq_polydiscBoundaryAlg`,
  `PaperLib.PolydiscBoundary.topologicalClosure_span_posMonomial_eq_polydiscZeroAxesSubmodule`.
* `PaperLib.PolydiscBoundary.IsInterpolationSet`, `PaperLib.PolydiscBoundary.IsAnnihilatingMeasure`,
  `PaperLib.PolydiscBoundary.IsPosAnnihilatingMeasure`,
  `PaperLib.PolydiscBoundary.IsAnnihilatorNullSet`,
  `PaperLib.PolydiscBoundary.isAnnihilatingMeasure_polydiscBoundaryAlg_iff`,
  `PaperLib.PolydiscBoundary.isAnnihilatingMeasure_polydiscZeroAxesSubmodule_iff`,
  `PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule`
  and its annihilator-null counterpart
  `PaperLib.PolydiscBoundary.isAnnihilatorNullSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule`
* `PaperLib.PolydiscBoundary.polydiscGaussianPeak`,
  `PaperLib.PolydiscBoundary.polydiscGaussianPeak_mem_polydiscBoundaryAlg`,
  `PaperLib.PolydiscBoundary.norm_polydiscGaussianPeak_apply`.
* `PaperLib.PolydiscBoundary.exists_mem_of_isAnnihilatorNullSet`,
  `PaperLib.PolydiscBoundary.isInterpolationSet_of_isAnnihilatorNullSet`,
  `PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_iff_isAnnihilatorNullSet`,
  `PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_singleton`,
  `PaperLib.PolydiscBoundary.not_isInterpolationSet_polydiscBoundaryAlg_univ_one`.

## References

* W. Rudin, *Function Theory in Polydisks*, W. A. Benjamin, New York, 1969.
* T. W. Gamelin, *Uniform Algebras and Jensen Measures*, Cambridge University Press, 1979,
  doi:10.1017/cbo9780511662409.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.PolydiscBoundary

open Complex

/-! ### Polytorus Embedding and Shilov Boundary Restriction -/

section PolytorusShilov

/-- Canonical coordinatewise inclusion $\mathbb{T}^n \hookrightarrow \mathbb{C}^n$. -/
@[expose] def polytorusCoe (n : ℕ) (ζ : Fin n → Circle) : Fin n → ℂ := fun i ↦ (ζ i : ℂ)

lemma polytorusCoe_def (n : ℕ) (ζ : Fin n → Circle) :
    polytorusCoe n ζ = fun i ↦ (ζ i : ℂ) := rfl

@[simp, grind =] lemma polytorusCoe_apply (n : ℕ) (ζ : Fin n → Circle) (i : Fin n) :
    polytorusCoe n ζ i = (ζ i : ℂ) := rfl

/-- The coordinatewise inclusion `PaperLib.PolydiscBoundary.polytorusCoe` is continuous. -/
@[fun_prop]
theorem continuous_polytorusCoe (n : ℕ) : Continuous (polytorusCoe n) :=
  continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)

/-- The coordinatewise inclusion `PaperLib.PolydiscBoundary.polytorusCoe` is an isometry for the
supremum metrics. -/
theorem isometry_polytorusCoe (n : ℕ) : Isometry (polytorusCoe n) :=
  Isometry.of_dist_eq fun _ _ ↦ by simp [dist_pi_def]; rfl

/-- The coordinatewise inclusion `PaperLib.PolydiscBoundary.polytorusCoe` is injective. -/
theorem polytorusCoe_injective (n : ℕ) : Function.Injective (polytorusCoe n) :=
  (isometry_polytorusCoe n).injective

/-- Every point of $\mathbb{T}^n$ lies in the closure of the open unit polydisc $\mathbb{D}^n$. -/
theorem polytorusCoe_mem_closedPolydisc (n : ℕ) (ζ : Fin n → Circle) :
    polytorusCoe n ζ ∈ closure (ball (0 : Fin n → ℂ) 1) := by
  rw [closure_ball (0 : Fin n → ℂ) one_ne_zero, mem_closedBall_zero_iff,
    pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; simp

/-- Shilov boundary restriction $\mathbb{C}$-algebra homomorphism
$R_n \colon A(\mathbb{D}^n) \to C(\mathbb{T}^n, \mathbb{C})$. -/
@[expose] def polydiscToBoundary (n : ℕ) :
    DomainAlg (ball (0 : Fin n → ℂ) 1) →ₐ[ℂ] C(Fin n → Circle, ℂ) where
  toFun f := ⟨fun ζ ↦ f.1 ⟨polytorusCoe n ζ, polytorusCoe_mem_closedPolydisc n ζ⟩,
    f.1.continuous.comp
      ((continuous_polytorusCoe n).subtype_mk (polytorusCoe_mem_closedPolydisc n))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by ext ζ; simp [Algebra.algebraMap_eq_smul_one]

lemma polydiscToBoundary_def (n : ℕ) (f : DomainAlg (ball (0 : Fin n → ℂ) 1)) :
    (polydiscToBoundary n f : (Fin n → Circle) → ℂ) =
      fun ζ ↦ f.1 ⟨polytorusCoe n ζ, polytorusCoe_mem_closedPolydisc n ζ⟩ := rfl

@[simp, grind =] lemma polydiscToBoundary_apply (n : ℕ)
    (f : DomainAlg (ball (0 : Fin n → ℂ) 1)) (ζ : Fin n → Circle) :
    polydiscToBoundary n f ζ = f.1 ⟨polytorusCoe n ζ, polytorusCoe_mem_closedPolydisc n ζ⟩ := rfl

private lemma norm_polydiscToBoundary_le (n : ℕ) (f : DomainAlg (ball (0 : Fin n → ℂ) 1)) :
    ‖polydiscToBoundary n f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun ζ ↦
    norm_coe_le_norm f.1 ⟨polytorusCoe n ζ, polytorusCoe_mem_closedPolydisc n ζ⟩

private lemma differentiable_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun w : Fin n → ℂ ↦ MvPolynomial.eval w p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have h := hp.fun_add hq
    simpa only [map_add] using h
  | mul_X p i hp =>
    have h := hp.fun_mul (differentiable_apply i)
    simpa only [map_mul, MvPolynomial.eval_X] using h

private lemma polydisc_aeval_coord_apply {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (z : closure (ball (0 : Fin n → ℂ) 1)) :
    (MvPolynomial.aeval (R := ℂ)
      (DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1))) p).1 z =
      MvPolynomial.eval z.1 p := by
  let ev : DomainAlg (ball (0 : Fin n → ℂ) 1) →ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f.1 z, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  change ev (MvPolynomial.aeval (R := ℂ)
    (DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1))) p) = MvPolynomial.eval z.1 p
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]; rfl

/-- The Shilov boundary restriction $R_n \colon A(\mathbb{D}^n) \to C(\mathbb{T}^n, \mathbb{C})$
preserves the uniform norm. -/
theorem norm_polydiscToBoundary (n : ℕ) (f : DomainAlg (ball (0 : Fin n → ℂ) 1)) :
    ‖polydiscToBoundary n f‖ = ‖f‖ := by
  have hcont_to : Continuous (polydiscToBoundary n) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun f₁ f₂ ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact norm_polydiscToBoundary_le n (f₁ - f₂)).continuous
  refine congrFun ((denseRange_mvPolynomial_domainAlg_polydisc n).equalizer
    (continuous_norm.comp hcont_to) continuous_norm (funext fun p ↦ ?_)) f
  let g := MvPolynomial.aeval (R := ℂ)
    (DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1))) p
  change ‖polydiscToBoundary n g‖ = ‖g‖
  refine le_antisymm (norm_polydiscToBoundary_le n g)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z ↦ ?_)
  have hg_eval (w : closure (ball (0 : Fin n → ℂ) 1)) : g.1 w = MvPolynomial.eval w.1 p :=
    polydisc_aeval_coord_apply p w
  change ‖g.1 z‖ ≤ ‖polydiscToBoundary n g‖
  rw [hg_eval z]
  have hz_mem : z.1 ∈ univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1 := by
    have hz_cb := closure_minimal ball_subset_closedBall isClosed_closedBall z.2
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hz_cb
    exact mem_univ_pi.mpr fun j ↦ mem_closedBall_zero_iff.mpr (hz_cb j)
  refine norm_le_of_forall_mem_pi_sphere_of_differentiableOn (fun _ ↦ zero_lt_one)
    (differentiable_mvPolynomial_eval p).differentiableOn (subset_univ _) (fun ζ' hζ' ↦ ?_) hz_mem
  let ζ : Fin n → Circle := fun j ↦ ⟨ζ' j, mem_univ_pi.mp hζ' j⟩
  rw [show ζ' = polytorusCoe n ζ from rfl,
    ← hg_eval ⟨polytorusCoe n ζ, polytorusCoe_mem_closedPolydisc n ζ⟩]
  exact (polydiscToBoundary n g).norm_coe_le_norm ζ

/-- The Shilov boundary restriction $R_n \colon A(\mathbb{D}^n) \to C(\mathbb{T}^n, \mathbb{C})$
is a metric isometry. -/
theorem isometry_polydiscToBoundary (n : ℕ) : Isometry (polydiscToBoundary n) :=
  AddMonoidHomClass.isometry_of_norm (polydiscToBoundary n).toAddMonoidHom
    (norm_polydiscToBoundary n)

/-- The Shilov boundary restriction $R_n \colon A(\mathbb{D}^n) \to C(\mathbb{T}^n, \mathbb{C})$
is injective. -/
theorem polydiscToBoundary_injective (n : ℕ) : Function.Injective (polydiscToBoundary n) :=
  (isometry_polydiscToBoundary n).injective

/-- The polydisc boundary algebra $A(\mathbb{T}^n) = R_n(A(\mathbb{D}^n))$ as a
$\mathbb{C}$-subalgebra of $C(\mathbb{T}^n, \mathbb{C})$. -/
@[expose] def polydiscBoundaryAlg (n : ℕ) : Subalgebra ℂ C(Fin n → Circle, ℂ) :=
  (polydiscToBoundary n).range

lemma polydiscBoundaryAlg_def (n : ℕ) : polydiscBoundaryAlg n = (polydiscToBoundary n).range := rfl

@[grind =] lemma mem_polydiscBoundaryAlg_iff {n : ℕ} {g : C(Fin n → Circle, ℂ)} :
    g ∈ polydiscBoundaryAlg n ↔
      ∃ f : DomainAlg (ball (0 : Fin n → ℂ) 1), polydiscToBoundary n f = g := Iff.rfl

/-- The polydisc boundary algebra $A(\mathbb{T}^n)$ is norm-closed in
$C(\mathbb{T}^n, \mathbb{C})$. -/
theorem isClosed_polydiscBoundaryAlg (n : ℕ) :
    IsClosed (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) :=
  have := completeSpace_domainAlg (isOpen_ball (x := (0 : Fin n → ℂ)) (ε := 1))
  (isometry_polydiscToBoundary n).isClosedEmbedding.isClosed_range

end PolytorusShilov

/-! ### Diagonal Character, Zero-Axes Ideal, and Polytorus Monomials -/

section ZeroAxesAndMonomials

/-- The diagonal coordinate character $\chi_n(\zeta) = \prod_{i=1}^n \zeta_i$ in
$C(\mathbb{T}^n, \mathbb{C})$. -/
@[expose] def polytorusDiagChar (n : ℕ) : C(Fin n → Circle, ℂ) :=
  ⟨fun ζ ↦ ∏ i : Fin n, (ζ i : ℂ), by fun_prop⟩

lemma polytorusDiagChar_def (n : ℕ) :
    (polytorusDiagChar n : (Fin n → Circle) → ℂ) = fun ζ ↦ ∏ i : Fin n, (ζ i : ℂ) := rfl

@[simp, grind =] lemma polytorusDiagChar_apply (n : ℕ) (ζ : Fin n → Circle) :
    polytorusDiagChar n ζ = ∏ i : Fin n, (ζ i : ℂ) := rfl

lemma norm_polytorusDiagChar_apply (n : ℕ) (ζ : Fin n → Circle) :
    ‖polytorusDiagChar n ζ‖ = 1 := by simp [polytorusDiagChar_apply]

private lemma star_mul_polytorusDiagChar (n : ℕ) :
    star (polytorusDiagChar n) * polytorusDiagChar n = 1 := by
  ext ζ
  change star (polytorusDiagChar n ζ) * polytorusDiagChar n ζ = 1
  rw [Complex.star_def, Complex.conj_mul', norm_polytorusDiagChar_apply]; norm_num

/-- The diagonal coordinate character $\chi_n$ belongs to $A(\mathbb{T}^n)$. -/
theorem polytorusDiagChar_mem_polydiscBoundaryAlg (n : ℕ) :
    polytorusDiagChar n ∈ polydiscBoundaryAlg n := by
  refine ⟨∏ i : Fin n, DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1)) i, ?_⟩
  ext ζ; simp [map_prod]

/-- The coordinate-vanishing boundary ideal
$A_{\vec{0}}(\mathbb{T}^n) = \{\chi_n \cdot g : g \in A(\mathbb{T}^n)\}$ as a
$\mathbb{C}$-submodule of $C(\mathbb{T}^n, \mathbb{C})$. -/
@[expose] def polydiscZeroAxesSubmodule (n : ℕ) : Submodule ℂ C(Fin n → Circle, ℂ) where
  carrier := {h : C(Fin n → Circle, ℂ) | ∃ g ∈ polydiscBoundaryAlg n, h = polytorusDiagChar n * g}
  zero_mem' := ⟨0, (polydiscBoundaryAlg n).zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
    exact ⟨g₁ + g₂, (polydiscBoundaryAlg n).add_mem hg₁ hg₂, (mul_add _ _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨g, hg, rfl⟩
    exact ⟨c • g, (polydiscBoundaryAlg n).toSubmodule.smul_mem c hg, (mul_smul_comm c _ g).symm⟩

lemma polydiscZeroAxesSubmodule_def (n : ℕ) :
    (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) =
      {h : C(Fin n → Circle, ℂ) | ∃ g ∈ polydiscBoundaryAlg n, h = polytorusDiagChar n * g} := rfl

@[grind =] lemma mem_polydiscZeroAxesSubmodule_iff {n : ℕ} {h : C(Fin n → Circle, ℂ)} :
    h ∈ polydiscZeroAxesSubmodule n ↔
      ∃ g ∈ polydiscBoundaryAlg n, h = polytorusDiagChar n * g := Iff.rfl

/-- The subspace $A_{\vec{0}}(\mathbb{T}^n)$ is contained in $A(\mathbb{T}^n)$. -/
theorem polydiscZeroAxesSubmodule_le_polydiscBoundaryAlg (n : ℕ) :
    polydiscZeroAxesSubmodule n ≤ (polydiscBoundaryAlg n).toSubmodule := by
  rintro _ ⟨g, hg, rfl⟩
  exact (polydiscBoundaryAlg n).mul_mem (polytorusDiagChar_mem_polydiscBoundaryAlg n) hg

/-- Multiplication by any element of $A(\mathbb{T}^n)$ preserves $A_{\vec{0}}(\mathbb{T}^n)$,
exhibiting $A_{\vec{0}}(\mathbb{T}^n)$ as an ideal of $A(\mathbb{T}^n)$. -/
theorem mul_mem_polydiscZeroAxesSubmodule {n : ℕ} {f g : C(Fin n → Circle, ℂ)}
    (hf : f ∈ polydiscZeroAxesSubmodule n) (hg : g ∈ polydiscBoundaryAlg n) :
    f * g ∈ polydiscZeroAxesSubmodule n := by
  obtain ⟨k, hk, rfl⟩ := mem_polydiscZeroAxesSubmodule_iff.mp hf
  exact ⟨k * g, (polydiscBoundaryAlg n).mul_mem hk hg, mul_assoc _ _ _⟩

/-- The coordinate-vanishing ideal $A_{\vec{0}}(\mathbb{T}^n)$ is norm-closed in
$C(\mathbb{T}^n, \mathbb{C})$. -/
theorem isClosed_polydiscZeroAxesSubmodule (n : ℕ) :
    IsClosed (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) := by
  have heq : (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) =
      (fun h : C(Fin n → Circle, ℂ) ↦ star (polytorusDiagChar n) * h) ⁻¹'
        (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) := by
    ext h
    simp only [SetLike.mem_coe, mem_polydiscZeroAxesSubmodule_iff, mem_preimage]
    refine ⟨?_, fun hh ↦ ⟨star (polytorusDiagChar n) * h, hh, ?_⟩⟩
    · rintro ⟨g, hg, rfl⟩; rwa [← mul_assoc, star_mul_polytorusDiagChar, one_mul]
    · rw [← mul_assoc, mul_comm (polytorusDiagChar n), star_mul_polytorusDiagChar, one_mul]
  rw [heq]
  exact (isClosed_polydiscBoundaryAlg n).preimage (continuous_const.mul continuous_id)

/-- Laurent monomial $\zeta \mapsto \prod_{i=1}^n \zeta_i^{k_i}$ on the polytorus $\mathbb{T}^n$. -/
@[expose] def polytorusMonomial {n : ℕ} (k : Fin n → ℤ) : C(Fin n → Circle, ℂ) :=
  ⟨fun ζ ↦ ∏ i : Fin n, (ζ i : ℂ) ^ k i,
    show Continuous fun ζ : Fin n → Circle ↦ ∏ i : Fin n, ((ζ i ^ k i : Circle) : ℂ) by fun_prop⟩

lemma polytorusMonomial_def {n : ℕ} (k : Fin n → ℤ) :
    (polytorusMonomial k : (Fin n → Circle) → ℂ) = fun ζ ↦ ∏ i : Fin n, (ζ i : ℂ) ^ k i := rfl

@[simp, grind =] lemma polytorusMonomial_apply {n : ℕ} (k : Fin n → ℤ) (ζ : Fin n → Circle) :
    polytorusMonomial k ζ = ∏ i : Fin n, (ζ i : ℂ) ^ k i := rfl

@[simp] lemma polytorusMonomial_zero (n : ℕ) : polytorusMonomial (0 : Fin n → ℤ) = 1 := by
  ext ζ; simp

lemma polytorusMonomial_add {n : ℕ} (k l : Fin n → ℤ) :
    polytorusMonomial (k + l) = polytorusMonomial k * polytorusMonomial l := by
  ext ζ
  simp only [polytorusMonomial_apply, Pi.add_apply, ContinuousMap.mul_apply,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (Circle.coe_ne_zero (ζ i)) (k i) (l i)

lemma polytorusDiagChar_mul_polytorusMonomial {n : ℕ} (k : Fin n → ℤ) :
    polytorusDiagChar n * polytorusMonomial k = polytorusMonomial (fun i ↦ 1 + k i) := by
  have h1 : polytorusDiagChar n = polytorusMonomial (fun _ : Fin n ↦ (1 : ℤ)) := by ext ζ; simp
  rw [h1, ← polytorusMonomial_add]; rfl

/-- Every nonnegative-exponent monomial $\zeta^\alpha$ ($\alpha \in \mathbb{N}^n$) belongs to
$A(\mathbb{T}^n)$. -/
theorem polytorusNatMonomial_mem_polydiscBoundaryAlg {n : ℕ} (α : Fin n → ℕ) :
    polytorusMonomial (fun i ↦ (α i : ℤ)) ∈ polydiscBoundaryAlg n := by
  refine ⟨∏ i : Fin n,
    DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1)) i ^ α i, ?_⟩
  ext ζ; simp [map_prod]

/-- Every strictly positive monomial $\zeta^\alpha$ ($\alpha_i \ge 1$ for all $i$) belongs to
$A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem polytorusPosMonomial_mem_polydiscZeroAxesSubmodule {n : ℕ} {α : Fin n → ℕ}
    (hα : ∀ i, 1 ≤ α i) :
    polytorusMonomial (fun i ↦ (α i : ℤ)) ∈ polydiscZeroAxesSubmodule n := by
  refine ⟨polytorusMonomial (fun i ↦ ((α i - 1 : ℕ) : ℤ)),
    polytorusNatMonomial_mem_polydiscBoundaryAlg _, ?_⟩
  rw [polytorusDiagChar_mul_polytorusMonomial]
  congr 1; ext i; have := hα i; omega

/-- The uniform closure of the $\mathbb{C}$-span of nonnegative monomials
$\{\zeta^\alpha : \alpha \in \mathbb{N}^n\}$ coincides with $A(\mathbb{T}^n)$. -/
theorem topologicalClosure_span_natMonomial_eq_polydiscBoundaryAlg (n : ℕ) :
    (Submodule.span ℂ
      (Set.range fun α : Fin n → ℕ ↦ polytorusMonomial (fun i ↦ (α i : ℤ)))).topologicalClosure =
      (polydiscBoundaryAlg n).toSubmodule := by
  set S := Submodule.span ℂ
    (Set.range fun α : Fin n → ℕ ↦ polytorusMonomial (fun i ↦ (α i : ℤ)))
  refine le_antisymm
    (S.topologicalClosure_minimal (Submodule.span_le.mpr ?_) (isClosed_polydiscBoundaryAlg n)) ?_
  · rintro _ ⟨α, rfl⟩; exact polytorusNatMonomial_mem_polydiscBoundaryAlg α
  · rintro g ⟨f, rfl⟩
    let evCoord := MvPolynomial.aeval (R := ℂ)
      (DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1)))
    have hf_mem : f ∈ closure (Set.range evCoord) := by
      rw [(denseRange_mvPolynomial_domainAlg_polydisc n).closure_range]; exact mem_univ f
    have hsub : polydiscToBoundary n '' Set.range evCoord ⊆ (S : Set C(Fin n → Circle, ℂ)) := by
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      induction p using MvPolynomial.induction_on' with
      | monomial s c =>
        have heq : polydiscToBoundary n (evCoord (MvPolynomial.monomial s c)) =
            c • polytorusMonomial (fun i ↦ (s i : ℤ)) := by
          ext ζ; rw [polydiscToBoundary_apply, polydisc_aeval_coord_apply,
            MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          simp [Algebra.smul_def]
        rw [heq]; exact S.smul_mem c (Submodule.subset_span ⟨fun i ↦ s i, rfl⟩)
      | add p q hp hq => rw [map_add, map_add]; exact S.add_mem hp hq
    exact closure_mono hsub (image_closure_subset_closure_image
      (isometry_polydiscToBoundary n).continuous ⟨f, hf_mem, rfl⟩)

/-- The uniform closure of the $\mathbb{C}$-span of strictly positive monomials
$\{\zeta^\alpha : \forall i,\, 1 \le \alpha_i\}$ coincides with $A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem topologicalClosure_span_posMonomial_eq_polydiscZeroAxesSubmodule (n : ℕ) :
    (Submodule.span ℂ ((fun α : Fin n → ℕ ↦ polytorusMonomial (fun i ↦ (α i : ℤ))) ''
      {α : Fin n → ℕ | ∀ i, 1 ≤ α i})).topologicalClosure =
      polydiscZeroAxesSubmodule n := by
  set S₀ := Submodule.span ℂ ((fun α : Fin n → ℕ ↦ polytorusMonomial (fun i ↦ (α i : ℤ))) ''
    {α : Fin n → ℕ | ∀ i, 1 ≤ α i})
  set S := Submodule.span ℂ
    (Set.range fun α : Fin n → ℕ ↦ polytorusMonomial (fun i ↦ (α i : ℤ)))
  refine le_antisymm (S₀.topologicalClosure_minimal (Submodule.span_le.mpr ?_)
    (isClosed_polydiscZeroAxesSubmodule n)) ?_
  · rintro _ ⟨α, hα, rfl⟩; exact polytorusPosMonomial_mem_polydiscZeroAxesSubmodule hα
  · rintro _ ⟨g, hg, rfl⟩
    have hg_cl : g ∈ closure (S : Set C(Fin n → Circle, ℂ)) := by
      change g ∈ S.topologicalClosure
      rwa [topologicalClosure_span_natMonomial_eq_polydiscBoundaryAlg n]
    have hmul_sub : (fun f : C(Fin n → Circle, ℂ) ↦ polytorusDiagChar n * f) ''
        (S : Set C(Fin n → Circle, ℂ)) ⊆ (S₀ : Set C(Fin n → Circle, ℂ)) := by
      rintro _ ⟨f, hf, rfl⟩
      exact Submodule.span_le (p := S₀.comap (LinearMap.mulLeft ℂ (polytorusDiagChar n))).mpr (by
        rintro _ ⟨α, rfl⟩
        change polytorusDiagChar n * polytorusMonomial (fun i ↦ (α i : ℤ)) ∈ S₀
        rw [polytorusDiagChar_mul_polytorusMonomial]
        refine Submodule.subset_span
          ⟨fun i ↦ α i + 1, fun _ ↦ Nat.succ_le_succ (Nat.zero_le _), ?_⟩
        congr 1; ext i; push_cast; ring) hf
    exact closure_mono hmul_sub
      (image_closure_subset_closure_image (continuous_const.mul continuous_id) ⟨g, hg_cl, rfl⟩)

end ZeroAxesAndMonomials

/-! ### Interpolation Sets -/

/-- A subset $K \subseteq \mathbb{T}^n$ is an interpolation set for
$X \subseteq C(\mathbb{T}^n, \mathbb{C})$ if every $\varphi \in C(K, \mathbb{C})$ is the
restriction of some $g \in X$. -/
@[expose] def IsInterpolationSet {n : ℕ} (X : Set C(Fin n → Circle, ℂ))
    (K : Set (Fin n → Circle)) : Prop :=
  ∀ φ : C(K, ℂ), ∃ g ∈ X, g.restrict K = φ

lemma isInterpolationSet_def {n : ℕ} (X : Set C(Fin n → Circle, ℂ))
    (K : Set (Fin n → Circle)) :
    IsInterpolationSet X K = ∀ φ : C(K, ℂ), ∃ g ∈ X, g.restrict K = φ := rfl

@[grind =] lemma isInterpolationSet_iff {n : ℕ} {X : Set C(Fin n → Circle, ℂ)}
    {K : Set (Fin n → Circle)} :
    IsInterpolationSet X K ↔ ∀ φ : C(K, ℂ), ∃ g ∈ X, g.restrict K = φ := Iff.rfl

/-- Ideal-shift invariance of interpolation sets: a subset $K \subseteq \mathbb{T}^n$ is an
interpolation set for $A(\mathbb{T}^n)$ if and only if it is an interpolation set for
$A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem isInterpolationSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule {n : ℕ}
    {K : Set (Fin n → Circle)} :
    IsInterpolationSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K ↔
      IsInterpolationSet (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) K := by
  refine ⟨fun hA φ ↦ ?_, fun hA0 φ ↦ ?_⟩
  · obtain ⟨g, hg, hgres⟩ := hA ((star (polytorusDiagChar n)).restrict K * φ)
    refine ⟨polytorusDiagChar n * g, ⟨g, hg, rfl⟩, ?_⟩
    ext x
    have hx := DFunLike.congr_fun hgres x
    simp only [ContinuousMap.restrict_apply, ContinuousMap.mul_apply] at hx ⊢
    have h1 := DFunLike.congr_fun (star_mul_polytorusDiagChar n) x.1
    simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply] at h1
    rw [hx, ← mul_assoc, mul_comm (polytorusDiagChar n x.1), h1, one_mul]
  · obtain ⟨g, hg, hgres⟩ := hA0 φ
    exact ⟨g, polydiscZeroAxesSubmodule_le_polydiscBoundaryAlg n hg, hgres⟩


/-! ### Annihilating Measures and Annihilator-Null Sets -/

/-- A complex Borel measure $\mu$ on $\mathbb{T}^n$ annihilates
$X \subseteq C(\mathbb{T}^n, \mathbb{C})$ ($\mu \in X^\perp$) if
$\int_{\mathbb{T}^n} g \, d\mu = 0$ for every $g \in X$. -/
@[expose] def IsAnnihilatingMeasure {n : ℕ} (X : Set C(Fin n → Circle, ℂ))
    (μ : ComplexMeasure (Fin n → Circle)) : Prop :=
  ∀ g ∈ X, ∫ᵛ ζ, g ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0

lemma isAnnihilatingMeasure_def {n : ℕ} (X : Set C(Fin n → Circle, ℂ))
    (μ : ComplexMeasure (Fin n → Circle)) :
    IsAnnihilatingMeasure X μ =
      ∀ g ∈ X, ∫ᵛ ζ, g ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 := rfl

@[grind =] lemma isAnnihilatingMeasure_iff {n : ℕ} {X : Set C(Fin n → Circle, ℂ)}
    {μ : ComplexMeasure (Fin n → Circle)} :
    IsAnnihilatingMeasure X μ ↔
      ∀ g ∈ X, ∫ᵛ ζ, g ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 := Iff.rfl

/-- A positive Borel measure $\mu$ on $\mathbb{T}^n$ annihilates
$X \subseteq C(\mathbb{T}^n, \mathbb{C})$ if $\mu$ is finite and
$\int_{\mathbb{T}^n} g \, d\mu = 0$ for every $g \in X$. -/
@[expose] def IsPosAnnihilatingMeasure {n : ℕ} (X : Set C(Fin n → Circle, ℂ))
    (μ : Measure (Fin n → Circle)) : Prop :=
  IsFiniteMeasure μ ∧ ∀ g ∈ X, ∫ ζ, g ζ ∂μ = 0

lemma isPosAnnihilatingMeasure_def {n : ℕ} (X : Set C(Fin n → Circle, ℂ))
    (μ : Measure (Fin n → Circle)) :
    IsPosAnnihilatingMeasure X μ = (IsFiniteMeasure μ ∧ ∀ g ∈ X, ∫ ζ, g ζ ∂μ = 0) := rfl

lemma isPosAnnihilatingMeasure_iff {n : ℕ} {X : Set C(Fin n → Circle, ℂ)}
    {μ : Measure (Fin n → Circle)} :
    IsPosAnnihilatingMeasure X μ ↔ IsFiniteMeasure μ ∧ ∀ g ∈ X, ∫ ζ, g ζ ∂μ = 0 := Iff.rfl

@[simp, grind =] lemma isPosAnnihilatingMeasure_iff_of_isFiniteMeasure {n : ℕ}
    {X : Set C(Fin n → Circle, ℂ)} {μ : Measure (Fin n → Circle)} [hμ : IsFiniteMeasure μ] :
    IsPosAnnihilatingMeasure X μ ↔ ∀ g ∈ X, ∫ ζ, g ζ ∂μ = 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hμ, h⟩⟩

private lemma scalarMeasureOfReal_toSignedMeasure_eq_withDensityᵥ_one {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    (VectorMeasure.scalarMeasureOfReal μ.toSignedMeasure : ComplexMeasure X) =
      μ.withDensityᵥ fun _ ↦ (1 : ℂ) := by
  have h1 : μ.toSignedMeasure = μ.withDensityᵥ fun _ ↦ (1 : ℝ) := by
    ext s hs; simp [Measure.toSignedMeasure_apply_measurable hs, withDensityᵥ_one_apply hs]
  rw [h1, VectorMeasure.scalarMeasureOfReal_withDensityᵥ]; simp

/-- A finite positive Borel measure $\mu$ on $\mathbb{T}^n$ annihilates $X$ if and only if its
canonically associated complex measure annihilates $X$. -/
theorem isPosAnnihilatingMeasure_iff_isAnnihilatingMeasure {n : ℕ}
    (X : Set C(Fin n → Circle, ℂ)) (μ : Measure (Fin n → Circle)) [IsFiniteMeasure μ] :
    IsPosAnnihilatingMeasure X μ ↔
      IsAnnihilatingMeasure X (VectorMeasure.scalarMeasureOfReal μ.toSignedMeasure) := by
  simp only [isPosAnnihilatingMeasure_iff_of_isFiniteMeasure, isAnnihilatingMeasure_iff,
    scalarMeasureOfReal_toSignedMeasure_eq_withDensityᵥ_one,
    VectorMeasure.integral_mul_withDensityᵥ_one]

/-- A subset $K \subseteq \mathbb{T}^n$ is an annihilator-null set for
$X \subseteq C(\mathbb{T}^n, \mathbb{C})$ if $|\mu|(K) = 0$ for every $\mu \in X^\perp$. -/
@[expose] def IsAnnihilatorNullSet {n : ℕ} (X : Set C(Fin n → Circle, ℂ))
    (K : Set (Fin n → Circle)) : Prop :=
  ∀ μ : ComplexMeasure (Fin n → Circle), IsAnnihilatingMeasure X μ → μ.variation K = 0

lemma isAnnihilatorNullSet_def {n : ℕ} (X : Set C(Fin n → Circle, ℂ))
    (K : Set (Fin n → Circle)) :
    IsAnnihilatorNullSet X K =
      ∀ μ : ComplexMeasure (Fin n → Circle), IsAnnihilatingMeasure X μ → μ.variation K = 0 := rfl

@[grind =] lemma isAnnihilatorNullSet_iff {n : ℕ} {X : Set C(Fin n → Circle, ℂ)}
    {K : Set (Fin n → Circle)} :
    IsAnnihilatorNullSet X K ↔
      ∀ μ : ComplexMeasure (Fin n → Circle), IsAnnihilatingMeasure X μ → μ.variation K = 0 :=
  Iff.rfl

private lemma isAnnihilatingMeasure_topologicalClosure_span_iff {n : ℕ}
    (G : Set C(Fin n → Circle, ℂ)) (μ : ComplexMeasure (Fin n → Circle)) :
    IsAnnihilatingMeasure ((Submodule.span ℂ G).topologicalClosure : Set C(Fin n → Circle, ℂ)) μ ↔
      ∀ g ∈ G, ∫ᵛ ζ, g ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 := by
  let L := μ.integralContinuousMap
  have hker (g : C(Fin n → Circle, ℂ)) :
      ∫ᵛ ζ, g ζ ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 ↔ g ∈ LinearMap.ker L.toLinearMap := by
    simp [L, LinearMap.mem_ker]
  simp_rw [isAnnihilatingMeasure_iff, hker]
  exact ⟨fun h g hg ↦ h g (Submodule.le_topologicalClosure _ (Submodule.subset_span hg)),
    fun h ↦ (Submodule.span ℂ G).topologicalClosure_minimal (Submodule.span_le.mpr h)
      L.isClosed_ker⟩

/-- A complex measure $\mu$ on $\mathbb{T}^n$ annihilates $A(\mathbb{T}^n)$ if and only if
$\int_{\mathbb{T}^n} \zeta^\alpha \, d\mu(\zeta) = 0$ for every $\alpha \in \mathbb{N}^n$. -/
theorem isAnnihilatingMeasure_polydiscBoundaryAlg_iff {n : ℕ}
    {μ : ComplexMeasure (Fin n → Circle)} :
    IsAnnihilatingMeasure (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) μ ↔
      ∀ α : Fin n → ℕ,
        ∫ᵛ ζ, polytorusMonomial (fun i ↦ (α i : ℤ)) ζ
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 := by
  have heq : (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) =
      ((Submodule.span ℂ (Set.range fun α : Fin n → ℕ ↦
        polytorusMonomial (fun i ↦ (α i : ℤ)))).topologicalClosure :
          Set C(Fin n → Circle, ℂ)) := by
    rw [topologicalClosure_span_natMonomial_eq_polydiscBoundaryAlg n]; rfl
  rw [heq, isAnnihilatingMeasure_topologicalClosure_span_iff]; simp

/-- A complex measure $\mu$ on $\mathbb{T}^n$ annihilates $A_{\vec{0}}(\mathbb{T}^n)$ if and only
if $\int_{\mathbb{T}^n} \zeta^\alpha \, d\mu(\zeta) = 0$ for every $\alpha \in \mathbb{N}^n$ with
$\alpha_i \ge 1$ for all $i$. -/
theorem isAnnihilatingMeasure_polydiscZeroAxesSubmodule_iff {n : ℕ}
    {μ : ComplexMeasure (Fin n → Circle)} :
    IsAnnihilatingMeasure (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) μ ↔
      ∀ α : Fin n → ℕ, (∀ i, 1 ≤ α i) →
        ∫ᵛ ζ, polytorusMonomial (fun i ↦ (α i : ℤ)) ζ
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 := by
  rw [← topologicalClosure_span_posMonomial_eq_polydiscZeroAxesSubmodule n,
    isAnnihilatingMeasure_topologicalClosure_span_iff]; simp

/-- Ideal-shift invariance of annihilator-null sets: a subset $K \subseteq \mathbb{T}^n$ is an
annihilator-null set for $A(\mathbb{T}^n)$ if and only if it is an annihilator-null set for
$A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem isAnnihilatorNullSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule {n : ℕ}
    {K : Set (Fin n → Circle)} :
    IsAnnihilatorNullSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K ↔
      IsAnnihilatorNullSet (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) K := by
  refine ⟨fun hA μ hμ ↦ ?_, fun hA0 μ hμ ↦
    hA0 μ fun g hg ↦ hμ g (polydiscZeroAxesSubmodule_le_polydiscBoundaryAlg n hg)⟩
  have hint : μ.Integrable (polytorusDiagChar n) :=
    (polytorusDiagChar n).integrable μ.variation
  let ν := μ.withDensity (polytorusDiagChar n) (ContinuousLinearMap.mul ℝ ℂ)
  have hν : IsAnnihilatingMeasure (polydiscBoundaryAlg n : Set _) ν := by
    rw [isAnnihilatingMeasure_iff]; intro g hg
    rw [VectorMeasure.integral_withDensity_mul hint]
    simpa only [ContinuousMap.mul_apply, mul_comm (g _)] using hμ _ ⟨g, hg, rfl⟩
  have hvar : ν.variation = μ.variation := by
    rw [VectorMeasure.variation_withDensity_mul hint]
    have h1 : (fun x : Fin n → Circle ↦ ‖polytorusDiagChar n x‖ₑ) = 1 := by
      ext x; simp [eNorm_eq_nnNorm, ← norm_toNNReal]
    rw [h1, withDensity_one]
  exact hvar ▸ hA ν hν


/-! ### Isotropic Gaussian Boundary Peaking Function -/

section GaussianPeaking

/-- Isotropic Gaussian boundary peaking function
$f_p(\zeta) = \exp\bigl(\sum_{j=1}^n (\overline{p_j}\zeta_j - 1)\bigr)$ on $\mathbb{T}^n$ at
$p \in \mathbb{T}^n$. -/
@[expose] def polydiscGaussianPeak {n : ℕ} (p : Fin n → Circle) : C(Fin n → Circle, ℂ) :=
  ⟨fun ζ ↦ Complex.exp (∑ j : Fin n, (star (p j : ℂ) * (ζ j : ℂ) - 1)), by fun_prop⟩

lemma polydiscGaussianPeak_def {n : ℕ} (p : Fin n → Circle) :
    (polydiscGaussianPeak p : (Fin n → Circle) → ℂ) =
      fun ζ ↦ Complex.exp (∑ j : Fin n, (star (p j : ℂ) * (ζ j : ℂ) - 1)) := rfl

@[simp, grind =] lemma polydiscGaussianPeak_apply {n : ℕ} (p ζ : Fin n → Circle) :
    polydiscGaussianPeak p ζ = Complex.exp (∑ j : Fin n, (star (p j : ℂ) * (ζ j : ℂ) - 1)) := rfl

/-- The Gaussian peaking function `PaperLib.PolydiscBoundary.polydiscGaussianPeak p` belongs to
$A(\mathbb{T}^n)$. -/
theorem polydiscGaussianPeak_mem_polydiscBoundaryAlg {n : ℕ} (p : Fin n → Circle) :
    polydiscGaussianPeak p ∈ polydiscBoundaryAlg n := by
  let g : (Fin n → ℂ) → ℂ := fun z ↦ Complex.exp (∑ j : Fin n, (star (p j : ℂ) * z j - 1))
  have hgd : Differentiable ℂ g :=
    Complex.differentiable_exp.comp (Differentiable.fun_sum fun j _ ↦
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).differentiable.const_mul
        (star (p j : ℂ))).sub (differentiable_const 1)))
  have hgb : ∀ z ∈ closure (ball (0 : Fin n → ℂ) 1), ‖g z‖ ≤ 1 := fun z hz ↦ by
    have hz_cb := mem_closedBall_zero_iff.mp
      (closure_minimal ball_subset_closedBall isClosed_closedBall hz)
    simp only [g, Complex.norm_exp, Real.exp_le_one_iff, re_sum]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have h1 := Complex.re_le_norm (star (p j : ℂ) * z j)
    have h2 : ‖star (p j : ℂ) * z j‖ ≤ 1 := by
      rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
      exact (norm_le_pi_norm z j).trans hz_cb
    simp only [sub_re, one_re]; linarith
  exact ⟨DomainAlg.of (ball (0 : Fin n → ℂ) 1) hgd.continuous.continuousOn hgd.differentiableOn
    hgb, by ext ζ; rfl⟩

/-- At the peak point $p \in \mathbb{T}^n$,
`PaperLib.PolydiscBoundary.polydiscGaussianPeak p p = 1`. -/
theorem polydiscGaussianPeak_self {n : ℕ} (p : Fin n → Circle) :
    polydiscGaussianPeak p p = 1 := by
  rw [polydiscGaussianPeak_apply, Finset.sum_eq_zero fun j _ ↦ ?_, Complex.exp_zero]
  rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; norm_num

/-- Exact $\ell^2$-Gaussian modulus formula on $\mathbb{T}^n$:
$\|f_p(\zeta)\| = \exp\bigl(-\frac{1}{2}\sum_{j=1}^n |\zeta_j - p_j|^2\bigr)$. -/
theorem norm_polydiscGaussianPeak_apply {n : ℕ} (p ζ : Fin n → Circle) :
    ‖polydiscGaussianPeak p ζ‖ =
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin n, ‖(ζ j : ℂ) - (p j : ℂ)‖ ^ 2) := by
  rw [polydiscGaussianPeak_apply, Complex.norm_exp, re_sum, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  set u : ℂ := (ζ j : ℂ); set v : ℂ := (p j : ℂ)
  have hu : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have hv : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have huv : ‖u - v‖ ^ 2 = (u.re - v.re) * (u.re - v.re) + (u.im - v.im) * (u.im - v.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im]
  have hre : (star v * u - 1).re = v.re * u.re + v.im * u.im - 1 := by simp [mul_re]
  linarith

/-- Uniform norm bound `‖polydiscGaussianPeak p‖ ≤ 1` on $C(\mathbb{T}^n, \mathbb{C})$. -/
theorem norm_polydiscGaussianPeak_le_one {n : ℕ} (p : Fin n → Circle) :
    ‖polydiscGaussianPeak p‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun ζ ↦ by
    rw [norm_polydiscGaussianPeak_apply, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end GaussianPeaking

/-! ### Rudin's Interpolation--Annihilator Duality Theorem -/

section RudinDuality

private def clipUnitDisc (w : ℂ) : ℂ := ((max 1 ‖w‖)⁻¹ : ℝ) • w

private lemma continuous_clipUnitDisc : Continuous clipUnitDisc :=
  ((continuous_const.max continuous_norm).inv₀ fun _ ↦ by positivity).smul continuous_id

private lemma norm_clipUnitDisc_le_one (w : ℂ) : ‖clipUnitDisc w‖ ≤ 1 := by
  rw [clipUnitDisc, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _)))]
  by_cases hw : ‖w‖ ≤ 1
  · rw [max_eq_left hw, inv_one, one_mul]; exact hw
  · push Not at hw; rw [max_eq_right hw.le, inv_mul_cancel₀ (zero_lt_one.trans hw).ne']

private lemma clipUnitDisc_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) : clipUnitDisc w = w := by
  rw [clipUnitDisc, max_eq_left hw, inv_one, one_smul]

private lemma norm_clipUnitDisc_sub_le {w z : ℂ} (hz : ‖z‖ = 1) :
    ‖clipUnitDisc w - z‖ ≤ 2 * ‖w - z‖ := by
  have h1 : ‖clipUnitDisc w - w‖ ≤ ‖w - z‖ := by
    by_cases hw : ‖w‖ ≤ 1
    · rw [clipUnitDisc_of_norm_le_one hw, sub_self, norm_zero]; exact norm_nonneg _
    · push Not at hw
      have hpos : 0 < ‖w‖ := zero_lt_one.trans hw
      have hsub : clipUnitDisc w - w = (‖w‖⁻¹ - 1 : ℝ) • w := by
        simp [clipUnitDisc, max_eq_right hw.le, sub_smul]
      rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hw.le)),
        show -(‖w‖⁻¹ - 1) * ‖w‖ = ‖w‖ - 1 by field_simp [hpos.ne']; ring, ← hz]
      exact (abs_le.mp (abs_norm_sub_norm_le w z)).2
  calc ‖clipUnitDisc w - z‖ = ‖(clipUnitDisc w - w) + (w - z)‖ := by ring_nf
    _ ≤ ‖clipUnitDisc w - w‖ + ‖w - z‖ := norm_add_le _ _
    _ ≤ 2 * ‖w - z‖ := by linarith

private lemma exists_tietze_norm_le_one {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormalSpace X] {K : Set X} [CompactSpace K] (hK : IsClosed K) (ψ : C(K, ℂ)) (hψ : ‖ψ‖ ≤ 1) :
    ∃ h : C(X, ℂ), h.restrict K = ψ ∧ ‖h‖ ≤ 1 := by
  let u₀ : C(K, ℝ) := ⟨fun x ↦ (ψ x).re, Complex.continuous_re.comp ψ.continuous⟩
  let v₀ : C(K, ℝ) := ⟨fun x ↦ (ψ x).im, Complex.continuous_im.comp ψ.continuous⟩
  obtain ⟨u, hu⟩ := u₀.exists_restrict_eq hK
  obtain ⟨v, hv⟩ := v₀.exists_restrict_eq hK
  let h₀ : C(X, ℂ) := u.realToRCLike ℂ + (Complex.I : ℂ) • v.realToRCLike ℂ
  let h : C(X, ℂ) := ⟨fun x ↦ clipUnitDisc (h₀ x), continuous_clipUnitDisc.comp h₀.continuous⟩
  refine ⟨h, ?_, (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ norm_clipUnitDisc_le_one _⟩
  ext x
  have hux := DFunLike.congr_fun hu x
  have hvx := DFunLike.congr_fun hv x
  have hx_eq : h₀ x.1 = ψ x := by
    change (u x.1 : ℂ) + Complex.I * (v x.1 : ℂ) = ψ x
    rw [show u x.1 = (ψ x).re from hux, show v x.1 = (ψ x).im from hvx, mul_comm Complex.I]
    exact Complex.re_add_im (ψ x)
  change clipUnitDisc (h₀ x.1) = ψ x
  rw [hx_eq]; exact clipUnitDisc_of_norm_le_one ((ψ.norm_coe_le_norm x).trans hψ)

private def restrictCLM (n : ℕ) (K : Set (Fin n → Circle)) [CompactSpace K] :
    C(Fin n → Circle, ℂ) →L[ℂ] C(K, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ContinuousMap.restrict K h
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun h ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg h)).mpr fun x ↦ h.norm_coe_le_norm x.1

private lemma pullback_measure_compl_eq_zero {n : ℕ} {K : Set (Fin n → Circle)} [CompactSpace K]
    (hK : IsCompact K) (Λ : StrongDual ℂ C(K, ℂ)) :
    let Λ_tilde : StrongDual ℂ C(Fin n → Circle, ℂ) := Λ.comp (restrictCLM n K)
    let μ_reg := (MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv
      (X := Fin n → Circle)).symm Λ_tilde
    (μ_reg : ComplexMeasure (Fin n → Circle)).variation Kᶜ = 0 ∧
      (μ_reg : ComplexMeasure (Fin n → Circle)).variation.real K = ‖Λ‖ := by
  intro Λ_tilde μ_reg
  have hnorm_eq : ‖Λ_tilde‖ = ‖Λ‖ := by
    refine le_antisymm (Λ_tilde.opNorm_le_bound (norm_nonneg Λ) fun h ↦
      (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousMap.norm_le _ (norm_nonneg h)).mpr fun x ↦ h.norm_coe_le_norm x.1)
        (norm_nonneg Λ))) (Λ.opNorm_le_bound (norm_nonneg Λ_tilde) fun ψ ↦ ?_)
    rcases eq_or_lt_of_le (norm_nonneg ψ) with h0 | hpos
    · simp [norm_eq_zero.mp h0.symm]
    · let ψ₁ : C(K, ℂ) := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
      have hψ₁ : ‖ψ₁‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      obtain ⟨h₁, hh₁_res, hh₁_norm⟩ := exists_tietze_norm_le_one hK.isClosed ψ₁ hψ₁
      have hle : ‖Λ ψ₁‖ ≤ ‖Λ_tilde‖ := (congrArg Λ hh₁_res.symm) ▸
        (Λ_tilde.le_opNorm h₁).trans (mul_le_of_le_one_right (norm_nonneg _) hh₁_norm)
      have hψ_eq : ψ = (‖ψ‖ : ℂ) • ψ₁ := by simp [ψ₁, smul_smul, mul_inv_cancel₀ hpos.ne']
      calc ‖Λ ψ‖ = ‖ψ‖ * ‖Λ ψ₁‖ := by
            conv_lhs =>
              rw [hψ_eq, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        _ ≤ ‖Λ_tilde‖ * ‖ψ‖ := by nlinarith
  set ν_abs := MeasureTheory.ComplexRadon.totalVariationMeasure Λ_tilde
  have hcompact_zero : ∀ L : Set (Fin n → Circle), L ⊆ Kᶜ → IsCompact L → ν_abs L = 0 := by
    intro L hLK hL
    obtain ⟨η, hηL, hηK, hηIcc⟩ := exists_continuous_zero_one_of_isClosed
      hL.isClosed hK.isClosed (disjoint_left.mpr fun _ hxL hxK ↦ hLK hxL hxK)
    have hdom : ν_abs ≤ ν_abs.restrict Lᶜ :=
      MeasureTheory.ComplexRadon.totalVariationMeasure_le_of_forall_norm_le
        Λ_tilde (ν_abs.restrict Lᶜ) fun f ↦ by
          let g : C(Fin n → Circle, ℂ) := η.realToRCLike ℂ * f
          have hfg : Λ_tilde f = Λ_tilde g := congrArg Λ (by
            ext x; change f x.1 = (η x.1 : ℂ) * f x.1; simp [hηK x.2])
          rw [hfg]
          refine (MeasureTheory.ComplexRadon.norm_apply_le_integral_norm Λ_tilde g).trans ?_
          rw [← integral_indicator hL.isClosed.isOpen_compl.measurableSet]
          refine integral_mono (g.integrable ν_abs).norm
            ((f.integrable ν_abs).norm.indicator hL.isClosed.isOpen_compl.measurableSet) fun x ↦ ?_
          by_cases hxL : x ∈ L
          · simp [hxL, g, hηL hxL]
          · rw [indicator_of_mem (show x ∈ Lᶜ from hxL)]
            change ‖(η x : ℂ) * f x‖ ≤ ‖f x‖
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hηIcc x).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hηIcc x).2
    refine le_bot_iff.mp ((hdom L).trans_eq ?_)
    rw [Measure.restrict_apply' hL.isClosed.isOpen_compl.measurableSet]; simp
  have hKc : (μ_reg : ComplexMeasure (Fin n → Circle)).variation Kᶜ = 0 := by
    change ν_abs Kᶜ = 0; rw [hK.isClosed.isOpen_compl.measurableSet.measure_eq_iSup_isCompact]
    exact le_bot_iff.mp (iSup_le fun L ↦ iSup_le fun hLK ↦
      iSup_le fun hL ↦ (hcompact_zero L hLK hL).le)
  have huniv : (μ_reg : ComplexMeasure (Fin n → Circle)).variation.real Set.univ = ‖Λ‖ :=
    hnorm_eq ▸ MeasureTheory.ComplexRadon.real_totalVariationMeasure_univ Λ_tilde
  have hadd := measureReal_union (μ := (μ_reg : ComplexMeasure (Fin n → Circle)).variation)
    disjoint_compl_right hK.isClosed.isOpen_compl.measurableSet
  rw [union_compl_self, measureReal_def (s := Kᶜ), hKc, ENNReal.toReal_zero, add_zero] at hadd
  exact ⟨hKc, hadd.symm.trans huniv⟩

private lemma closedBall_subset_closure_image_ball_of_opNorm_comp_eq
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F)
    (hdual : ∀ Λ : StrongDual ℂ F, ‖Λ.comp T‖ = ‖Λ‖) :
    closedBall (0 : F) 1 ⊆ closure (T '' ball (0 : E) 1) := fun ψ hψ ↦ by
  by_contra hnot
  have hconv : Convex ℝ (closure (T '' ball (0 : E) 1)) :=
    ((convex_ball (0 : E) 1).linear_image (T.toLinearMap.restrictScalars ℝ)).closure
  obtain ⟨f, u, hfC, huψ⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv isClosed_closure hnot
  have hu_pos : 0 < u := by
    simpa using hfC 0 (subset_closure ⟨0, mem_ball_self zero_lt_one, map_zero _⟩)
  have hfT_ball : ∀ w ∈ ball (0 : E) 1, ‖(f.comp T) w‖ ≤ u := fun w hw ↦ by
    set z : ℂ := f (T w)
    by_cases hz : z = 0
    · simp [z, hz, hu_pos.le]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let c : ℂ := star z / (‖z‖ : ℂ)
      have hcw : c • w ∈ ball (0 : E) 1 := by
        rw [mem_ball_zero_iff, norm_smul, show ‖c‖ = 1 by simp [c, hzn.ne'], one_mul]
        exact mem_ball_zero_iff.mp hw
      have hlt := hfC (T (c • w)) (subset_closure ⟨c • w, hcw, rfl⟩)
      have heval : f (T (c • w)) = (‖z‖ : ℂ) := by
        rw [map_smul, map_smul, smul_eq_mul]
        change (star z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ)
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
        field_simp [Complex.ofReal_ne_zero.mpr hzn.ne']
      rw [heval] at hlt; simpa [z] using hlt.le
  have hfT_norm : ‖f.comp T‖ ≤ u :=
    (f.comp T).opNorm_le_bound hu_pos.le fun x ↦
      le_of_forall_pos_le_add fun η hη ↦ by
        let r : ℝ := ‖x‖ + η / (u + 1)
        have hr_pos : 0 < r := by positivity
        have hrx : ‖((r⁻¹ : ℝ) : ℂ) • x‖ < 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
          exact (inv_mul_lt_iff₀ hr_pos).mpr
            (by dsimp [r]; linarith [div_pos hη (by positivity : 0 < u + 1)])
        have hb := hfT_ball _ (mem_ball_zero_iff.mpr hrx)
        rw [map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos] at hb
        have hu_div : u * (η / (u + 1)) ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        dsimp [r] at hb
        change ‖(f.comp T) x‖ ≤ _ at hb
        rw [add_mul, mul_comm ‖x‖ u, mul_comm _ u] at hb
        linarith
  have hcontra : u < u := calc
    u < (f ψ).re := huψ
    _ ≤ ‖f ψ‖ := Complex.re_le_norm _
    _ ≤ ‖f‖ * ‖ψ‖ := f.le_opNorm ψ
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hψ) (norm_nonneg f)
    _ = ‖f.comp T‖ := by rw [mul_one, hdual f]
    _ ≤ u := hfT_norm
  exact hcontra.false

private lemma exists_norm_lt_of_closedBall_subset_closure_image_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F)
    (hball_sub : closedBall (0 : F) 1 ⊆ closure (T '' ball (0 : E) 1))
    {φ : F} (hφ_pos : 0 < ‖φ‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, T u = φ ∧ ‖u‖ < (1 + ε) * ‖φ‖ := by
  let δ : ℝ := min (ε / (2 * (1 + ε))) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_geom : (1 - δ)⁻¹ < 1 + ε := by
    rw [inv_lt_iff_one_lt_mul₀ (sub_pos.mpr hδ_lt1)]
    have hδ_le : δ * (2 * (1 + ε)) ≤ ε :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by positivity))
    nlinarith
  have hstep : ∀ (ψ : F) {B : ℝ}, 0 < B → ‖ψ‖ ≤ B →
      ∃ w : E, ‖w‖ ≤ B ∧ ‖ψ - T w‖ ≤ δ * B := fun ψ {B} hB hψB ↦ by
    let ψ₁ : F := ((B⁻¹ : ℝ) : ℂ) • ψ
    have hψ₁ : ψ₁ ∈ closedBall (0 : F) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
      exact (inv_mul_le_iff₀ hB).mpr (by linarith)
    obtain ⟨_, ⟨v, hv_ball, rfl⟩, hv_dist⟩ :=
      Metric.mem_closure_iff.mp (hball_sub hψ₁) δ hδ_pos
    rw [mem_ball_zero_iff] at hv_ball; rw [dist_eq_norm] at hv_dist
    refine ⟨((B : ℝ) : ℂ) • v, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]; nlinarith
    · have heq : ψ - T (((B : ℝ) : ℂ) • v) = ((B : ℝ) : ℂ) • (ψ₁ - T v) := by
        rw [map_smul, smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hB.ne',
          Complex.ofReal_one, one_smul]
      rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]; nlinarith
  let iter : ∀ m : ℕ, {ψ : F // ‖ψ‖ ≤ δ ^ m * ‖φ‖} :=
    Nat.rec ⟨φ, by simp⟩ fun m ih ↦
      let hEx := hstep ih.1 (mul_pos (pow_pos hδ_pos m) hφ_pos) ih.2
      ⟨ih.1 - T hEx.choose, by simpa only [pow_succ', mul_assoc] using hEx.choose_spec.2⟩
  let u_seq : ℕ → E := fun m ↦
    (hstep (iter m).1 (mul_pos (pow_pos hδ_pos m) hφ_pos) (iter m).2).choose
  have hu_norm : ∀ m, ‖u_seq m‖ ≤ δ ^ m * ‖φ‖ := fun m ↦
    (hstep (iter m).1 (mul_pos (pow_pos hδ_pos m) hφ_pos) (iter m).2).choose_spec.1
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, T (u_seq m) = φ - (iter N).1 := by
    intro N; induction N with
    | zero => simp [iter]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      change _ + T (u_seq N) = φ - ((iter N).1 - _)
      abel
  have hsum_norm : Summable (fun m ↦ ‖u_seq m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_norm
      ((summable_geometric_of_lt_one hδ_pos.le hδ_lt1).mul_right ‖φ‖)
  have hsum_u : Summable u_seq := hsum_norm.of_norm
  refine ⟨∑' m, u_seq m, ?_, ?_⟩
  · have h1 : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, T (u_seq m))
        atTop (𝓝 (T (∑' m, u_seq m))) := by
      simpa only [Function.comp_def, map_sum] using
        (T.continuous.tendsto (∑' m, u_seq m)).comp hsum_u.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, T (u_seq m)) atTop (𝓝 φ) := by
      simp_rw [hpart]
      simpa using tendsto_const_nhds.sub (squeeze_zero_norm (fun N ↦ (iter N).2)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ_pos.le hδ_lt1).mul_const ‖φ‖))
    exact tendsto_nhds_unique h1 h2
  · calc ‖∑' m, u_seq m‖ ≤ ∑' m, ‖u_seq m‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' m, δ ^ m * ‖φ‖ :=
        hsum_norm.tsum_le_tsum hu_norm
          ((summable_geometric_of_lt_one hδ_pos.le hδ_lt1).mul_right ‖φ‖)
      _ = (1 - δ)⁻¹ * ‖φ‖ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hδ_pos.le hδ_lt1]
      _ < (1 + ε) * ‖φ‖ := mul_lt_mul_of_pos_right hδ_geom hφ_pos

private lemma exists_preimage_norm_le_of_quotient
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (R_X : E →L[ℂ] F)
    (hR_X_le : ∀ g : E, ‖R_X g‖ ≤ ‖g‖) (I : Submodule ℂ E) [IsClosed (I : Set E)]
    (hker : I ≤ LinearMap.ker R_X.toLinearMap)
    (hdual : ∀ Λ : StrongDual ℂ F, ‖Λ‖ ≤ ‖Λ.comp R_X‖)
    {φ : F} (hφ_pos : 0 < ‖φ‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E, R_X g = φ ∧ ‖g‖ ≤ (1 + ε) * ‖φ‖ := by
  let R_lin : (E ⧸ I) →ₗ[ℂ] F := I.liftQ R_X.toLinearMap hker
  have hR_le : ∀ u : E ⧸ I, ‖R_lin u‖ ≤ ‖u‖ := fun u ↦
    le_of_forall_pos_lt_add fun η hη ↦ by
      obtain ⟨g, rfl, hg⟩ := Submodule.Quotient.norm_mk_lt u hη
      exact (hR_X_le g).trans_lt hg
  let R_bar : (E ⧸ I) →L[ℂ] F := R_lin.mkContinuous 1 fun u ↦ by rw [one_mul]; exact hR_le u
  have hdual_bar : ∀ Λ : StrongDual ℂ F, ‖Λ.comp R_bar‖ = ‖Λ‖ := fun Λ ↦ by
    refine le_antisymm ((Λ.comp R_bar).opNorm_le_bound (norm_nonneg Λ) fun u ↦
      (Λ.le_opNorm (R_bar u)).trans (mul_le_mul_of_nonneg_left (hR_le u) (norm_nonneg Λ))) ?_
    refine (hdual Λ).trans ((Λ.comp R_X).opNorm_le_bound (norm_nonneg (Λ.comp R_bar)) fun g ↦ ?_)
    have heq : (Λ.comp R_X) g = (Λ.comp R_bar) (I.mkQ g) := by
      change Λ (R_X g) = Λ (I.liftQ R_X.toLinearMap hker (I.mkQ g))
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply]; rfl
    rw [heq]
    exact ((Λ.comp R_bar).le_opNorm (I.mkQ g)).trans
      (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le I g) (norm_nonneg (Λ.comp R_bar)))
  obtain ⟨u_tot, hR_tot, hu_tot_lt⟩ := exists_norm_lt_of_closedBall_subset_closure_image_ball
    R_bar (closedBall_subset_closure_image_ball_of_opNorm_comp_eq R_bar hdual_bar) hφ_pos hε
  obtain ⟨g, hg_mk, hg_norm⟩ := Submodule.Quotient.norm_mk_lt u_tot (sub_pos.mpr hu_tot_lt)
  refine ⟨g, ?_, hg_norm.le.trans_eq (add_sub_cancel _ _)⟩
  rw [← hR_tot, ← hg_mk]
  exact (Submodule.liftQ_apply I R_X.toLinearMap g).symm

private lemma exists_mem_of_isAnnihilatorNullSet_aux {n : ℕ}
    {X : Submodule ℂ C(Fin n → Circle, ℂ)} (hX : IsClosed (X : Set C(Fin n → Circle, ℂ)))
    {K : Set (Fin n → Circle)} [CompactSpace K] (hK : IsCompact K)
    (hnull : IsAnnihilatorNullSet (X : Set C(Fin n → Circle, ℂ)) K)
    (φ : C(K, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ X, g.restrict K = φ ∧ ‖g‖ ≤ (1 + ε) * ‖φ‖ := by
  by_cases hφ0 : ‖φ‖ = 0
  · exact ⟨0, X.zero_mem, by rw [norm_eq_zero.mp hφ0]; rfl, by rw [hφ0, mul_zero, norm_zero]⟩
  have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
  have : CompleteSpace X := hX.completeSpace_coe
  let R_X : X →L[ℂ] C(K, ℂ) := (restrictCLM n K).comp X.subtypeL
  have hR_X_le : ∀ g : X, ‖R_X g‖ ≤ ‖g‖ := fun g ↦
    (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦ g.1.norm_coe_le_norm x.1
  have hdual : ∀ Λ : StrongDual ℂ C(K, ℂ), ‖Λ‖ ≤ ‖Λ.comp R_X‖ := fun Λ ↦ by
    obtain ⟨Ψ, hΨ_ext, hΨ_norm⟩ := exists_extension_norm_eq X (Λ.comp R_X)
    let eqv := MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv (X := Fin n → Circle)
    let lam_reg := eqv.symm Ψ
    let Λ_tilde : StrongDual ℂ C(Fin n → Circle, ℂ) := Λ.comp (restrictCLM n K)
    let μ_reg := eqv.symm Λ_tilde
    obtain ⟨_, hμ_K⟩ := pullback_measure_compl_eq_zero hK Λ
    let μ_diff : ComplexMeasure (Fin n → Circle) :=
      (μ_reg : ComplexMeasure (Fin n → Circle)) - (lam_reg : ComplexMeasure (Fin n → Circle))
    have hμ_ann : IsAnnihilatingMeasure (X : Set C(Fin n → Circle, ℂ)) μ_diff := by
      rw [isAnnihilatingMeasure_iff]; intro g hg
      rw [VectorMeasure.integral_sub_vectorMeasure (g.integrable _) (g.integrable _),
        ← MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv_apply μ_reg g,
        ← MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv_apply lam_reg g,
        show eqv μ_reg = Λ_tilde from eqv.apply_symm_apply Λ_tilde,
        show eqv lam_reg = Ψ from eqv.apply_symm_apply Ψ, hΨ_ext ⟨g, hg⟩]
      exact sub_self _
    have hvar_le : (μ_reg : ComplexMeasure (Fin n → Circle)).variation K ≤
        (lam_reg : ComplexMeasure (Fin n → Circle)).variation Set.univ := by
      calc (μ_reg : ComplexMeasure (Fin n → Circle)).variation K
          = ((lam_reg : ComplexMeasure (Fin n → Circle)) + μ_diff).variation K := by
            rw [add_sub_cancel]
        _ ≤ (lam_reg : ComplexMeasure (Fin n → Circle)).variation K + μ_diff.variation K :=
            VectorMeasure.variation_add_le K
        _ ≤ (lam_reg : ComplexMeasure (Fin n → Circle)).variation Set.univ := by
            rw [hnull μ_diff hμ_ann, add_zero]; exact measure_mono (subset_univ K)
    have hreal_le := ENNReal.toReal_mono (measure_ne_top _ _) hvar_le
    rw [← measureReal_def, ← measureReal_def] at hreal_le
    have hlam_univ : (lam_reg : ComplexMeasure (Fin n → Circle)).variation.real Set.univ = ‖Ψ‖ :=
      MeasureTheory.ComplexRadon.real_totalVariationMeasure_univ Ψ
    linarith
  have : IsClosed ((LinearMap.ker R_X.toLinearMap : Submodule ℂ X) : Set X) := R_X.isClosed_ker
  obtain ⟨g, hg_res, hg_norm⟩ := exists_preimage_norm_le_of_quotient R_X hR_X_le
    (LinearMap.ker R_X.toLinearMap) le_rfl hdual hφ_pos hε
  exact ⟨g.1, g.2, hg_res, hg_norm⟩

/-- **General closed-subspace interpolation sufficiency with $(1 + \varepsilon)$ norm control**:
for any norm-closed $\mathbb{C}$-linear subspace $X \subseteq C(\mathbb{T}^n, \mathbb{C})$ and any
compact subset $K \subseteq \mathbb{T}^n$ with $|\mu|(K) = 0$ for all $\mu \in X^\perp$, every
$\varphi \in C(K, \mathbb{C})$ and $\varepsilon > 0$ admit $g \in X$ with $g|_K = \varphi$ and
$\|g\| \le (1 + \varepsilon)\|\varphi\|$. -/
theorem exists_mem_of_isAnnihilatorNullSet {n : ℕ}
    {X : Submodule ℂ C(Fin n → Circle, ℂ)} (hX : IsClosed (X : Set C(Fin n → Circle, ℂ)))
    {K : Set (Fin n → Circle)} (hK : IsCompact K)
    (hnull : IsAnnihilatorNullSet (X : Set C(Fin n → Circle, ℂ)) K)
    (φ : C(K, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ g ∈ X, g.restrict K = φ ∧ ‖g‖ ≤ (1 + ε) * ‖φ‖ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact exists_mem_of_isAnnihilatorNullSet_aux hX hK hnull φ hε

/-- Every compact annihilator-null set $K \subseteq \mathbb{T}^n$ for a norm-closed subspace
$X \subseteq C(\mathbb{T}^n, \mathbb{C})$ is an interpolation set for $X$. -/
theorem isInterpolationSet_of_isAnnihilatorNullSet {n : ℕ}
    {X : Submodule ℂ C(Fin n → Circle, ℂ)} (hX : IsClosed (X : Set C(Fin n → Circle, ℂ)))
    {K : Set (Fin n → Circle)} (hK : IsCompact K)
    (hnull : IsAnnihilatorNullSet (X : Set C(Fin n → Circle, ℂ)) K) :
    IsInterpolationSet (X : Set C(Fin n → Circle, ℂ)) K := fun φ ↦ by
  obtain ⟨g, hg, hres, -⟩ := exists_mem_of_isAnnihilatorNullSet hX hK hnull φ zero_lt_one
  exact ⟨g, hg, hres⟩

private lemma exists_continuous_norm_le_one_l1_approx {n : ℕ}
    (ρ : Measure (Fin n → Circle)) [IsFiniteMeasure ρ] {u : (Fin n → Circle) → ℂ}
    (hu : AEStronglyMeasurable u ρ) (hu1 : ∀ᵐ x ∂ρ, ‖u x‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ F : C(Fin n → Circle, ℂ), (∀ x, ‖F x‖ ≤ 1) ∧ ∫ x, ‖F x - star (u x)‖ ∂ρ < η := by
  have hu_int : Integrable (fun x ↦ star (u x)) ρ :=
    Integrable.of_bound (continuous_star.comp_aestronglyMeasurable hu) 1
      (hu1.mono fun x hx ↦ by simp [hx])
  set uLp : Lp ℂ 1 ρ := hu_int.toL1 (fun x ↦ star (u x))
  obtain ⟨_, ⟨F₀, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp
    ((ContinuousMap.toLp_denseRange (E := ℂ) (α := Fin n → Circle)
      (p := 1) (μ := ρ) (𝕜 := ℂ) ENNReal.one_ne_top).closure_range ▸ Set.mem_univ uLp)
    (η / 2) (half_pos hη)
  have hF₀_int : ∫ x, ‖F₀ x - star (u x)‖ ∂ρ < η / 2 := by
    rw [dist_comm, dist_eq_norm, L1.norm_eq_integral_norm] at hy_dist
    refine (integral_congr_ae ?_).symm.trans_lt hy_dist
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 ρ ℂ F₀) uLp,
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) ρ F₀, hu_int.coeFn_toL1]
      with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  let F : C(Fin n → Circle, ℂ) :=
    ⟨fun x ↦ clipUnitDisc (F₀ x), continuous_clipUnitDisc.comp F₀.continuous⟩
  refine ⟨F, fun x ↦ norm_clipUnitDisc_le_one (F₀ x), ?_⟩
  calc ∫ x, ‖F x - star (u x)‖ ∂ρ
      ≤ ∫ x, 2 * ‖F₀ x - star (u x)‖ ∂ρ :=
        integral_mono_ae ((F.integrable ρ).sub hu_int).norm
          (((F₀.integrable ρ).sub hu_int).norm.const_mul 2)
          (hu1.mono fun x hx ↦ norm_clipUnitDisc_sub_le (by simpa using hx))
    _ = 2 * ∫ x, ‖F₀ x - star (u x)‖ ∂ρ := integral_const_mul _ _
    _ < η := by linarith

private lemma variation_real_le_mul_compl_of_lift {n : ℕ} {K : Set (Fin n → Circle)}
    [CompactSpace K] (hK : IsCompact K) {M : ℝ} (hM_pos : 0 < M)
    (hlift : ∀ φ : C(K, ℂ), ∃ g ∈ polydiscBoundaryAlg n, g.restrict K = φ ∧ ‖g‖ ≤ M * ‖φ‖)
    (ν : ComplexMeasure (Fin n → Circle))
    (hν : IsAnnihilatingMeasure (polydiscBoundaryAlg n : Set _) ν) :
    ν.variation.real K ≤ M * ν.variation.real Kᶜ := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set u := VectorMeasure.scalarRNDeriv ν ν.variation
  have hu_int : Integrable u ν.variation := VectorMeasure.integrable_scalarRNDeriv ν ν.variation
  have hu_ae : ∀ᵐ ζ ∂ν.variation, ‖u ζ‖ = 1 :=
    VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one ν
  have hdens : ν.variation.withDensityᵥ u = ν :=
    VectorMeasure.withDensityᵥ_scalarRNDeriv ν ν.variation Measure.AbsolutelyContinuous.rfl
  obtain ⟨F, hF1, hFη⟩ := exists_continuous_norm_le_one_l1_approx (ν.variation.restrict K)
    hu_int.aestronglyMeasurable.restrict (ae_restrict_of_ae hu_ae) hη
  obtain ⟨g, hg_mem, hg_res, hg_norm0⟩ := hlift (F.restrict K)
  have hg_norm : ‖g‖ ≤ M := hg_norm0.trans
    (mul_le_of_le_one_right hM_pos.le ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ hF1 x.1))
  have hint_gu : Integrable (fun ζ ↦ g ζ * u ζ) ν.variation :=
    hu_int.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  have hzero : (∫ ζ in K, g ζ * u ζ ∂ν.variation) + (∫ ζ in Kᶜ, g ζ * u ζ ∂ν.variation) = 0 := by
    rw [integral_add_compl hK.isClosed.measurableSet hint_gu,
      ← VectorMeasure.integral_mul_withDensityᵥ hu_int, hdens]
    exact hν g hg_mem
  have hK_eq_F : ∫ ζ in K, g ζ * u ζ ∂ν.variation = ∫ ζ in K, F ζ * u ζ ∂ν.variation :=
    setIntegral_congr_fun hK.isClosed.measurableSet fun ζ hζ ↦ by
      have hx := DFunLike.congr_fun hg_res ⟨ζ, hζ⟩
      simp only [ContinuousMap.restrict_apply] at hx; rw [hx]
  have hcompl_bound : ‖∫ ζ in K, F ζ * u ζ ∂ν.variation‖ ≤ M * ν.variation.real Kᶜ := by
    rw [← hK_eq_F, eq_neg_of_add_eq_zero_left hzero, norm_neg]
    calc ‖∫ ζ in Kᶜ, g ζ * u ζ ∂ν.variation‖
        ≤ ∫ ζ in Kᶜ, ‖g ζ * u ζ‖ ∂ν.variation := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Kᶜ, M ∂ν.variation :=
          integral_mono_ae hint_gu.integrableOn.norm
            (integrableOn_const (hs := measure_ne_top _ _))
            ((ae_restrict_of_ae hu_ae).mono fun ζ hζ ↦ by
              dsimp only; rw [norm_mul, hζ, mul_one]; exact (g.norm_coe_le_norm ζ).trans hg_norm)
      _ = M * ν.variation.real Kᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hK_mass : (ν.variation.real K : ℂ) = ∫ ζ in K, star (u ζ) * u ζ ∂ν.variation := by
    have hae1 : (fun ζ ↦ star (u ζ) * u ζ) =ᵐ[ν.variation.restrict K] fun _ ↦ (1 : ℂ) :=
      (ae_restrict_of_ae hu_ae).mono fun ζ hζ ↦ by
        dsimp only; rw [Complex.star_def, Complex.conj_mul', hζ]; norm_num
    rw [integral_congr_ae hae1, setIntegral_const, Complex.real_smul, mul_one]
  have hint_Fu : IntegrableOn (fun ζ ↦ F ζ * u ζ) K ν.variation :=
    (hu_int.bdd_mul F.continuous.aestronglyMeasurable (ae_of_all _ hF1)).integrableOn
  have hint_uu : IntegrableOn (fun ζ ↦ star (u ζ) * u ζ) K ν.variation :=
    (Integrable.of_bound ((continuous_star.comp_aestronglyMeasurable
      hu_int.aestronglyMeasurable).mul hu_int.aestronglyMeasurable) 1
      (hu_ae.mono fun ζ hζ ↦ by simp [hζ])).integrableOn
  have hdiff_lt : ‖∫ ζ in K, F ζ * u ζ ∂ν.variation - (ν.variation.real K : ℂ)‖ < η := by
    rw [hK_mass, ← integral_sub hint_Fu hint_uu]
    refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono_ae (hint_Fu.sub hint_uu).norm
      ((F.integrable _).sub (Integrable.of_bound (continuous_star.comp_aestronglyMeasurable
        hu_int.aestronglyMeasurable.restrict) 1
        ((ae_restrict_of_ae hu_ae).mono fun ζ hζ ↦ by simp [hζ]))).norm
      ((ae_restrict_of_ae hu_ae).mono fun ζ hζ ↦ ?_)).trans_lt hFη)
    dsimp only [Pi.sub_apply]; rw [← sub_mul, norm_mul, hζ, mul_one]
  have htri : ν.variation.real K - ‖∫ ζ in K, F ζ * u ζ ∂ν.variation‖ ≤
      ‖∫ ζ in K, F ζ * u ζ ∂ν.variation - (ν.variation.real K : ℂ)‖ := by
    have h := norm_sub_norm_le (ν.variation.real K : ℂ) (∫ ζ in K, F ζ * u ζ ∂ν.variation)
    rwa [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_sub_rev] at h
  linarith

private lemma step_sum_bounds {L : ℕ} (hL : 0 < L) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let S := ∑ k ∈ Finset.range L,
      if (((k : ℝ) + 1) / (L : ℝ)) ≤ y then (1 : ℝ) / (L : ℝ) else 0
    y - 1 / (L : ℝ) ≤ S ∧ S ≤ y := by
  intro S
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set j := Nat.floor (y * (L : ℝ))
  have hj_le : j ≤ L := Nat.floor_le_of_le (by nlinarith)
  have hfilter : (Finset.range L).filter (fun k : ℕ ↦ (((k : ℝ) + 1) / (L : ℝ)) ≤ y) =
      Finset.range j := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hk_le⟩ ↦ Nat.lt_of_succ_le (Nat.le_floor (by
        push_cast; exact (div_le_iff₀ hL_pos).mp hk_le)),
      fun hkj ↦ ⟨lt_of_lt_of_le hkj hj_le, (div_le_iff₀ hL_pos).mpr ?_⟩⟩
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkj
    push_cast at hk1; exact hk1.trans (Nat.floor_le (mul_nonneg hy0 hL_pos.le))
  have hS_eq : S = (j : ℝ) / (L : ℝ) := by
    dsimp [S]; rw [← Finset.sum_filter, hfilter, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one_div]
  rw [hS_eq]; refine ⟨?_, (div_le_iff₀ hL_pos).mpr (Nat.floor_le (mul_nonneg hy0 hL_pos.le))⟩
  rw [le_div_iff₀ hL_pos, sub_mul, div_mul_cancel₀ 1 hL_pos.ne']
  exact (Nat.sub_one_lt_floor (y * (L : ℝ))).le

private abbrev polytorusLp (n : ℕ) (ζ : Fin n → Circle) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (polytorusCoe n ζ)

private lemma exists_polytorus_besicovitch_point {n : ℕ} {K : Set (Fin n → Circle)}
    (hK : IsCompact K) (μ : ComplexMeasure (Fin n → Circle)) (hK_ne_zero : μ.variation K ≠ 0)
    {M : ℝ} (hM_pos : 0 < M) :
    ∃ p ∈ K, ∃ r₀ : ℝ, 0 < r₀ ∧
      0 < (μ.variation.restrict K).real {ζ | dist (polytorusLp n ζ) (polytorusLp n p) ≤ r₀ / 2} ∧
      ∀ r ∈ Icc 0 r₀,
        (μ.variation.restrict Kᶜ).real {ζ | dist (polytorusLp n ζ) (polytorusLp n p) ≤ r} ≤
          (1 / (4 * M)) *
            (μ.variation.restrict K).real {ζ | dist (polytorusLp n ζ) (polytorusLp n p) ≤ r} := by
  let E₂ := EuclideanSpace ℂ (Fin n)
  have : FiniteDimensional ℝ E₂ := Module.Finite.trans ℂ E₂
  have hι_cont : Continuous (polytorusLp n) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_polytorusCoe n)
  have hι_inj : Function.Injective (polytorusLp n) :=
    (WithLp.toLp_injective 2).comp (polytorusCoe_injective n)
  have hι_emb : MeasurableEmbedding (polytorusLp n) :=
    (hι_cont.isClosedEmbedding hι_inj).measurableEmbedding
  set ρ : Measure (Fin n → Circle) := μ.variation.restrict K
  set σ : Measure (Fin n → Circle) := μ.variation.restrict Kᶜ
  set ρ' : Measure E₂ := Measure.map (polytorusLp n) ρ
  set σ' : Measure E₂ := Measure.map (polytorusLp n) σ
  have hσ'_S : σ' (polytorusLp n '' K) = 0 := by
    rw [hι_emb.map_apply, hι_inj.preimage_image, Measure.restrict_apply hK.isClosed.measurableSet]
    simp
  have hρ'_Sc : ρ' (polytorusLp n '' K)ᶜ = 0 := by
    rw [hι_emb.map_apply,
      show polytorusLp n ⁻¹' (polytorusLp n '' K)ᶜ = Kᶜ by
        rw [preimage_compl, hι_inj.preimage_image],
      Measure.restrict_apply hK.isClosed.isOpen_compl.measurableSet, compl_inter_self,
      measure_empty]
  have hmut : σ' ⟂ₘ ρ' :=
    ⟨polytorusLp n '' K, (hK.image hι_cont).isClosed.measurableSet, hσ'_S, hρ'_Sc⟩
  have hrn0 : σ'.rnDeriv ρ' =ᵐ[ρ'] 0 := Measure.MutuallySingular.rnDeriv_ae_eq_zero hmut
  have hbes := Besicovitch.ae_tendsto_rnDeriv σ' ρ'
  have hsupp_ae : ∀ᵐ x ∂ρ', x ∈ ρ'.support := Measure.measure_compl_support
  have hmemK_ae : ∀ᵐ x ∂ρ', x ∈ polytorusLp n '' K := hρ'_Sc
  have hρ'_univ_ne : ρ' Set.univ ≠ 0 := by
    rw [hι_emb.map_apply, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK_ne_zero
  have : NeZero ρ' := ⟨fun h0 ↦ hρ'_univ_ne (by simp [h0])⟩
  obtain ⟨x₀, ⟨⟨p, hpK, rfl⟩, hxsupp⟩, hxrn, hxtend⟩ :=
    ((hmemK_ae.and hsupp_ae).and (hrn0.and hbes)).exists
  rw [Pi.zero_apply] at hxrn; rw [hxrn] at hxtend
  let B_p (r : ℝ) : Set (Fin n → Circle) := {ζ | dist (polytorusLp n ζ) (polytorusLp n p) ≤ r}
  have hρ_pos : ∀ r : ℝ, 0 < r → 0 < ρ (B_p r) := fun r hr ↦ by
    rw [← show ρ' (closedBall (polytorusLp n p) r) = ρ (B_p r) by rw [hι_emb.map_apply]; rfl]
    exact ((Measure.mem_support_iff_forall (polytorusLp n p)).mp hxsupp (ball (polytorusLp n p) r)
      (ball_mem_nhds _ hr)).trans_le (measure_mono ball_subset_closedBall)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hxtend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (4 * M)))))
  refine ⟨p, hpK, δ / 2, half_pos hδ_pos,
    ENNReal.toReal_pos (hρ_pos (δ / 2 / 2) (by positivity)).ne' (measure_ne_top ρ _),
    fun r ⟨hr0, hrδ⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hBp0 : B_p 0 = {p} := by ext ζ; simp [B_p, dist_le_zero, hι_inj.eq_iff]
    have hσ0 : σ.real (B_p 0) = 0 := by
      rw [hBp0, measureReal_def, Measure.restrict_apply (measurableSet_singleton p),
        show ({p} ∩ Kᶜ : Set (Fin n → Circle)) = ∅ by ext x; simp [hpK],
        measure_empty, ENNReal.toReal_zero]
    rw [hσ0]; exact mul_nonneg (by positivity) measureReal_nonneg
  · have hlt : σ' (closedBall (polytorusLp n p) r) / ρ' (closedBall (polytorusLp n p) r) <
        ENNReal.ofReal (1 / (4 * M)) :=
      hδ_ball ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]; linarith, hr_pos⟩
    dsimp only [σ', ρ'] at hlt; rw [hι_emb.map_apply, hι_emb.map_apply] at hlt
    have hρ_top : ρ (B_p r) ≠ ⊤ := measure_ne_top ρ _
    have hmul_lt := (ENNReal.div_lt_iff (Or.inl (hρ_pos r hr_pos).ne') (Or.inl hρ_top)).mp hlt
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hρ_top) hmul_lt.le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal

private lemma gaussian_shell_decay_step {n : ℕ} {p : Fin n → Circle}
    (ρ σ : Measure (Fin n → Circle)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    {M r₀ : ℝ} (hM_pos : 0 < M) (hr₀_pos : 0 < r₀)
    (hratio : ∀ r ∈ Icc 0 r₀,
      σ.real {ζ | dist (polytorusLp n ζ) (polytorusLp n p) ≤ r} ≤
        (1 / (4 * M)) * ρ.real {ζ | dist (polytorusLp n ζ) (polytorusLp n p) ≤ r})
    {m : ℕ} (hm : 1 ≤ m)
    (hdom_m : ∫ ζ, Real.exp (-(m : ℝ) / 2 * dist (polytorusLp n ζ) (polytorusLp n p) ^ 2) ∂ρ ≤
      M * ∫ ζ, Real.exp (-(m : ℝ) / 2 * dist (polytorusLp n ζ) (polytorusLp n p) ^ 2) ∂σ) :
    (3 / 4 : ℝ) * ρ.real {ζ | dist (polytorusLp n ζ) (polytorusLp n p) ≤ r₀ / 2} ≤
      2 * M * Real.exp (-3 * (m : ℝ) * r₀ ^ 2 / 8) * σ.real Set.univ := by
  have hι_cont : Continuous (polytorusLp n) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_polytorusCoe n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hneg2m : -(2 / (m : ℝ)) < 0 := neg_neg_of_pos (div_pos zero_lt_two hm_pos)
  let w_m (ζ : Fin n → Circle) : ℝ :=
    Real.exp (-(m : ℝ) / 2 * dist (polytorusLp n ζ) (polytorusLp n p) ^ 2)
  have hw_cont : Continuous w_m :=
    Real.continuous_exp.comp (continuous_const.mul ((hι_cont.dist continuous_const).pow 2))
  have hw_nonneg : ∀ ζ, 0 ≤ w_m ζ := fun _ ↦ Real.exp_nonneg _
  have hw_le1 : ∀ ζ, w_m ζ ≤ 1 := fun _ ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  set c : ℝ := Real.exp (-(m : ℝ) * r₀ ^ 2 / 2)
  have hc_pos : 0 < c := Real.exp_pos _
  set L : ℕ := Nat.ceil (Real.exp ((m : ℝ) * r₀ ^ 2 / 2)) + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have hinvL_le_c : 1 / (L : ℝ) ≤ c := by
    have hL_ge : Real.exp ((m : ℝ) * r₀ ^ 2 / 2) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hL_pos)]
    calc (1 : ℝ) = c * Real.exp ((m : ℝ) * r₀ ^ 2 / 2) := by
          dsimp [c]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero.symm
      _ ≤ c * (L : ℝ) := mul_le_mul_of_nonneg_left hL_ge hc_pos.le
  let Ψ (ζ : Fin n → Circle) : ℝ := max (w_m ζ - c) 0
  let E_set (k : ℕ) : Set (Fin n → Circle) := {ζ | c + (((k : ℝ) + 1) / (L : ℝ)) ≤ w_m ζ}
  have hE_meas : ∀ k, MeasurableSet (E_set k) := fun _ ↦
    (isClosed_le continuous_const hw_cont).measurableSet
  have hE_ind : ∀ (k : ℕ) ζ,
      (if (((k : ℝ) + 1) / (L : ℝ)) ≤ Ψ ζ then (1 : ℝ) / (L : ℝ) else 0) =
        (E_set k).indicator (fun _ ↦ (1 : ℝ) / (L : ℝ)) ζ := fun k ζ ↦ by
    have hk_pos : 0 < ((k : ℝ) + 1) / (L : ℝ) := by positivity
    have hiff : (((k : ℝ) + 1) / (L : ℝ)) ≤ Ψ ζ ↔ ζ ∈ E_set k := by
      simp only [Ψ, E_set, mem_ofPred_eq, le_max_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
        fun h ↦ Or.inl (by linarith)⟩
    by_cases hmem : ζ ∈ E_set k
    · rw [indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hmem)).elim]
    · rw [indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ (hmem (hiff.mp h)).elim]
  have hE_ratio : ∀ k ∈ Finset.range L, σ.real (E_set k) ≤ (1 / (4 * M)) * ρ.real (E_set k) := by
    intro k _
    set a_k : ℝ := c + (((k : ℝ) + 1) / (L : ℝ))
    by_cases ha1 : 1 < a_k
    · have hE_empty : E_set k = ∅ := by
        ext ζ; simp only [E_set, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        exact (hw_le1 ζ).trans_lt ha1
      rw [hE_empty, measureReal_empty]; exact mul_nonneg (by positivity) measureReal_nonneg
    · push Not at ha1
      have hc_lt_a : c < a_k := by
        have : 0 < ((k : ℝ) + 1) / (L : ℝ) := by positivity
        dsimp [a_k]; linarith
      have ha_pos : 0 < a_k := hc_pos.trans hc_lt_a
      let r_k : ℝ := Real.sqrt (-(2 / (m : ℝ)) * Real.log a_k)
      have hrad_nonneg : 0 ≤ -(2 / (m : ℝ)) * Real.log a_k :=
        mul_nonneg_of_nonpos_of_nonpos hneg2m.le (Real.log_nonpos ha_pos.le ha1)
      have hr_k_le : r_k ≤ r₀ := by
        have h1 : -(2 / (m : ℝ)) * Real.log c = r₀ ^ 2 := by
          dsimp [c]; rw [Real.log_exp]; field_simp [hm_pos.ne']
        have h2 := mul_lt_mul_of_neg_left (Real.log_lt_log hc_pos hc_lt_a) hneg2m
        exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq hr₀_pos.le)
      have hE_eq_B : E_set k = {ζ | dist (polytorusLp n ζ) (polytorusLp n p) ≤ r_k} := by
        ext ζ; change a_k ≤ w_m ζ ↔ _
        rw [show a_k = Real.exp (Real.log a_k) from (Real.exp_log ha_pos).symm, Real.exp_le_exp]
        have hiff1 : Real.log a_k ≤ -(m : ℝ) / 2 * dist (polytorusLp n ζ) (polytorusLp n p) ^ 2 ↔
            dist (polytorusLp n ζ) (polytorusLp n p) ^ 2 ≤ -(2 / (m : ℝ)) * Real.log a_k := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have := mul_le_mul_of_nonpos_left h hneg2m.le
            have hs : -(2 / (m : ℝ)) *
                (-(m : ℝ) / 2 * dist (polytorusLp n ζ) (polytorusLp n p) ^ 2) =
                dist (polytorusLp n ζ) (polytorusLp n p) ^ 2 := by field_simp [hm_pos.ne']
            linarith
          · have := mul_le_mul_of_nonpos_left h (show -(m : ℝ) / 2 ≤ 0 by linarith)
            have hs : -(m : ℝ) / 2 * (-(2 / (m : ℝ)) * Real.log a_k) = Real.log a_k := by
              field_simp [hm_pos.ne']
            linarith
        rw [hiff1, ← Real.sq_sqrt hrad_nonneg]; exact sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)
      rw [hE_eq_B]; exact hratio r_k ⟨Real.sqrt_nonneg _, hr_k_le⟩
  let S_fun (ζ : Fin n → Circle) : ℝ :=
    ∑ k ∈ Finset.range L, (E_set k).indicator (fun _ ↦ (1 : ℝ) / (L : ℝ)) ζ
  have hS_int : ∀ ν : Measure (Fin n → Circle), [IsFiniteMeasure ν] →
      Integrable S_fun ν ∧
        ∫ ζ, S_fun ζ ∂ν = ∑ k ∈ Finset.range L, (1 / (L : ℝ)) * ν.real (E_set k) := by
    intro ν _
    have hint_k : ∀ k ∈ Finset.range L,
        Integrable ((E_set k).indicator (fun _ ↦ (1 : ℝ) / (L : ℝ))) ν := fun k _ ↦
      (integrable_const _).indicator (hE_meas k)
    refine ⟨integrable_finsetSum _ hint_k, (integral_finsetSum _ hint_k).trans ?_⟩
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_indicator_const _ (hE_meas k), smul_eq_mul, mul_comm]
  have hσ_upper : ∫ ζ, w_m ζ ∂σ ≤ (1 / (4 * M)) * ∫ ζ, w_m ζ ∂ρ + 2 * c * σ.real Set.univ := by
    have hΨ_0 : ∀ ζ, 0 ≤ Ψ ζ := fun _ ↦ le_max_right _ _
    have hΨ_1 : ∀ ζ, Ψ ζ ≤ 1 := fun ζ ↦ max_le (by linarith [hw_le1 ζ]) zero_le_one
    have hpw : ∀ ζ, w_m ζ ≤ S_fun ζ + (1 / (L : ℝ) + c) := fun ζ ↦ by
      have hb := (step_sum_bounds hL_pos (hΨ_0 ζ) (hΨ_1 ζ)).1
      rw [Finset.sum_congr rfl fun k _ ↦ hE_ind k ζ] at hb
      linarith [show w_m ζ - c ≤ Ψ ζ from le_max_left _ _]
    have hpw_ρ : ∀ ζ, S_fun ζ ≤ w_m ζ := fun ζ ↦ by
      have hb := (step_sum_bounds hL_pos (hΨ_0 ζ) (hΨ_1 ζ)).2
      rw [Finset.sum_congr rfl fun k _ ↦ hE_ind k ζ] at hb
      exact hb.trans (max_le (by linarith) (hw_nonneg ζ))
    calc ∫ ζ, w_m ζ ∂σ
        ≤ ∫ ζ, S_fun ζ + (1 / (L : ℝ) + c) ∂σ :=
          integral_mono (ContinuousMap.integrable ⟨w_m, hw_cont⟩ σ)
            ((hS_int σ).1.add (integrable_const _)) hpw
      _ = (∑ k ∈ Finset.range L, (1 / (L : ℝ)) * σ.real (E_set k)) +
            (1 / (L : ℝ) + c) * σ.real Set.univ := by
          rw [integral_add (hS_int σ).1 (integrable_const _), (hS_int σ).2, integral_const,
            smul_eq_mul, mul_comm]
      _ ≤ (∑ k ∈ Finset.range L, (1 / (L : ℝ)) * ((1 / (4 * M)) * ρ.real (E_set k))) +
            2 * c * σ.real Set.univ :=
          add_le_add (Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hE_ratio k hk) (by positivity))
            (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)
      _ = (1 / (4 * M)) * (∫ ζ, S_fun ζ ∂ρ) + 2 * c * σ.real Set.univ := by
          rw [(hS_int ρ).2, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 / (4 * M)) * (∫ ζ, w_m ζ ∂ρ) + 2 * c * σ.real Set.univ :=
          add_le_add_left (mul_le_mul_of_nonneg_left
            (integral_mono (hS_int ρ).1 (ContinuousMap.integrable ⟨w_m, hw_cont⟩ ρ) hpw_ρ)
            (by positivity)) _
  have hρ_34 : (3 / 4 : ℝ) * ∫ ζ, w_m ζ ∂ρ ≤ 2 * M * c * σ.real Set.univ := by
    have hmulM : M * ((1 / (4 * M)) * ∫ ζ, w_m ζ ∂ρ + 2 * c * σ.real Set.univ) =
        (1 / 4 : ℝ) * ∫ ζ, w_m ζ ∂ρ + 2 * M * c * σ.real Set.univ := by field_simp [hM_pos.ne']
    linarith [hdom_m.trans (mul_le_mul_of_nonneg_left hσ_upper hM_pos.le)]
  let B_half : Set (Fin n → Circle) := {ζ | dist (polytorusLp n ζ) (polytorusLp n p) ≤ r₀ / 2}
  have hlower : Real.exp (-(m : ℝ) * r₀ ^ 2 / 8) * ρ.real B_half ≤ ∫ ζ, w_m ζ ∂ρ := by
    have hB_meas : MeasurableSet B_half :=
      (isClosed_le (hι_cont.dist continuous_const) continuous_const).measurableSet
    calc Real.exp (-(m : ℝ) * r₀ ^ 2 / 8) * ρ.real B_half
        = ∫ _ in B_half, Real.exp (-(m : ℝ) * r₀ ^ 2 / 8) ∂ρ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ζ in B_half, w_m ζ ∂ρ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            (ContinuousMap.integrable ⟨w_m, hw_cont⟩ ρ).integrableOn hB_meas fun ζ hζ ↦
              Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ dist_nonneg hζ 2])
      _ ≤ ∫ ζ, w_m ζ ∂ρ :=
          setIntegral_le_integral (ContinuousMap.integrable ⟨w_m, hw_cont⟩ ρ)
            (ae_of_all _ hw_nonneg)
  have hmul_exp := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hlower (by norm_num : (0 : ℝ) ≤ 3 / 4)).trans hρ_34)
    (Real.exp_pos ((m : ℝ) * r₀ ^ 2 / 8)).le
  have h1 : Real.exp ((m : ℝ) * r₀ ^ 2 / 8) *
      ((3 / 4 : ℝ) * (Real.exp (-(m : ℝ) * r₀ ^ 2 / 8) * ρ.real B_half)) =
      (3 / 4 : ℝ) * ρ.real B_half := by
    calc _ = (3 / 4 : ℝ) * ((Real.exp ((m : ℝ) * r₀ ^ 2 / 8) *
          Real.exp (-(m : ℝ) * r₀ ^ 2 / 8)) * ρ.real B_half) := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]
  have h2 : Real.exp ((m : ℝ) * r₀ ^ 2 / 8) * (2 * M * c * σ.real Set.univ) =
      2 * M * Real.exp (-3 * (m : ℝ) * r₀ ^ 2 / 8) * σ.real Set.univ := by
    dsimp [c]
    calc _ = 2 * M * (Real.exp ((m : ℝ) * r₀ ^ 2 / 8) *
          Real.exp (-(m : ℝ) * r₀ ^ 2 / 2)) * σ.real Set.univ := by ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring
  linarith

/-- **Rudin's interpolation--annihilator duality on the polytorus**: a compact subset
$K \subseteq \mathbb{T}^n$ is an interpolation set for $A(\mathbb{T}^n)$ if and only if
$|\mu|(K) = 0$ for every annihilating measure $\mu \in A(\mathbb{T}^n)^\perp$. -/
theorem isInterpolationSet_polydiscBoundaryAlg_iff_isAnnihilatorNullSet {n : ℕ}
    {K : Set (Fin n → Circle)} (hK : IsCompact K) :
    IsInterpolationSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K ↔
      IsAnnihilatorNullSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K := by
  refine ⟨fun hint μ hμ ↦ ?_, fun hnull ↦
    isInterpolationSet_of_isAnnihilatorNullSet (X := (polydiscBoundaryAlg n).toSubmodule)
      (isClosed_polydiscBoundaryAlg n) hK hnull⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A_sub : Submodule ℂ C(Fin n → Circle, ℂ) := (polydiscBoundaryAlg n).toSubmodule
  have : CompleteSpace A_sub := (isClosed_polydiscBoundaryAlg n).completeSpace_coe
  let resA : A_sub →L[ℂ] C(K, ℂ) := (restrictCLM n K).comp A_sub.subtypeL
  have hsurj : Function.Surjective resA := fun φ ↦
    let ⟨g, hg, hgres⟩ := hint φ; ⟨⟨g, hg⟩, hgres⟩
  obtain ⟨C₀, _, hC₀⟩ := resA.exists_preimage_norm_le hsurj
  let M : ℝ := max C₀ 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right C₀ 1)
  have hlift : ∀ φ : C(K, ℂ), ∃ g ∈ polydiscBoundaryAlg n, g.restrict K = φ ∧ ‖g‖ ≤ M * ‖φ‖ :=
    fun φ ↦ by
      obtain ⟨g, hg_res, hg_norm⟩ := hC₀ φ
      exact ⟨g.1, g.2, hg_res,
        hg_norm.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (norm_nonneg φ))⟩
  by_contra hK_ne_zero
  obtain ⟨p, _, r₀, hr₀_pos, hBp_half_pos, hratio⟩ :=
    exists_polytorus_besicovitch_point hK μ hK_ne_zero hM_pos
  set ρ : Measure (Fin n → Circle) := μ.variation.restrict K
  set σ : Measure (Fin n → Circle) := μ.variation.restrict Kᶜ
  have hmain_decay : ∀ m : ℕ, 1 ≤ m →
      (3 / 4 : ℝ) * ρ.real {ζ | dist (polytorusLp n ζ) (polytorusLp n p) ≤ r₀ / 2} ≤
        2 * M * Real.exp (-3 * (m : ℝ) * r₀ ^ 2 / 8) * σ.real Set.univ := by
    intro m hm
    let hm_fun : C(Fin n → Circle, ℂ) := polydiscGaussianPeak p ^ m
    have hhm_mem : hm_fun ∈ polydiscBoundaryAlg n :=
      (polydiscBoundaryAlg n).pow_mem (polydiscGaussianPeak_mem_polydiscBoundaryAlg p) m
    have hhm_int : μ.Integrable hm_fun := hm_fun.integrable μ.variation
    let ν_m := μ.withDensity hm_fun (ContinuousLinearMap.mul ℝ ℂ)
    have hν_m_ann : IsAnnihilatingMeasure (polydiscBoundaryAlg n : Set _) ν_m := by
      rw [isAnnihilatingMeasure_iff]; intro g hg
      rw [VectorMeasure.integral_withDensity_mul hhm_int]
      simpa only [ContinuousMap.mul_apply] using
        hμ (g * hm_fun) ((polydiscBoundaryAlg n).mul_mem hg hhm_mem)
    have hvar_eval : ∀ (s : Set (Fin n → Circle)), MeasurableSet s →
        ν_m.variation.real s = ∫ ζ in s,
          Real.exp (-(m : ℝ) / 2 * dist (polytorusLp n ζ) (polytorusLp n p) ^ 2)
            ∂μ.variation := fun s hs ↦ by
      rw [VectorMeasure.variation_withDensity_mul hhm_int, measureReal_def,
        withDensity_apply _ hs, ← ofReal_integral_norm_eq_lintegral_eNorm
          (hm_fun.integrable μ.variation).integrableOn,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine setIntegral_congr_fun hs fun ζ _ ↦ ?_
      change ‖polydiscGaussianPeak p ζ ^ m‖ = _
      rw [norm_pow, norm_polydiscGaussianPeak_apply, ← Real.exp_nat_mul,
        show ∑ j : Fin n, ‖(ζ j : ℂ) - (p j : ℂ)‖ ^ 2 =
            dist (polytorusLp n ζ) (polytorusLp n p) ^ 2 by
          rw [PiLp.dist_sq_eq_of_L2]; simp only [dist_eq_norm]; rfl]
      congr 1; ring
    have hdom_m := variation_real_le_mul_compl_of_lift hK hM_pos hlift ν_m hν_m_ann
    rw [hvar_eval K hK.isClosed.measurableSet,
      hvar_eval Kᶜ hK.isClosed.isOpen_compl.measurableSet] at hdom_m
    exact gaussian_shell_decay_step ρ σ hM_pos hr₀_pos hratio hm hdom_m
  have htend_rhs : Tendsto
      (fun m : ℕ ↦ 2 * M * Real.exp (-3 * (m : ℝ) * r₀ ^ 2 / 8) * σ.real Set.univ)
      atTop (𝓝 0) := by
    have hneg : -3 * r₀ ^ 2 / 8 < 0 := by nlinarith [sq_pos_of_pos hr₀_pos]
    have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp ((-3 * r₀ ^ 2 / 8) * (m : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hneg)
    have hcongr : (fun m : ℕ ↦ 2 * M * Real.exp (-3 * (m : ℝ) * r₀ ^ 2 / 8) * σ.real Set.univ) =
        fun m : ℕ ↦ (2 * M * σ.real Set.univ) * Real.exp ((-3 * r₀ ^ 2 / 8) * (m : ℝ)) := by
      ext m; ring_nf
    rw [hcongr]; simpa using hexp0.const_mul (2 * M * σ.real Set.univ)
  have hle_zero := ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨1, hmain_decay⟩)
  linarith

/-! ### Singleton Base Case and One-Dimensional Sharpness Witness -/

/-- Every singleton $\{p\} \subseteq \mathbb{T}^n$ is an interpolation set for $A(\mathbb{T}^n)$. -/
theorem isInterpolationSet_polydiscBoundaryAlg_singleton {n : ℕ} (p : Fin n → Circle) :
    IsInterpolationSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) {p} := fun φ ↦ by
  refine ⟨algebraMap ℂ C(Fin n → Circle, ℂ) (φ ⟨p, mem_singleton p⟩),
    (polydiscBoundaryAlg n).algebraMap_mem _, ?_⟩
  ext x
  obtain rfl : x = ⟨p, mem_singleton p⟩ := Subtype.ext x.2
  simp [Algebra.algebraMap_eq_smul_one]

/-- The full circle $\mathbb{T}^1$ is not an interpolation set for $A(\mathbb{T}^1)$, witnessing
that compactness alone does not suffice without the annihilator-null condition. -/
theorem not_isInterpolationSet_polydiscBoundaryAlg_univ_one :
    ¬ IsInterpolationSet (polydiscBoundaryAlg 1 : Set C(Fin 1 → Circle, ℂ)) Set.univ := by
  intro hint
  let ψ : C(Fin 1 → Circle, ℂ) := polytorusMonomial (fun _ : Fin 1 ↦ (-1 : ℤ))
  obtain ⟨_, ⟨f, rfl⟩, hgres⟩ := hint (ψ.restrict Set.univ)
  have hfg : polydiscToBoundary 1 f = ψ := by
    ext ζ; exact DFunLike.congr_fun hgres ⟨ζ, mem_univ ζ⟩
  let w := DomainAlg.coord (isBounded_ball (x := (0 : Fin 1 → ℂ)) (r := 1)) 0
  have hbdry : polydiscToBoundary 1 (w * f) = polydiscToBoundary 1 1 := by
    ext ζ
    rw [map_mul, map_one, ContinuousMap.mul_apply, ContinuousMap.one_apply, hfg]
    simp only [polydiscToBoundary_apply, ψ, polytorusMonomial_apply, Fin.prod_univ_one,
      Fin.isValue, zpow_neg, zpow_one]
    exact mul_inv_cancel₀ (Circle.coe_ne_zero (ζ 0))
  have hwf : w * f = 1 := polydiscToBoundary_injective 1 hbdry
  let z₀ : closure (ball (0 : Fin 1 → ℂ) 1) := ⟨0, subset_closure (mem_ball_self zero_lt_one)⟩
  have heval := congrArg (fun h : DomainAlg (ball (0 : Fin 1 → ℂ) 1) ↦ h.1 z₀) hwf
  change w.1 z₀ * f.1 z₀ = 1 at heval
  rw [DomainAlg.coord_apply] at heval
  simp [z₀] at heval

end RudinDuality

end PaperLib.PolydiscBoundary
