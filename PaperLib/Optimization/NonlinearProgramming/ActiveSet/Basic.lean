/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimplePolytope.NormalFan
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Active-Set Optimization on Geometric $H$-Polytopes

Matrix and unit-cube $H$-polytope constructors (`PaperLib.GeomHPolytope.ofMatrix`,
`PaperLib.GeomHPolytope.unitCube`), coordinate partial derivatives and gradient vectors
(`PaperLib.Optimization.coordPartial`, `PaperLib.Optimization.gradVec`), feasible and improving
directions, first-order critical points, active-set step lengths, relational active-set
transitions and traces (`PaperLib.GeomHPolytope.IsActiveSetStep`,
`PaperLib.GeomHPolytope.IsActiveSetTrace`, `PaperLib.GeomHPolytope.IsMaximalActiveSetTrace`),
deterministic active-set pivot rules (`PaperLib.Optimization.ActiveSetPivotRule`), trace
equivalence, and concrete two-dimensional benchmarks.

## Main definitions

* `PaperLib.GeomHPolytope.ofMatrix`, `PaperLib.GeomHPolytope.unitCube`: matrix and standard unit
  hypercube facet $H$-polytope constructors.
* `PaperLib.Optimization.coordPartial`, `PaperLib.Optimization.gradVec`: coordinate partial
  derivatives and gradient vector of a real-valued function on finite-dimensional Euclidean space.
* `PaperLib.GeomHPolytope.feasibleDirs`, `PaperLib.GeomHPolytope.improvingDirs`,
  `PaperLib.GeomHPolytope.IsCriticalPoint`: cone of feasible directions, set of feasible
  improving directions, and first-order critical points.
* `PaperLib.GeomHPolytope.zeroActiveCount`, `PaperLib.GeomHPolytope.IsMaxZeroImprovingDir`,
  `PaperLib.GeomHPolytope.activeSetStepLen`: active constraint count orthogonal to a direction,
  maximally active improving directions, and the active-set blocking/stationarity step length.
* `PaperLib.GeomHPolytope.IsActiveSetStep`, `PaperLib.GeomHPolytope.IsActiveSetTrace`,
  `PaperLib.GeomHPolytope.IsMaximalActiveSetTrace`: relational active-set transitions and
  traces.
* `PaperLib.Optimization.ActiveSetPivotRule`, `PaperLib.Optimization.activeSetNext`,
  `PaperLib.Optimization.activeSetRun`: deterministic Markovian active-set pivot rules and
  induced state trajectories.

## Main results

* `PaperLib.GeomHPolytope.unitCube_vertices_eq`,
  `PaperLib.GeomHPolytope.isCompactSimpleHPolytope_unitCube`: vertex characterization and compact
  simplicity of the unit hypercube.
* `PaperLib.Optimization.fderiv_eq_dotProduct_gradVec`, `PaperLib.Optimization.gradVec_linear`,
  `PaperLib.Optimization.hasFDerivAt_mvPolynomial_eval`,
  `PaperLib.Optimization.differentiable_mvPolynomial_eval`,
  `PaperLib.Optimization.gradVec_mvPolynomial_eval`,
  `PaperLib.Optimization.continuous_gradVec_mvPolynomial_eval`: inner-product representation of
  Fréchet derivatives, linear gradients, and multivariate polynomial gradients.
* `PaperLib.GeomHPolytope.isCriticalPoint_of_isMaxOn`: first-order necessary optimality
  condition at maximizers over a geometric $H$-polytope.
* `PaperLib.GeomHPolytope.exists_isMaxZeroImprovingDir`,
  `PaperLib.GeomHPolytope.activeSetStepLen_pos`,
  `PaperLib.GeomHPolytope.add_activeSetStepLen_smul_mem_carrier`,
  `PaperLib.GeomHPolytope.add_smul_mem_carrier_of_le_activeSetStepLen`,
  `PaperLib.GeomHPolytope.dotProduct_gradVec_pos_of_lt_activeSetStepLen`,
  `PaperLib.GeomHPolytope.exists_new_activeFacet_of_activeSetStepLen`,
  `PaperLib.GeomHPolytope.lt_of_activeSetStepLen`: existence of maximally active improving
  directions, strict positivity of the step length, feasibility, strict objective ascent, and
  the boundary-hit dichotomy.
* `PaperLib.GeomHPolytope.IsActiveSetStep.mem_carrier`,
  `PaperLib.GeomHPolytope.IsActiveSetStep.subset_activeFacets`,
  `PaperLib.GeomHPolytope.IsActiveSetStep.not_isCriticalPoint`,
  `PaperLib.GeomHPolytope.IsActiveSetStep.lex_progress`,
  `PaperLib.GeomHPolytope.IsActiveSetStep.prodLex_progress`,
  `PaperLib.GeomHPolytope.exists_isActiveSetStep`: invariant preservation, strict
  lexicographic progress, and non-critical continuation.
* `PaperLib.Optimization.nonempty_activeSetPivotRule`,
  `PaperLib.Optimization.isActiveSetTrace_of_pivotRule`,
  `PaperLib.Optimization.exists_activeSetPivotRule_of_isActiveSetTrace`: existence of
  deterministic pivot rules and exact equivalence with relational active-set traces.
* `PaperLib.Optimization.unitCube_two_pivotRule_nonempty`,
  `PaperLib.Optimization.unitCube_two_step_from_zero`,
  `PaperLib.Optimization.unitCube_two_isCriticalPoint_one`: concrete two-dimensional
  unit-square witnesses.

## References

* R. Fletcher, *Practical Methods of Optimization*, 2nd ed., John Wiley & Sons (2000),
  `doi:10.1002/9781118723203`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer (2006),
  `doi:10.1007/978-0-387-40065-5`.
* P. E. Gill and W. Murray, *Numerically stable methods for quadratic programming*, *Mathematical
  Programming* 14(1) (1978), 349–372, `doi:10.1007/bf01588976`.
* R. G. Bland, *New finite pivoting rules for the simplex method*, *Mathematics of Operations
  Research* 2(2) (1977), 103–107, `doi:10.1287/moor.2.2.103`.
-/

public section

open scoped Matrix

/-! ### 1. Matrix and unit-cube $H$-polytope constructors -/
namespace PaperLib.GeomHPolytope
open _root_.GeomHPolytope
section Constructors

/-- Construct a `GeomHPolytope F n` from a constraint matrix `A : Matrix F (Fin n) ℝ` and
right-hand side `b : F → ℝ`, representing `{x | ∀ i, (A *ᵥ x) i ≤ b i}`. -/
def ofMatrix {F : Type*} {n : ℕ} (A : Matrix F (Fin n) ℝ) (b : F → ℝ) : GeomHPolytope F n where
  normal i j := A i j
  bound := b

lemma ofMatrix_def {F : Type*} {n : ℕ} (A : Matrix F (Fin n) ℝ) (b : F → ℝ) :
    ofMatrix A b = ⟨fun i j ↦ A i j, b⟩ := by rfl

@[simp, grind =] lemma ofMatrix_normal {F : Type*} {n : ℕ} (A : Matrix F (Fin n) ℝ)
    (b : F → ℝ) (i : F) : (ofMatrix A b).normal i = A i := by rfl

@[simp, grind =] lemma ofMatrix_bound {F : Type*} {n : ℕ} (A : Matrix F (Fin n) ℝ)
    (b : F → ℝ) (i : F) : (ofMatrix A b).bound i = b i := by rfl

lemma mem_ofMatrix_carrier_iff {F : Type*} {n : ℕ} {A : Matrix F (Fin n) ℝ}
    {b : F → ℝ} {x : Fin n → ℝ} : x ∈ (ofMatrix A b).carrier ↔ ∀ i, (A *ᵥ x) i ≤ b i := by
  simp [mem_carrier_iff, Matrix.mulVec]

lemma mem_ofMatrix_activeFacets_iff {F : Type*} [Fintype F] {n : ℕ}
    {A : Matrix F (Fin n) ℝ} {b : F → ℝ} {x : Fin n → ℝ} {i : F} :
    i ∈ (ofMatrix A b).activeFacets x ↔ (A *ᵥ x) i = b i := by
  simp [mem_activeFacets_iff, Matrix.mulVec]

/-- The standard unit hypercube `[0, 1]^n` as a `GeomHPolytope (Fin n × Bool) n`, where
`(i, false)` encodes `x i ≤ 1` and `(i, true)` encodes `-x i ≤ 0`. -/
def unitCube (n : ℕ) : GeomHPolytope (Fin n × Bool) n where
  normal | (i, false) => Pi.single i 1 | (i, true) => Pi.single i (-1)
  bound | (_, false) => 1 | (_, true) => 0

lemma unitCube_def (n : ℕ) :
    unitCube n = ⟨fun | (i, false) => Pi.single i 1 | (i, true) => Pi.single i (-1),
      fun | (_, false) => 1 | (_, true) => 0⟩ := by rfl

@[simp, grind =] lemma unitCube_normal_false (n : ℕ) (i : Fin n) :
    (unitCube n).normal (i, false) = Pi.single i 1 := by rfl

@[simp, grind =] lemma unitCube_normal_true (n : ℕ) (i : Fin n) :
    (unitCube n).normal (i, true) = Pi.single i (-1) := by rfl

@[simp, grind =] lemma unitCube_bound_false (n : ℕ) (i : Fin n) :
    (unitCube n).bound (i, false) = 1 := by rfl

@[simp, grind =] lemma unitCube_bound_true (n : ℕ) (i : Fin n) :
    (unitCube n).bound (i, true) = 0 := by rfl

private lemma unitCube_dot_false (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    (unitCube n).normal (i, false) ⬝ᵥ x = x i := by simp [dotProduct, Pi.single_apply]

private lemma unitCube_dot_true (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    (unitCube n).normal (i, true) ⬝ᵥ x = -x i := by simp [dotProduct, Pi.single_apply]

lemma mem_unitCube_carrier_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ (unitCube n).carrier ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [mem_carrier_iff]; refine ⟨fun hx i ↦ ?_, fun hx ⟨i, b⟩ ↦ ?_⟩
  · have h1 := hx (i, false); have h2 := hx (i, true)
    rw [unitCube_dot_false, unitCube_bound_false] at h1
    rw [unitCube_dot_true, unitCube_bound_true] at h2; exact ⟨by linarith, h1⟩
  · cases b <;> [rw [unitCube_dot_false, unitCube_bound_false];
      rw [unitCube_dot_true, unitCube_bound_true]] <;> [exact (hx i).2; linarith [(hx i).1]]

lemma mem_unitCube_activeFacets_iff {n : ℕ} {x : Fin n → ℝ} {f : Fin n × Bool} :
    f ∈ (unitCube n).activeFacets x ↔ (f.2 = false ∧ x f.1 = 1) ∨ (f.2 = true ∧ x f.1 = 0) := by
  rcases f with ⟨i, b⟩; rw [mem_activeFacets_iff]
  cases b <;> [rw [unitCube_dot_false, unitCube_bound_false];
    rw [unitCube_dot_true, unitCube_bound_true]] <;> simp [neg_eq_zero]

private lemma unitCube_no_opp {n : ℕ} {x : Fin n → ℝ} {i : Fin n}
    (h1 : (i, false) ∈ (unitCube n).activeFacets x)
    (h2 : (i, true) ∈ (unitCube n).activeFacets x) : False := by
  rw [mem_unitCube_activeFacets_iff] at h1 h2
  rcases h1 with ⟨_, hx1⟩ | ⟨habs, _⟩ <;> [rcases h2 with ⟨habs, _⟩ | ⟨_, hx0⟩ <;>
    [exact Bool.noConfusion habs; linarith]; exact Bool.noConfusion habs]

/-- The vertex set of `unitCube n` is `{0, 1}^n`. -/
theorem unitCube_vertices_eq (n : ℕ) :
    (unitCube n).vertices = {x | ∀ i, x i = 0 ∨ x i = 1} := by
  ext x; rw [mem_vertices_iff, mem_unitCube_carrier_iff]
  refine ⟨fun ⟨_, hcard⟩ i ↦ ?_, fun hx ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · have hinj : Set.InjOn Prod.fst (((unitCube n).activeFacets x : Finset (Fin n × Bool)) :
        Set (Fin n × Bool)) := by
      rintro ⟨i₁, b₁⟩ h₁ ⟨i₂, b₂⟩ h₂ heq; dsimp only at heq; subst heq
      cases b₁ <;> cases b₂ <;> first | rfl | exact (unitCube_no_opp h₁ h₂).elim |
        exact (unitCube_no_opp h₂ h₁).elim
    have himg := Finset.eq_univ_of_card _
      (by rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin])
    obtain ⟨⟨j, b⟩, hmem, hj⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ i)
    dsimp only at hj; subst hj; rw [mem_unitCube_activeFacets_iff] at hmem
    rcases hmem with ⟨_, hx1⟩ | ⟨_, hx0⟩ <;> [exact Or.inr hx1; exact Or.inl hx0]
  · rcases hx i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  · classical
    let φ : Fin n → Fin n × Bool := fun i ↦ (i, decide (x i = 0))
    have heq : (unitCube n).activeFacets x = Finset.univ.image φ := by
      ext ⟨i, b⟩
      simp only [mem_unitCube_activeFacets_iff, Finset.mem_image, Finset.mem_univ, true_and, φ]
      refine ⟨fun h ↦ by rcases h with ⟨rfl, hx1⟩ | ⟨rfl, hx0⟩ <;> exact ⟨i, by simp [*]⟩, ?_⟩
      rintro ⟨j, hj⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
      rcases hx j with h0 | h1
      · exact Or.inr ⟨by simp [h0], h0⟩
      · exact Or.inl ⟨by simp [h1], h1⟩
    rw [heq, Finset.card_image_of_injective _ (fun i j h ↦ congrArg Prod.fst h),
      Finset.card_univ, Fintype.card_fin]

/-- For every `n : ℕ`, the unit hypercube `[0, 1]^n` is a compact simple $H$-polytope. -/
theorem isCompactSimpleHPolytope_unitCube (n : ℕ) : (unitCube n).IsCompactSimpleHPolytope := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; obtain ⟨h0, h1⟩ := mem_unitCube_carrier_iff.mp hx i
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h1⟩
  · refine ⟨fun _ ↦ 1 / 2, mem_strictInterior_iff.mpr fun ⟨i, b⟩ ↦ ?_⟩
    cases b <;> [rw [unitCube_dot_false, unitCube_bound_false];
      rw [unitCube_dot_true, unitCube_bound_true]] <;> norm_num
  · intro ⟨i, b⟩
    let x : Fin n → ℝ := fun j ↦ if j = i then (if b then 0 else 1) else 1 / 2
    refine ⟨x, mem_unitCube_carrier_iff.mpr fun j ↦ by dsimp only [x]; split_ifs <;> norm_num, ?_⟩
    ext ⟨j, b'⟩; simp only [mem_unitCube_activeFacets_iff, Finset.mem_singleton, Prod.mk.injEq]
    dsimp only [x]; by_cases hji : j = i
    · subst hji; cases b <;> cases b' <;> simp
    · split_ifs; simp [hji]
  · intro σ ⟨x, hx⟩
    have hxact : ∀ f ∈ σ, f ∈ (unitCube n).activeFacets x :=
      fun f hf ↦ mem_activeFacets_iff.mpr ((mem_faceSet_iff.mp hx).2 f hf)
    rw [Fintype.linearIndependent_iff]; intro g hg ⟨⟨i, b⟩, hmem⟩
    have hgi := congr_fun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
    have hterm : ∀ f : σ, g f * (unitCube n).normal f.1 i =
        if f = ⟨(i, b), hmem⟩ then g f * (if b then -1 else 1) else 0 := fun ⟨⟨j, b'⟩, hfm⟩ ↦ by
      by_cases hji : j = i
      · subst hji
        have hbb : b' = b := by cases b <;> cases b' <;> first | rfl |
          exact (unitCube_no_opp (hxact _ hmem) (hxact _ hfm)).elim |
          exact (unitCube_no_opp (hxact _ hfm) (hxact _ hmem)).elim
        subst hbb; simp only [↓reduceIte]; cases b' <;> simp
      · have hne : (⟨(j, b'), hfm⟩ : σ) ≠ ⟨(i, b), hmem⟩ :=
          fun h ↦ hji (congr_arg (fun t : σ ↦ t.1.1) h)
        simp only [hne, ↓reduceIte]; cases b' <;> simp [Ne.symm hji]
    rw [Finset.sum_congr rfl fun f _ ↦ hterm f, Finset.sum_ite_eq'] at hgi
    cases b <;> simpa using hgi

end Constructors
end PaperLib.GeomHPolytope

/-! ### 2. Coordinate partial derivatives and gradient vectors -/
namespace PaperLib.Optimization
section Gradients

/-- The `i`-th coordinate partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def coordPartial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

lemma coordPartial_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    coordPartial f i x = fderiv ℝ f x (Pi.single i 1) := by rfl

/-- The coordinate gradient vector `(∂₁ f(x), ..., ∂ₙ f(x)) : Fin n → ℝ`. -/
noncomputable def gradVec {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ coordPartial f i x

lemma gradVec_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gradVec f x = fun i ↦ coordPartial f i x := by rfl

lemma gradVec_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    gradVec f x i = coordPartial f i x := by rfl

/-- At any point where `f` is Fréchet differentiable, `fderiv ℝ f x d = gradVec f x ⬝ᵥ d`. -/
theorem fderiv_eq_dotProduct_gradVec {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (d : Fin n → ℝ) : fderiv ℝ f x d = gradVec f x ⬝ᵥ d := by
  obtain ⟨L, hL⟩ := hf
  have hd : d = ∑ i : Fin n, d i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hd, hL.fderiv, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, gradVec_apply, coordPartial_def, hL.fderiv]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The gradient vector of a linear functional `y ↦ c ⬝ᵥ y` is everywhere `c`. -/
@[simp, grind =] theorem gradVec_linear {n : ℕ} (c x : Fin n → ℝ) :
    gradVec (fun y ↦ c ⬝ᵥ y) x = c := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ c ⬝ᵥ y, map_add' := fun y z ↦ dotProduct_add c y z,
      map_smul' := fun a y ↦ by simp [dotProduct_smul] }
  have hfd : fderiv ℝ (fun y ↦ c ⬝ᵥ y) x = L := L.hasFDerivAt.fderiv
  ext i; rw [gradVec_apply, coordPartial_def, hfd]; simp [L]

/-- Fréchet derivative of multivariate polynomial evaluation `y ↦ MvPolynomial.eval y p`. -/
theorem hasFDerivAt_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y ↦ MvPolynomial.eval y p)
      (∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
  induction p using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const a x
  | add p q ihp ihq =>
    have hsum : (∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i (p + q)) • pr i) =
        (∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i p) • pr i) +
        (∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i q) • pr i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [map_add, add_smul]
    rw [hsum]; simp_rw [map_add]; convert! ihp.fun_add ihq
  | mul_X p j ihp =>
    have hmul := ihp.fun_mul (pr j).hasFDerivAt
    have hterm : ∀ i : Fin n,
        MvPolynomial.eval x (MvPolynomial.pderiv i (p * MvPolynomial.X j)) • pr i =
        (if i = j then MvPolynomial.eval x p • pr i else 0) +
        (x j * MvPolynomial.eval x (MvPolynomial.pderiv i p)) • pr i := fun i ↦ by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
      by_cases hij : i = j
      · subst hij; simp [map_add, map_mul, add_smul, mul_comm, add_comm]
      · simp [hij, map_mul, mul_comm]
    have hsum : (∑ i : Fin n,
          MvPolynomial.eval x (MvPolynomial.pderiv i (p * MvPolynomial.X j)) • pr i) =
        MvPolynomial.eval x p • pr j +
        x j • ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i p) • pr i := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq', Finset.smul_sum, mul_smul]
    rw [hsum]; simp_rw [map_mul, MvPolynomial.eval_X]; convert! hmul

/-- Multivariate polynomial evaluation is everywhere Fréchet differentiable on `Fin n → ℝ`. -/
theorem differentiable_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (fun x ↦ MvPolynomial.eval x p) :=
  fun x ↦ (hasFDerivAt_mvPolynomial_eval p x).differentiableAt

/-- The coordinate gradient of `MvPolynomial.eval` is the vector of formal partial derivatives. -/
theorem gradVec_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    gradVec (fun y ↦ MvPolynomial.eval y p) x i =
      MvPolynomial.eval x (MvPolynomial.pderiv i p) := by
  rw [gradVec_apply, coordPartial_def, (hasFDerivAt_mvPolynomial_eval p x).fderiv]
  simp [Pi.single_apply]

/-- The coordinate gradient of a multivariate polynomial is continuous on `Fin n → ℝ`. -/
theorem continuous_gradVec_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (gradVec (fun x ↦ MvPolynomial.eval x p)) := continuous_pi fun i ↦ by
  simp_rw [gradVec_mvPolynomial_eval]
  exact MvPolynomial.continuous_eval (p := MvPolynomial.pderiv i p)

end Gradients
end PaperLib.Optimization

/-! ### 3. Feasible/improving directions, critical points, step lengths, and transitions -/
namespace PaperLib.GeomHPolytope
open _root_.GeomHPolytope
open PaperLib
section ActiveSetDynamics

/-- The cone of feasible directions at `x` with respect to `P`, consisting of directions `d`
having non-positive inner product with every facet normal active at `x`. -/
noncomputable def feasibleDirs {F : Type*} [Fintype F] {n : ℕ}
    (P : GeomHPolytope F n) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {d | ∀ i ∈ P.activeFacets x, P.normal i ⬝ᵥ d ≤ 0}

lemma feasibleDirs_def {F : Type*} [Fintype F] {n : ℕ} (P : GeomHPolytope F n) (x : Fin n → ℝ) :
    feasibleDirs P x = {d | ∀ i ∈ P.activeFacets x, P.normal i ⬝ᵥ d ≤ 0} := by rfl

lemma mem_feasibleDirs_iff {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {x d : Fin n → ℝ} :
    d ∈ feasibleDirs P x ↔ ∀ i ∈ P.activeFacets x, P.normal i ⬝ᵥ d ≤ 0 := Iff.rfl

/-- The set of feasible improving directions for `f` at `x` on `P`. -/
noncomputable def improvingDirs {F : Type*} [Fintype F] {n : ℕ} (P : GeomHPolytope F n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {d ∈ feasibleDirs P x | 0 < Optimization.gradVec f x ⬝ᵥ d}

lemma improvingDirs_def {F : Type*} [Fintype F] {n : ℕ} (P : GeomHPolytope F n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    improvingDirs P f x = {d ∈ feasibleDirs P x | 0 < Optimization.gradVec f x ⬝ᵥ d} := by rfl

lemma mem_improvingDirs_iff {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ} :
    d ∈ improvingDirs P f x ↔ d ∈ feasibleDirs P x ∧ 0 < Optimization.gradVec f x ⬝ᵥ d :=
  Iff.rfl

lemma ne_zero_of_mem_improvingDirs {F : Type*} [Fintype F] {n : ℕ} {P : GeomHPolytope F n}
    {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ} (hd : d ∈ improvingDirs P f x) :
    d ≠ 0 := by rintro rfl; simp [mem_improvingDirs_iff] at hd

/-- A point `x` is a first-order critical point of `f` on `P` if `x ∈ P.carrier` and
there are no feasible improving directions at `x`. -/
def IsCriticalPoint {F : Type*} [Fintype F] {n : ℕ} (P : GeomHPolytope F n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop := x ∈ P.carrier ∧ improvingDirs P f x = ∅

lemma isCriticalPoint_def {F : Type*} [Fintype F] {n : ℕ} (P : GeomHPolytope F n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    IsCriticalPoint P f x = (x ∈ P.carrier ∧ improvingDirs P f x = ∅) := by rfl

lemma isCriticalPoint_iff {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    IsCriticalPoint P f x ↔ x ∈ P.carrier ∧ improvingDirs P f x = ∅ := Iff.rfl

theorem isCriticalPoint_iff_forall_dotProduct_nonpos {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    IsCriticalPoint P f x ↔
      x ∈ P.carrier ∧ ∀ d ∈ feasibleDirs P x, Optimization.gradVec f x ⬝ᵥ d ≤ 0 := by
  rw [isCriticalPoint_iff, Set.eq_empty_iff_forall_notMem]; simp [mem_improvingDirs_iff]

private lemma dotProduct_add_smul {n : ℕ} (v x d : Fin n → ℝ) (t : ℝ) :
    v ⬝ᵥ (x + t • d) = v ⬝ᵥ x + t * (v ⬝ᵥ d) := by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma exists_pos_forall_le_add_smul_mem_carrier {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {x d : Fin n → ℝ} (hx : x ∈ P.carrier) (hd : d ∈ feasibleDirs P x) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t ≤ δ → x + t • d ∈ P.carrier := by
  classical
  rw [mem_carrier_iff] at hx
  let posFacets : Finset F := Finset.univ.filter fun i ↦ 0 < P.normal i ⬝ᵥ d
  by_cases hpos : posFacets.Nonempty
  · let ratios : Finset ℝ :=
      posFacets.image fun i ↦ (P.bound i - P.normal i ⬝ᵥ x) / (P.normal i ⬝ᵥ d)
    have hratios : ratios.Nonempty := hpos.image _
    refine ⟨ratios.min' hratios, (Finset.lt_min'_iff ratios hratios).mpr fun r hr ↦ ?_,
      fun t ht0 htδ ↦ mem_carrier_iff.mpr fun i ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr; have hid := (Finset.mem_filter.mp hi).2
      exact div_pos (sub_pos.mpr ((hx i).lt_of_ne fun heq ↦
        (hd i (mem_activeFacets_iff.mpr heq)).not_gt hid)) hid
    · rw [dotProduct_add_smul]; by_cases hid : 0 < P.normal i ⬝ᵥ d
      · have hle := Finset.min'_le ratios _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hid⟩))
        linarith [(le_div_iff₀ hid).mp (htδ.trans hle)]
      · exact add_le_of_le_of_nonpos (hx i) (mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_not_gt hid))
  · rw [Finset.not_nonempty_iff_eq_empty] at hpos
    refine ⟨1, zero_lt_one, fun t ht0 _ ↦ mem_carrier_iff.mpr fun i ↦ ?_⟩
    have hle0 : P.normal i ⬝ᵥ d ≤ 0 := le_of_not_gt fun hlt ↦
      Finset.notMem_empty i (hpos ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    rw [dotProduct_add_smul]
    exact add_le_of_le_of_nonpos (hx i) (mul_nonpos_of_nonneg_of_nonpos ht0 hle0)

private lemma hasDerivAt_comp_add_smul {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ}
    {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • d)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (Optimization.gradVec f (x + t • d) ⬝ᵥ d) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    rw [hasDerivAt_pi]; intro i; simpa using ((hasDerivAt_id t).mul_const (d i)).const_add (x i)
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (fderiv ℝ f (x + t • d) d) t := by
    convert! hf.hasFDerivAt.comp_hasDerivAt t hline
  rwa [Optimization.fderiv_eq_dotProduct_gradVec hf d] at hcomp

/-- Every local/global maximizer `x` of a differentiable function `f` over `P.carrier` is a
first-order critical point of `f` on `P`. -/
theorem isCriticalPoint_of_isMaxOn {F : Type*} [Fintype F] {n : ℕ} {P : GeomHPolytope F n}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hx : x ∈ P.carrier) (hf : DifferentiableAt ℝ f x)
    (hmax : IsMaxOn f P.carrier x) : IsCriticalPoint P f x := by
  rw [isCriticalPoint_iff_forall_dotProduct_nonpos]
  refine ⟨hx, fun d hd ↦ by_contra fun hnot ↦ ?_⟩
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_forall_le_add_smul_mem_carrier hx hd
  have hf0 : DifferentiableAt ℝ f (x + (0 : ℝ) • d) := by simpa using hf
  have hg0 : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (Optimization.gradVec f x ⬝ᵥ d) 0 := by
    simpa using hasDerivAt_comp_add_smul hf0
  obtain ⟨t, hslope, ht0, htδ⟩ := ((hg0.tendsto_slope_zero_right.eventually
    (Ioi_mem_nhds (lt_of_not_ge hnot))).and (Ioc_mem_nhdsGT hδ)).exists
  have hslope' : 0 < t⁻¹ * (f (x + t • d) - f x) := by simpa [smul_eq_mul] using hslope
  have hnonpos : t⁻¹ * (f (x + t • d) - f x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr ht0.le) (sub_nonpos.mpr (hmax (hmem t ht0.le htδ)))
  linarith

/-- Number of constraints in `A : Finset F` whose outer normal is orthogonal to `d`. -/
noncomputable def zeroActiveCount {F : Type*} {n : ℕ} (P : GeomHPolytope F n)
    (A : Finset F) (d : Fin n → ℝ) : ℕ :=
  (@Finset.filter F (fun i ↦ P.normal i ⬝ᵥ d = 0) (Classical.decPred _) A).card

lemma zeroActiveCount_def {F : Type*} {n : ℕ} (P : GeomHPolytope F n) (A : Finset F)
    (d : Fin n → ℝ) : zeroActiveCount P A d =
    (@Finset.filter F (fun i ↦ P.normal i ⬝ᵥ d = 0) (Classical.decPred _) A).card := by rfl

/-- Predicate asserting that `d` is a feasible improving direction at `x` maximizing
`zeroActiveCount P A d` over all feasible improving directions at `x`. -/
def IsMaxZeroImprovingDir {F : Type*} [Fintype F] {n : ℕ} (P : GeomHPolytope F n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (A : Finset F) (d : Fin n → ℝ) : Prop :=
  d ∈ improvingDirs P f x ∧
    ∀ d' ∈ improvingDirs P f x, zeroActiveCount P A d' ≤ zeroActiveCount P A d

lemma isMaxZeroImprovingDir_def {F : Type*} [Fintype F] {n : ℕ} (P : GeomHPolytope F n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (A : Finset F) (d : Fin n → ℝ) :
    IsMaxZeroImprovingDir P f x A d = (d ∈ improvingDirs P f x ∧
      ∀ d' ∈ improvingDirs P f x, zeroActiveCount P A d' ≤ zeroActiveCount P A d) := by rfl

lemma isMaxZeroImprovingDir_iff {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {A : Finset F}
    {d : Fin n → ℝ} : IsMaxZeroImprovingDir P f x A d ↔ d ∈ improvingDirs P f x ∧
    ∀ d' ∈ improvingDirs P f x, zeroActiveCount P A d' ≤ zeroActiveCount P A d := Iff.rfl

/-- Whenever the set of feasible improving directions at `x` is nonempty, there exists one
maximizing `zeroActiveCount P A d`. -/
theorem exists_isMaxZeroImprovingDir {F : Type*} [Fintype F] {n : ℕ} (P : GeomHPolytope F n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (A : Finset F) (himp : (improvingDirs P f x).Nonempty) :
    ∃ d, IsMaxZeroImprovingDir P f x A d := by
  classical
  let counts : Finset ℕ := (Finset.range (A.card + 1)).filter fun k ↦
    ∃ d ∈ improvingDirs P f x, zeroActiveCount P A d = k
  obtain ⟨d₀, hd₀⟩ := himp
  have hcounts_ne : counts.Nonempty := ⟨zeroActiveCount P A d₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)), d₀, hd₀, rfl⟩⟩
  obtain ⟨d, hd_mem, hd_eq⟩ := (Finset.mem_filter.mp (counts.max'_mem hcounts_ne)).2
  exact ⟨d, hd_mem, fun d' hd' ↦ hd_eq ▸ Finset.le_max' counts _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)), d', hd', rfl⟩)⟩

/-- Active-set step length `inf {μ ≥ 0 | x + μ d ∉ P ∨ ∇f(x + μ d) ⬝ᵥ d ≤ 0}`. -/
noncomputable def activeSetStepLen {F : Type*} {n : ℕ} (P : GeomHPolytope F n)
    (f : (Fin n → ℝ) → ℝ) (x d : Fin n → ℝ) : ℝ :=
  sInf {μ : ℝ | 0 ≤ μ ∧ (x + μ • d ∉ P.carrier ∨ Optimization.gradVec f (x + μ • d) ⬝ᵥ d ≤ 0)}

lemma activeSetStepLen_def {F : Type*} {n : ℕ} (P : GeomHPolytope F n)
    (f : (Fin n → ℝ) → ℝ) (x d : Fin n → ℝ) : activeSetStepLen P f x d = sInf {μ : ℝ | 0 ≤ μ ∧
      (x + μ • d ∉ P.carrier ∨ Optimization.gradVec f (x + μ • d) ⬝ᵥ d ≤ 0)} := by rfl

private lemma stepSet_bddBelow {F : Type*} {n : ℕ} (P : GeomHPolytope F n)
    (f : (Fin n → ℝ) → ℝ) (x d : Fin n → ℝ) : BddBelow {μ : ℝ | 0 ≤ μ ∧
      (x + μ • d ∉ P.carrier ∨ Optimization.gradVec f (x + μ • d) ⬝ᵥ d ≤ 0)} := ⟨0, fun _ h ↦ h.1⟩

private lemma stepSet_nonempty {F : Type*} [Fintype F] {n : ℕ} {P : GeomHPolytope F n}
    {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ} (hbdd : Bornology.IsBounded P.carrier)
    (hd : d ∈ improvingDirs P f x) : {μ : ℝ | 0 ≤ μ ∧
      (x + μ • d ∉ P.carrier ∨ Optimization.gradVec f (x + μ • d) ⬝ᵥ d ≤ 0)}.Nonempty := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)).mp hbdd
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (ne_zero_of_mem_improvingDirs hd)
  let μ : ℝ := max 0 ((R + ‖x‖ + 1) / ‖d‖)
  refine ⟨μ, le_max_left _ _, Or.inl fun hmem ↦ ?_⟩
  have hb := hR hmem; rw [Metric.mem_closedBall, dist_zero_right] at hb
  have htri : ‖μ • d‖ ≤ ‖x + μ • d‖ + ‖x‖ := by simpa using norm_sub_le (x + μ • d) x
  have hnorm : ‖μ • d‖ = μ * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
  have hlow : R + ‖x‖ + 1 ≤ μ * ‖d‖ := (div_le_iff₀ hd_pos).mp (le_max_right _ _)
  linarith

private lemma exists_pos_forall_le_dotProduct_gradVec_pos {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hcont : Continuous (Optimization.gradVec f)) {x d : Fin n → ℝ}
    (hpos : 0 < Optimization.gradVec f x ⬝ᵥ d) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t ≤ δ → 0 < Optimization.gradVec f (x + t • d) ⬝ᵥ d := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ d ⬝ᵥ v, map_add' := fun u v ↦ dotProduct_add d u v,
      map_smul' := fun a v ↦ by simp [dotProduct_smul] }
  let g : ℝ → ℝ := fun t ↦ Optimization.gradVec f (x + t • d) ⬝ᵥ d
  have hg : Continuous g := by
    have hge : g = fun t ↦ L (Optimization.gradVec f (x + t • d)) := by
      ext t; exact dotProduct_comm _ _
    rw [hge]; exact L.continuous_of_finiteDimensional.comp
      (hcont.comp (continuous_const.add (continuous_id.smul continuous_const)))
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp hg.continuousAt (g 0) (by simpa [g] using hpos)
  refine ⟨δ / 2, half_pos hδ, fun t ht0 htδ ↦ ?_⟩
  have hlt := hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]; linarith : dist t 0 < δ)
  rw [Real.dist_eq, abs_sub_lt_iff] at hlt; linarith

/-- On a bounded `GeomHPolytope` with continuous gradient, the active-set step length along any
feasible improving direction is strictly positive. -/
theorem activeSetStepLen_pos {F : Type*} [Fintype F] {n : ℕ} {P : GeomHPolytope F n}
    {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ} (hbdd : Bornology.IsBounded P.carrier)
    (hcont : Continuous (Optimization.gradVec f)) (hx : x ∈ P.carrier)
    (hd : d ∈ improvingDirs P f x) : 0 < activeSetStepLen P f x d := by
  obtain ⟨δ₁, hδ₁, hmem⟩ := exists_pos_forall_le_add_smul_mem_carrier hx hd.1
  obtain ⟨δ₂, hδ₂, hgrad⟩ := exists_pos_forall_le_dotProduct_gradVec_pos hcont hd.2
  refine (lt_min hδ₁ hδ₂).trans_le (le_csInf (stepSet_nonempty hbdd hd) fun μ ⟨hμ0, hcond⟩ ↦ ?_)
  by_contra hlt; have hle : μ ≤ min δ₁ δ₂ := (lt_of_not_ge hlt).le
  rcases hcond with hnot | hle0 <;> [exact hnot (hmem μ hμ0 (hle.trans (min_le_left _ _)));
    exact hle0.not_gt (hgrad μ hμ0 (hle.trans (min_le_right _ _)))]

/-- Moving along `d` by the full active-set step length keeps the iterate in `P.carrier`. -/
theorem add_activeSetStepLen_smul_mem_carrier {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ}
    (hbdd : Bornology.IsBounded P.carrier) (hcont : Continuous (Optimization.gradVec f))
    (hx : x ∈ P.carrier) (hd : d ∈ improvingDirs P f x) :
    x + activeSetStepLen P f x d • d ∈ P.carrier := by
  set μ := activeSetStepLen P f x d
  have hpos : 0 < μ := activeSetStepLen_pos hbdd hcont hx hd
  let u : ℕ → ℝ := fun k ↦ μ - μ / ((k : ℝ) + 2)
  have hu_mem : ∀ k : ℕ, x + u k • d ∈ P.carrier := fun k ↦ by
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hult : u k < μ := sub_lt_self μ (div_pos hpos (by positivity))
    by_contra h
    exact notMem_of_lt_csInf hult (stepSet_bddBelow P f x d)
      ⟨sub_nonneg.mpr (div_lt_self hpos hk2).le, Or.inl h⟩
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds μ) := by
    have hden : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa [u] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  exact P.isClosed_carrier.mem_of_tendsto
    (tendsto_const_nhds.add (hu_tend.smul tendsto_const_nhds)) (Filter.Eventually.of_forall hu_mem)

/-- Every intermediate point `x + μ • d` for `0 ≤ μ ≤ activeSetStepLen` lies in `P.carrier`. -/
theorem add_smul_mem_carrier_of_le_activeSetStepLen {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ}
    (hbdd : Bornology.IsBounded P.carrier) (hcont : Continuous (Optimization.gradVec f))
    (hx : x ∈ P.carrier) (hd : d ∈ improvingDirs P f x)
    {μ : ℝ} (h0 : 0 ≤ μ) (hle : μ ≤ activeSetStepLen P f x d) : x + μ • d ∈ P.carrier := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · by_contra h; exact notMem_of_lt_csInf hlt (stepSet_bddBelow P f x d) ⟨h0, Or.inl h⟩
  · exact add_activeSetStepLen_smul_mem_carrier hbdd hcont hx hd

/-- For every `0 ≤ μ < activeSetStepLen`, the directional derivative `∇f(x + μ d) ⬝ᵥ d` is
strictly positive. -/
theorem dotProduct_gradVec_pos_of_lt_activeSetStepLen {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ}
    (_hbdd : Bornology.IsBounded P.carrier) (_hcont : Continuous (Optimization.gradVec f))
    (_hx : x ∈ P.carrier) (_hd : d ∈ improvingDirs P f x)
    {μ : ℝ} (h0 : 0 ≤ μ) (hlt : μ < activeSetStepLen P f x d) :
    0 < Optimization.gradVec f (x + μ • d) ⬝ᵥ d := by
  by_contra h; exact notMem_of_lt_csInf hlt (stepSet_bddBelow P f x d) ⟨h0, Or.inr (le_of_not_gt h)⟩

/-- If `∇f(x + μ* d) ⬝ᵥ d > 0` at `μ* = activeSetStepLen P f x d`, then moving by `μ*` hits at
least one new active facet `j ∈ P.activeFacets (x + μ* d) \ P.activeFacets x` with
`P.normal j ⬝ᵥ d > 0`. -/
theorem exists_new_activeFacet_of_activeSetStepLen {F : Type*} [Fintype F] [DecidableEq F]
    {n : ℕ} {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ}
    (hbdd : Bornology.IsBounded P.carrier) (hcont : Continuous (Optimization.gradVec f))
    (hx : x ∈ P.carrier) (hd : d ∈ improvingDirs P f x)
    (hy_pos : 0 < Optimization.gradVec f (x + activeSetStepLen P f x d • d) ⬝ᵥ d) :
    ∃ j ∈ P.activeFacets (x + activeSetStepLen P f x d • d) \ P.activeFacets x,
      0 < P.normal j ⬝ᵥ d := by
  set μstar := activeSetStepLen P f x d; set y := x + μstar • d
  by_contra hnot; simp only [Finset.mem_sdiff, not_exists, not_and, not_lt] at hnot
  have hd_y : d ∈ feasibleDirs P y := fun i hi ↦ by
    by_cases hix : i ∈ P.activeFacets x <;> [exact hd.1 i hix; exact hnot i ⟨hi, hix⟩]
  have hy : y ∈ P.carrier := add_activeSetStepLen_smul_mem_carrier hbdd hcont hx hd
  obtain ⟨δ₁, hδ₁, hmem⟩ := exists_pos_forall_le_add_smul_mem_carrier hy hd_y
  obtain ⟨δ₂, hδ₂, hgrad⟩ := exists_pos_forall_le_dotProduct_gradVec_pos hcont hy_pos
  have hlb : μstar + min δ₁ δ₂ ≤ μstar := by
    refine le_csInf (stepSet_nonempty hbdd hd) fun μ ⟨hμ0, hcond⟩ ↦ ?_
    by_contra hlt; have hlt' : μ < μstar + min δ₁ δ₂ := lt_of_not_ge hlt
    rcases lt_trichotomy μ μstar with hlt_star | rfl | hgt_star
    · exact notMem_of_lt_csInf hlt_star (stepSet_bddBelow P f x d) ⟨hμ0, hcond⟩
    · rcases hcond with hnot_mem | hle0 <;> [exact hnot_mem hy; exact hle0.not_gt hy_pos]
    · set s := μ - μstar
      have heq : x + μ • d = y + s • d := by simp [y, s, add_assoc, ← add_smul]
      rw [heq] at hcond; rcases hcond with hnot_mem | hle0
      · exact hnot_mem (hmem s (sub_nonneg.mpr hgt_star.le) (by linarith [min_le_left δ₁ δ₂]))
      · exact hle0.not_gt (hgrad s (sub_nonneg.mpr hgt_star.le) (by linarith [min_le_right δ₁ δ₂]))
  linarith [lt_min hδ₁ hδ₂]

/-- Taking a step of length `activeSetStepLen P f x d` along a feasible improving direction
strictly increases any differentiable objective `f`. -/
theorem lt_of_activeSetStepLen {F : Type*} [Fintype F] {n : ℕ} {P : GeomHPolytope F n}
    {f : (Fin n → ℝ) → ℝ} {x d : Fin n → ℝ} (hbdd : Bornology.IsBounded P.carrier)
    (hf : Differentiable ℝ f) (hcont : Continuous (Optimization.gradVec f))
    (hx : x ∈ P.carrier) (hd : d ∈ improvingDirs P f x) :
    f x < f (x + activeSetStepLen P f x d • d) := by
  set μstar := activeSetStepLen P f x d
  have hpos : 0 < μstar := activeSetStepLen_pos hbdd hcont hx hd
  let g : ℝ → ℝ := fun t ↦ f (x + t • d)
  let g' : ℝ → ℝ := fun t ↦ Optimization.gradVec f (x + t • d) ⬝ᵥ d
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hpos
    (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    fun t _ ↦ hasDerivAt_comp_add_smul (hf (x + t • d))
  have hsub_pos : 0 < g μstar - g 0 := (div_pos_iff_of_pos_right (sub_pos.mpr hpos)).mp
    (hslope ▸ dotProduct_gradVec_pos_of_lt_activeSetStepLen hbdd hcont hx hd hc.1.le hc.2)
  simpa [g] using sub_pos.mp hsub_pos

/-- One iteration step `(s, s')` of the active-set method on `P` for objective `f`:
selects a feasible improving direction `d` maximizing `zeroActiveCount P s.2 d`, drops an active
constraint `i ∈ s.2` with `P.normal i ⬝ᵥ d < 0` if any constraint in `s.2` is non-orthogonal
to `d` to form `A_mid`, and then either retains `s.1` with `A_mid` if `A_mid` still contains a
constraint non-orthogonal to `d`, or moves to `y := s.1 + activeSetStepLen P f s.1 d • d` and
adds a newly active constraint `j ∈ P.activeFacets y \ A_mid` when `0 < gradVec f y ⬝ᵥ d`. -/
noncomputable def IsActiveSetStep {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (f : (Fin n → ℝ) → ℝ) (s s' : (Fin n → ℝ) × Finset F) : Prop := by
  classical
  exact ∃ d : Fin n → ℝ, IsMaxZeroImprovingDir P f s.1 s.2 d ∧
    ∃ A_mid : Finset F,
      (if ∃ i ∈ s.2, P.normal i ⬝ᵥ d ≠ 0
        then ∃ i ∈ s.2, P.normal i ⬝ᵥ d < 0 ∧ A_mid = s.2.erase i else A_mid = s.2) ∧
      if ∃ i ∈ A_mid, P.normal i ⬝ᵥ d ≠ 0 then s' = (s.1, A_mid)
      else let y := s.1 + activeSetStepLen P f s.1 d • d
        if 0 < Optimization.gradVec f y ⬝ᵥ d
          then ∃ j ∈ P.activeFacets y \ A_mid, s' = (y, insert j A_mid) else s' = (y, A_mid)

lemma isActiveSetStep_def {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (f : (Fin n → ℝ) → ℝ) (s s' : (Fin n → ℝ) × Finset F) :
    IsActiveSetStep P f s s' = (by
      classical
      exact ∃ d : Fin n → ℝ, IsMaxZeroImprovingDir P f s.1 s.2 d ∧ ∃ A_mid : Finset F,
        (if ∃ i ∈ s.2, P.normal i ⬝ᵥ d ≠ 0 then ∃ i ∈ s.2,
          P.normal i ⬝ᵥ d < 0 ∧ A_mid = s.2.erase i else A_mid = s.2) ∧
        if ∃ i ∈ A_mid, P.normal i ⬝ᵥ d ≠ 0 then s' = (s.1, A_mid)
        else let y := s.1 + activeSetStepLen P f s.1 d • d
          if 0 < Optimization.gradVec f y ⬝ᵥ d then ∃ j ∈ P.activeFacets y \ A_mid,
            s' = (y, insert j A_mid) else s' = (y, A_mid)) := by rfl

theorem isActiveSetStep_iff {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {s s' : (Fin n → ℝ) × Finset F} :
    IsActiveSetStep P f s s' ↔
      ∃ d : Fin n → ℝ, IsMaxZeroImprovingDir P f s.1 s.2 d ∧
        ∃ A_mid : Finset F,
          ((∃ i ∈ s.2, P.normal i ⬝ᵥ d ≠ 0) ∧
            (∃ i ∈ s.2, P.normal i ⬝ᵥ d < 0 ∧ A_mid = s.2.erase i) ∨
           (∀ i ∈ s.2, P.normal i ⬝ᵥ d = 0) ∧ A_mid = s.2) ∧
          ((∃ i ∈ A_mid, P.normal i ⬝ᵥ d ≠ 0) ∧ s' = (s.1, A_mid) ∨
           (∀ i ∈ A_mid, P.normal i ⬝ᵥ d = 0) ∧
             let y := s.1 + activeSetStepLen P f s.1 d • d
             ((0 < Optimization.gradVec f y ⬝ᵥ d ∧
                ∃ j ∈ P.activeFacets y \ A_mid, s' = (y, insert j A_mid)) ∨
              (Optimization.gradVec f y ⬝ᵥ d ≤ 0 ∧ s' = (y, A_mid)))) := by
  classical
  rw [isActiveSetStep_def]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ exists_congr fun A_mid ↦ and_congr ?_ ?_
  · split_ifs with h
    · simp [h]
    · simp only [h, false_and, false_or]; exact iff_and_self.mpr fun _ ↦ by simpa using h
  · split_ifs with h
    · simp [h]
    · dsimp only; split_ifs with hy
      · simp only [h, hy, hy.not_ge, false_and, true_and, false_or, or_false]
        exact iff_and_self.mpr fun _ ↦ by simpa using h
      · simp only [h, hy, le_of_not_gt hy, false_and, true_and, false_or]
        exact iff_and_self.mpr fun _ ↦ by simpa using h

/-- An active-set transition preserves feasibility `s.1 ∈ P.carrier`. -/
theorem IsActiveSetStep.mem_carrier {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {s s' : (Fin n → ℝ) × Finset F}
    (hbdd : Bornology.IsBounded P.carrier) (hcont : Continuous (Optimization.gradVec f))
    (hs : s.1 ∈ P.carrier) (hstep : IsActiveSetStep P f s s') : s'.1 ∈ P.carrier := by
  rw [isActiveSetStep_iff] at hstep; obtain ⟨d, hd, _, _, ⟨_, rfl⟩ | ⟨_, hnext⟩⟩ := hstep
  · exact hs
  · have hy := add_activeSetStepLen_smul_mem_carrier hbdd hcont hs hd.1
    rcases hnext with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact hy

/-- An active-set transition preserves the active-set invariant `s.2 ⊆ P.activeFacets s.1`. -/
theorem IsActiveSetStep.subset_activeFacets {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {s s' : (Fin n → ℝ) × Finset F}
    (_hs : s.1 ∈ P.carrier) (hsub : s.2 ⊆ P.activeFacets s.1)
    (hstep : IsActiveSetStep P f s s') : s'.2 ⊆ P.activeFacets s'.1 := by
  rw [isActiveSetStep_iff] at hstep; obtain ⟨d, _, A_mid, hmid, hnext⟩ := hstep
  have hmid_sub : A_mid ⊆ s.2 := by
    rcases hmid with ⟨_, i, _, _, rfl⟩ | ⟨_, rfl⟩ <;> [exact Finset.erase_subset i s.2; rfl]
  rcases hnext with ⟨_, rfl⟩ | ⟨hzero, hnext⟩
  · exact hmid_sub.trans hsub
  · have hy_act : A_mid ⊆ P.activeFacets (s.1 + activeSetStepLen P f s.1 d • d) := fun i hi ↦ by
      rw [mem_activeFacets_iff, dotProduct_add_smul,
        mem_activeFacets_iff.mp (hsub (hmid_sub hi)), hzero i hi, mul_zero, add_zero]
    rcases hnext with ⟨_, j, hj, rfl⟩ | ⟨_, rfl⟩ <;>
      [exact Finset.insert_subset (Finset.mem_sdiff.mp hj).1 hy_act; exact hy_act]

/-- A state admitting an active-set transition is not a critical point. -/
theorem IsActiveSetStep.not_isCriticalPoint {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {s s' : (Fin n → ℝ) × Finset F}
    (hstep : IsActiveSetStep P f s s') : ¬ IsCriticalPoint P f s.1 := by
  rw [isActiveSetStep_iff] at hstep; obtain ⟨d, hd, _⟩ := hstep; rintro ⟨_, hemp⟩
  have hmem := hd.1; rw [hemp] at hmem; exact hmem

/-- Every active-set transition either leaves the point unchanged while strictly shrinking `s.2`,
or strictly increases the objective value `f s.1 < f s'.1`. -/
theorem IsActiveSetStep.lex_progress {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {s s' : (Fin n → ℝ) × Finset F}
    (hbdd : Bornology.IsBounded P.carrier) (hf : Differentiable ℝ f)
    (hcont : Continuous (Optimization.gradVec f)) (hs : s.1 ∈ P.carrier)
    (hstep : IsActiveSetStep P f s s') :
    (s'.1 = s.1 ∧ s'.2.card < s.2.card) ∨ f s.1 < f s'.1 := by
  rw [isActiveSetStep_iff] at hstep; obtain ⟨d, hd, _, hmid, hnext⟩ := hstep
  rcases hnext with ⟨⟨i₀, hi₀, hne₀⟩, rfl⟩ | ⟨_, hnext⟩
  · rcases hmid with ⟨_, i, hi, _, rfl⟩ | ⟨hzero, rfl⟩ <;>
      [exact Or.inl ⟨rfl, Finset.card_erase_lt_of_mem hi⟩; exact absurd (hzero i₀ hi₀) hne₀]
  · have hlt := lt_of_activeSetStepLen hbdd hf hcont hs hd.1
    rcases hnext with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inr hlt

/-- Lexicographic progress in `Prod.Lex (· > ·) (· < ·)` on `(f s.1, s.2.card)`. -/
theorem IsActiveSetStep.prodLex_progress {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {s s' : (Fin n → ℝ) × Finset F}
    (hbdd : Bornology.IsBounded P.carrier) (hf : Differentiable ℝ f)
    (hcont : Continuous (Optimization.gradVec f)) (hs : s.1 ∈ P.carrier)
    (hstep : IsActiveSetStep P f s s') :
    Prod.Lex (· > ·) (· < ·) (f s'.1, s'.2.card) (f s.1, s.2.card) := by
  rcases hstep.lex_progress hbdd hf hcont hs with ⟨heq, hcard⟩ | hlt
  · rw [heq]; exact Prod.Lex.right _ hcard
  · exact Prod.Lex.left _ _ hlt

/-- Every non-critical valid state `(x, A)` (`x ∈ P.carrier`, `A ⊆ P.activeFacets x`) admits at
least one active-set transition. -/
theorem exists_isActiveSetStep {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {s : (Fin n → ℝ) × Finset F}
    (hbdd : Bornology.IsBounded P.carrier) (hcont : Continuous (Optimization.gradVec f))
    (hs : s.1 ∈ P.carrier) (hsub : s.2 ⊆ P.activeFacets s.1)
    (hncrit : ¬ IsCriticalPoint P f s.1) : ∃ s', IsActiveSetStep P f s s' := by
  classical
  have himp : (improvingDirs P f s.1).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; exact hncrit ⟨hs, h⟩
  obtain ⟨d, hd⟩ := exists_isMaxZeroImprovingDir P f s.1 s.2 himp
  let A_mid := if hdrop : ∃ i ∈ s.2, P.normal i ⬝ᵥ d ≠ 0
    then s.2.erase (Classical.choose hdrop) else s.2
  have hmid_spec : (∃ i ∈ s.2, P.normal i ⬝ᵥ d ≠ 0) ∧
      (∃ i ∈ s.2, P.normal i ⬝ᵥ d < 0 ∧ A_mid = s.2.erase i) ∨
      (∀ i ∈ s.2, P.normal i ⬝ᵥ d = 0) ∧ A_mid = s.2 := by
    dsimp only [A_mid]; split_ifs with hdrop
    · obtain ⟨hi, hine⟩ := Classical.choose_spec hdrop
      exact Or.inl ⟨hdrop, _, hi, (hd.1.1 _ (hsub hi)).lt_of_ne hine, rfl⟩
    · exact Or.inr ⟨by simpa using hdrop, rfl⟩
  by_cases hrem : ∃ i ∈ A_mid, P.normal i ⬝ᵥ d ≠ 0
  · exact ⟨(s.1, A_mid), isActiveSetStep_iff.mpr ⟨d, hd, A_mid, hmid_spec, Or.inl ⟨hrem, rfl⟩⟩⟩
  · have hzero : ∀ i ∈ A_mid, P.normal i ⬝ᵥ d = 0 := by simpa using hrem
    let y := s.1 + activeSetStepLen P f s.1 d • d
    by_cases hy_pos : 0 < Optimization.gradVec f y ⬝ᵥ d
    · obtain ⟨j, hj, _⟩ := exists_new_activeFacet_of_activeSetStepLen hbdd hcont hs hd.1 hy_pos
      have hmid_sub : A_mid ⊆ s.2 := by
        dsimp only [A_mid]; split_ifs <;> [exact Finset.erase_subset _ _; rfl]
      exact ⟨(y, insert j A_mid), isActiveSetStep_iff.mpr ⟨d, hd, A_mid, hmid_spec,
        Or.inr ⟨hzero, Or.inl ⟨hy_pos, j, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
          fun h ↦ (Finset.mem_sdiff.mp hj).2 (hsub (hmid_sub h))⟩, rfl⟩⟩⟩⟩
    · exact ⟨(y, A_mid), isActiveSetStep_iff.mpr
        ⟨d, hd, A_mid, hmid_spec, Or.inr ⟨hzero, Or.inr ⟨le_of_not_gt hy_pos, rfl⟩⟩⟩⟩

/-- A finite active-set trace is a non-empty list of `(x, A)` states whose consecutive pairs
satisfy `IsActiveSetStep P f`. -/
inductive IsActiveSetTrace {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (f : (Fin n → ℝ) → ℝ) : List ((Fin n → ℝ) × Finset F) → Prop
  | singleton (s : (Fin n → ℝ) × Finset F) : IsActiveSetTrace P f [s]
  | cons {s s' : (Fin n → ℝ) × Finset F} {L : List ((Fin n → ℝ) × Finset F)}
      (hstep : IsActiveSetStep P f s s') (htail : IsActiveSetTrace P f (s' :: L)) :
      IsActiveSetTrace P f (s :: s' :: L)

@[simp] lemma isActiveSetTrace_nil_iff {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (f : (Fin n → ℝ) → ℝ) : ¬ IsActiveSetTrace P f [] := by rintro ⟨_⟩

@[simp] lemma isActiveSetTrace_singleton {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (f : (Fin n → ℝ) → ℝ) (s : (Fin n → ℝ) × Finset F) :
    IsActiveSetTrace P f [s] := IsActiveSetTrace.singleton s

lemma isActiveSetTrace_cons_cons_iff {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {s s' : (Fin n → ℝ) × Finset F}
    {L : List ((Fin n → ℝ) × Finset F)} : IsActiveSetTrace P f (s :: s' :: L) ↔
    IsActiveSetStep P f s s' ∧ IsActiveSetTrace P f (s' :: L) :=
  ⟨by rintro (_ | ⟨h1, h2⟩); exact ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ IsActiveSetTrace.cons h1 h2⟩

lemma IsActiveSetTrace.step_getElem {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {L : List ((Fin n → ℝ) × Finset F)}
    (hL : IsActiveSetTrace P f L) :
    ∀ k : ℕ, (hk : k + 1 < L.length) → IsActiveSetStep P f L[k] L[k + 1] := by
  induction hL with
  | singleton _ => intro k hk; simp at hk
  | cons hstep _ ih =>
    intro k hk; cases k with | zero => exact hstep | succ k => exact ih k (by simpa using hk)

/-- A maximal active-set trace is an active-set trace whose final state is a critical point. -/
def IsMaximalActiveSetTrace {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (f : (Fin n → ℝ) → ℝ) (L : List ((Fin n → ℝ) × Finset F)) : Prop :=
  IsActiveSetTrace P f L ∧ ∃ s, L.getLast? = some s ∧ IsCriticalPoint P f s.1

lemma isMaximalActiveSetTrace_def {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : GeomHPolytope F n) (f : (Fin n → ℝ) → ℝ) (L : List ((Fin n → ℝ) × Finset F)) :
    IsMaximalActiveSetTrace P f L =
      (IsActiveSetTrace P f L ∧ ∃ s, L.getLast? = some s ∧ IsCriticalPoint P f s.1) := by rfl

lemma isMaximalActiveSetTrace_iff {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {L : List ((Fin n → ℝ) × Finset F)} :
    IsMaximalActiveSetTrace P f L ↔
      IsActiveSetTrace P f L ∧ ∃ s, L.getLast? = some s ∧ IsCriticalPoint P f s.1 := Iff.rfl
end ActiveSetDynamics
end PaperLib.GeomHPolytope
/-! ### 4. Deterministic active-set pivot rules, trace equivalence, and benchmarks -/
namespace PaperLib.Optimization
open PaperLib
section PivotRules

/-- A deterministic pivot rule for the active-set method on `P` with objective `f`, selecting:
- `chooseDir x A h`: a feasible improving direction at `x` maximizing `zeroActiveCount P A d`;
- `chooseDrop x A d h`: an index `i ∈ A` with `P.normal i ⬝ᵥ d ≠ 0` to drop from `A`;
- `chooseAdd y A h`: a newly active facet index `j ∈ P.activeFacets y \ A` to insert into `A`. -/
@[ext]
structure ActiveSetPivotRule {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : _root_.GeomHPolytope F n) (f : (Fin n → ℝ) → ℝ) where
  /-- Direction selection oracle maximizing the number of zero-dot-product active constraints. -/
  chooseDir : ∀ (x : Fin n → ℝ), Finset F → (GeomHPolytope.improvingDirs P f x).Nonempty →
    Fin n → ℝ
  /-- Specification of `chooseDir`: returns a max-zero improving direction at `(x, A)`. -/
  chooseDir_spec : ∀ x A h, GeomHPolytope.IsMaxZeroImprovingDir P f x A (chooseDir x A h)
  /-- Constraint-dropping oracle when `A` contains a constraint non-orthogonal to `d`. -/
  chooseDrop : (Fin n → ℝ) → ∀ (A : Finset F) (d : Fin n → ℝ),
    (∃ i ∈ A, P.normal i ⬝ᵥ d ≠ 0) → F
  /-- Specification of `chooseDrop`: returns an element of `A` non-orthogonal to `d`. -/
  chooseDrop_spec : ∀ x A d h, chooseDrop x A d h ∈ A ∧ P.normal (chooseDrop x A d h) ⬝ᵥ d ≠ 0
  /-- Constraint-addition oracle when `P.activeFacets y \ A` is nonempty. -/
  chooseAdd : ∀ (y : Fin n → ℝ) (A : Finset F), (P.activeFacets y \ A).Nonempty → F
  /-- Specification of `chooseAdd`: returns an element of `P.activeFacets y \ A`. -/
  chooseAdd_spec : ∀ y A h, chooseAdd y A h ∈ P.activeFacets y \ A

/-- Every `GeomHPolytope` and objective function admit a deterministic active-set pivot rule. -/
theorem nonempty_activeSetPivotRule {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    (P : _root_.GeomHPolytope F n) (f : (Fin n → ℝ) → ℝ) : Nonempty (ActiveSetPivotRule P f) := by
  classical
  exact ⟨{
    chooseDir := fun x A h ↦
      Classical.choose (GeomHPolytope.exists_isMaxZeroImprovingDir P f x A h)
    chooseDir_spec := fun x A h ↦
      Classical.choose_spec (GeomHPolytope.exists_isMaxZeroImprovingDir P f x A h)
    chooseDrop := fun _ _ _ h ↦ Classical.choose h
    chooseDrop_spec := fun _ _ _ h ↦ Classical.choose_spec h
    chooseAdd := fun _ _ h ↦ Classical.choose h
    chooseAdd_spec := fun _ _ h ↦ Classical.choose_spec h }⟩

/-- Single deterministic step of the active-set method under pivot rule `rule` starting at
state `s = (x, A)`. Returns `none` when no improving direction exists (or when `s` falls outside
the invariant domain), and `some s'` otherwise. -/
noncomputable def activeSetNext {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ}
    (rule : ActiveSetPivotRule P f) (s : (Fin n → ℝ) × Finset F) :
    Option ((Fin n → ℝ) × Finset F) := by
  classical
  exact if himp : (GeomHPolytope.improvingDirs P f s.1).Nonempty then
    let d := rule.chooseDir s.1 s.2 himp
    let A_mid := if hdrop : ∃ i ∈ s.2, P.normal i ⬝ᵥ d ≠ 0
      then s.2.erase (rule.chooseDrop s.1 s.2 d hdrop) else s.2
    if ∃ i ∈ A_mid, P.normal i ⬝ᵥ d ≠ 0 then some (s.1, A_mid)
    else
      let y := s.1 + GeomHPolytope.activeSetStepLen P f s.1 d • d
      if 0 < gradVec f y ⬝ᵥ d then
        if hadd : (P.activeFacets y \ A_mid).Nonempty then
          some (y, insert (rule.chooseAdd y A_mid hadd) A_mid)
        else none
      else some (y, A_mid)
  else none

private lemma activeSetNext_cases {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ}
    (rule : ActiveSetPivotRule P f) (s : (Fin n → ℝ) × Finset F) :
    (¬ (GeomHPolytope.improvingDirs P f s.1).Nonempty ∧ activeSetNext rule s = none) ∨
    ∃ (himp : (GeomHPolytope.improvingDirs P f s.1).Nonempty) (d : Fin n → ℝ) (A_mid : Finset F),
      d = rule.chooseDir s.1 s.2 himp ∧
      ((∃ hdrop : ∃ i ∈ s.2, P.normal i ⬝ᵥ d ≠ 0,
          A_mid = s.2.erase (rule.chooseDrop s.1 s.2 d hdrop)) ∨
        ((∀ i ∈ s.2, P.normal i ⬝ᵥ d = 0) ∧ A_mid = s.2)) ∧
      ((∃ _ : ∃ i ∈ A_mid, P.normal i ⬝ᵥ d ≠ 0, activeSetNext rule s = some (s.1, A_mid)) ∨
        ((∀ i ∈ A_mid, P.normal i ⬝ᵥ d = 0) ∧
          let y := s.1 + GeomHPolytope.activeSetStepLen P f s.1 d • d
          ((0 < gradVec f y ⬝ᵥ d ∧
              ((∃ hadd : (P.activeFacets y \ A_mid).Nonempty,
                  activeSetNext rule s = some (y, insert (rule.chooseAdd y A_mid hadd) A_mid)) ∨
                (¬ (P.activeFacets y \ A_mid).Nonempty ∧ activeSetNext rule s = none))) ∨
            (gradVec f y ⬝ᵥ d ≤ 0 ∧ activeSetNext rule s = some (y, A_mid))))) := by
  classical
  by_cases himp : (GeomHPolytope.improvingDirs P f s.1).Nonempty
  · set d := rule.chooseDir s.1 s.2 himp
    set A_mid := if hdrop : ∃ i ∈ s.2, P.normal i ⬝ᵥ d ≠ 0
      then s.2.erase (rule.chooseDrop s.1 s.2 d hdrop) else s.2
    have houter : activeSetNext rule s =
        if ∃ i ∈ A_mid, P.normal i ⬝ᵥ d ≠ 0 then some (s.1, A_mid)
        else let y := s.1 + GeomHPolytope.activeSetStepLen P f s.1 d • d
          if 0 < gradVec f y ⬝ᵥ d then
            if hadd : (P.activeFacets y \ A_mid).Nonempty then
              some (y, insert (rule.chooseAdd y A_mid hadd) A_mid) else none
          else some (y, A_mid) := by rw [activeSetNext]; exact dite_eq_left himp
    refine Or.inr ⟨himp, d, A_mid, rfl, ?_, ?_⟩
    · by_cases hdrop : ∃ i ∈ s.2, P.normal i ⬝ᵥ d ≠ 0 <;>
        [exact Or.inl ⟨hdrop, dite_eq_left hdrop⟩;
         exact Or.inr ⟨by simpa using hdrop, dite_eq_right hdrop⟩]
    · by_cases hrem : ∃ i ∈ A_mid, P.normal i ⬝ᵥ d ≠ 0
      · exact Or.inl ⟨hrem, houter.trans (ite_eq_left hrem)⟩
      · refine Or.inr ⟨by simpa using hrem, ?_⟩
        set y := s.1 + GeomHPolytope.activeSetStepLen P f s.1 d • d
        by_cases hy_pos : 0 < gradVec f y ⬝ᵥ d
        · refine Or.inl ⟨hy_pos, ?_⟩
          by_cases hadd : (P.activeFacets y \ A_mid).Nonempty <;>
            [exact Or.inl ⟨hadd,
              by rw [houter, ite_eq_right hrem, ite_eq_left hy_pos, dite_eq_left hadd]⟩;
             exact Or.inr ⟨hadd,
              by rw [houter, ite_eq_right hrem, ite_eq_left hy_pos, dite_eq_right hadd]⟩]
        · exact Or.inr ⟨le_of_not_gt hy_pos, by rw [houter, ite_eq_right hrem, ite_eq_right hy_pos]⟩
  · exact Or.inl ⟨himp, by rw [activeSetNext]; exact dite_eq_right himp⟩

/-- Every `some s'` output of `activeSetNext` from a valid state `(x, A)` satisfies
`GeomHPolytope.IsActiveSetStep P f s s'`. -/
theorem isActiveSetStep_of_activeSetNext_eq_some {F : Type*} [Fintype F] [DecidableEq F]
    {n : ℕ} {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} {rule : ActiveSetPivotRule P f}
    {s s' : (Fin n → ℝ) × Finset F} (_hs : s.1 ∈ P.carrier) (hsub : s.2 ⊆ P.activeFacets s.1)
    (hnext : activeSetNext rule s = some s') : GeomHPolytope.IsActiveSetStep P f s s' := by
  rcases activeSetNext_cases rule s with ⟨_, hnone⟩ | ⟨himp, _, A_mid, rfl, hmid, hres⟩
  · rw [hnone] at hnext; cases hnext
  · have hd := rule.chooseDir_spec s.1 s.2 himp
    have hmid_spec : (∃ i ∈ s.2, P.normal i ⬝ᵥ rule.chooseDir s.1 s.2 himp ≠ 0) ∧
        (∃ i ∈ s.2, P.normal i ⬝ᵥ rule.chooseDir s.1 s.2 himp < 0 ∧ A_mid = s.2.erase i) ∨
        (∀ i ∈ s.2, P.normal i ⬝ᵥ rule.chooseDir s.1 s.2 himp = 0) ∧ A_mid = s.2 := by
      rcases hmid with ⟨hdrop, rfl⟩ | ⟨hzero, rfl⟩
      · obtain ⟨hi, hne⟩ := rule.chooseDrop_spec s.1 s.2 _ hdrop
        exact Or.inl ⟨hdrop, _, hi, (hd.1.1 _ (hsub hi)).lt_of_ne hne, rfl⟩
      · exact Or.inr ⟨hzero, rfl⟩
    rw [GeomHPolytope.isActiveSetStep_iff]
    rcases hres with ⟨hrem, hsome⟩ | ⟨hzero, hres⟩
    · rw [hsome] at hnext; cases hnext; exact ⟨_, hd, A_mid, hmid_spec, Or.inl ⟨hrem, rfl⟩⟩
    · rcases hres with ⟨hy_pos, ⟨hadd, hsome⟩ | ⟨_, hnone⟩⟩ | ⟨hle, hsome⟩
      · rw [hsome] at hnext; cases hnext
        exact ⟨_, hd, A_mid, hmid_spec,
          Or.inr ⟨hzero, Or.inl ⟨hy_pos, _, rule.chooseAdd_spec _ A_mid hadd, rfl⟩⟩⟩
      · rw [hnone] at hnext; cases hnext
      · rw [hsome] at hnext; cases hnext
        exact ⟨_, hd, A_mid, hmid_spec, Or.inr ⟨hzero, Or.inr ⟨hle, rfl⟩⟩⟩

/-- On a valid state `(x, A)` of a bounded polytope with continuous gradient, `activeSetNext`
terminates (`= none`) if and only if `x` is a first-order critical point. -/
theorem activeSetNext_eq_none_iff {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ}
    (hbdd : Bornology.IsBounded P.carrier) (hcont : Continuous (gradVec f))
    (rule : ActiveSetPivotRule P f) {s : (Fin n → ℝ) × Finset F}
    (hs : s.1 ∈ P.carrier) (hsub : s.2 ⊆ P.activeFacets s.1) :
    activeSetNext rule s = none ↔ GeomHPolytope.IsCriticalPoint P f s.1 := by
  constructor
  · intro hnone
    rcases activeSetNext_cases rule s with ⟨hnimp, _⟩ | ⟨himp, _, A_mid, rfl, hmid, hres⟩
    · exact ⟨hs, Set.not_nonempty_iff_eq_empty.mp hnimp⟩
    · exfalso
      have hmid_sub : A_mid ⊆ s.2 := by
        rcases hmid with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Finset.erase_subset _ _; rfl]
      rcases hres with ⟨_, hsome⟩ | ⟨_, ⟨hy_pos, ⟨_, hsome⟩ | ⟨hnadd, _⟩⟩ | ⟨_, hsome⟩⟩
      · rw [hsome] at hnone; cases hnone
      · rw [hsome] at hnone; cases hnone
      · obtain ⟨j, hj, _⟩ := GeomHPolytope.exists_new_activeFacet_of_activeSetStepLen
          hbdd hcont hs (rule.chooseDir_spec s.1 s.2 himp).1 hy_pos
        exact hnadd ⟨j, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
          fun hmem ↦ (Finset.mem_sdiff.mp hj).2 (hsub (hmid_sub hmem))⟩⟩
      · rw [hsome] at hnone; cases hnone
  · rintro ⟨_, hemp⟩; rcases activeSetNext_cases rule s with ⟨_, hnone⟩ | ⟨himp, _⟩
    · exact hnone
    · rw [hemp] at himp; exact absurd himp Set.not_nonempty_empty

/-- Execute at most `k` iterations of the active-set method under pivot rule `rule` starting
from initial state `s`, returning the non-empty list of visited `(x, A)` states. -/
noncomputable def activeSetRun {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ}
    (rule : ActiveSetPivotRule P f) :
    ℕ → (Fin n → ℝ) × Finset F → List ((Fin n → ℝ) × Finset F)
  | 0, s => [s]
  | k + 1, s =>
    match activeSetNext rule s with | none => [s] | some s' => s :: activeSetRun rule k s'

@[simp] lemma activeSetRun_zero {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} (rule : ActiveSetPivotRule P f)
    (s : (Fin n → ℝ) × Finset F) : activeSetRun rule 0 s = [s] := by rfl

lemma activeSetRun_succ {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} (rule : ActiveSetPivotRule P f)
    (k : ℕ) (s : (Fin n → ℝ) × Finset F) : activeSetRun rule (k + 1) s =
    match activeSetNext rule s with | none => [s] | some s' => s :: activeSetRun rule k s' := by
  rfl

@[simp] lemma head?_activeSetRun {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} (rule : ActiveSetPivotRule P f)
    (k : ℕ) (s : (Fin n → ℝ) × Finset F) : (activeSetRun rule k s).head? = some s := by
  cases k <;> [rfl; (rw [activeSetRun_succ]; cases activeSetNext rule s <;> rfl)]

@[simp] lemma activeSetRun_ne_nil {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} (rule : ActiveSetPivotRule P f)
    (k : ℕ) (s : (Fin n → ℝ) × Finset F) : activeSetRun rule k s ≠ [] := by
  intro h; have h' := head?_activeSetRun rule k s; rw [h] at h'; simp at h'

/-- Any finite trajectory generated by `activeSetRun` from a valid initial state `(x, A)`
with `x ∈ P.carrier` and `A ⊆ P.activeFacets x` is a valid
`PaperLib.GeomHPolytope.IsActiveSetTrace`. -/
theorem isActiveSetTrace_of_pivotRule {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ}
    (hbdd : Bornology.IsBounded P.carrier) (hcont : Continuous (gradVec f))
    (rule : ActiveSetPivotRule P f) (k : ℕ) (s : (Fin n → ℝ) × Finset F)
    (hs : s.1 ∈ P.carrier) (hsub : s.2 ⊆ P.activeFacets s.1) :
    GeomHPolytope.IsActiveSetTrace P f (activeSetRun rule k s) := by
  induction k generalizing s with
  | zero => exact GeomHPolytope.IsActiveSetTrace.singleton s
  | succ k ih =>
    rw [activeSetRun_succ]; cases hnext : activeSetNext rule s with
    | none => exact GeomHPolytope.IsActiveSetTrace.singleton s
    | some s' =>
      dsimp only
      have hstep := isActiveSetStep_of_activeSetNext_eq_some hs hsub hnext
      have htail := ih s' (hstep.mem_carrier hbdd hcont hs) (hstep.subset_activeFacets hs hsub)
      cases hrun : activeSetRun rule k s' with
      | nil => exact absurd hrun (activeSetRun_ne_nil rule k s')
      | cons s'' L =>
        have hhead := head?_activeSetRun rule k s'
        rw [hrun, List.head?_cons, Option.some.injEq] at hhead; subst hhead; rw [hrun] at htail
        exact GeomHPolytope.IsActiveSetTrace.cons hstep htail

private def StateLt {F : Type*} {n : ℕ} (f : (Fin n → ℝ) → ℝ) (s s' : (Fin n → ℝ) × Finset F) :
    Prop := f s.1 < f s'.1 ∨ (s'.1 = s.1 ∧ s'.2.card < s.2.card)

private lemma stateLt_irrefl {F : Type*} {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (s : (Fin n → ℝ) × Finset F) : ¬ StateLt f s s := by simp [StateLt]

private lemma stateLt_trans {F : Type*} {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    {s₁ s₂ s₃ : (Fin n → ℝ) × Finset F} (h₁₂ : StateLt f s₁ s₂) (h₂₃ : StateLt f s₂ s₃) :
    StateLt f s₁ s₃ := by
  rcases h₁₂ with hlt₁ | ⟨heq₁, hcard₁⟩ <;> rcases h₂₃ with hlt₂ | ⟨heq₂, hcard₂⟩
  · exact Or.inl (hlt₁.trans hlt₂)
  · rw [← heq₂] at hlt₁; exact Or.inl hlt₁
  · rw [heq₁] at hlt₂; exact Or.inl hlt₂
  · exact Or.inr ⟨heq₂.trans heq₁, hcard₂.trans hcard₁⟩

private lemma isActiveSetTrace_mem_and_pairwise {F : Type*} [Fintype F] [DecidableEq F]
    {n : ℕ} {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ}
    (hbdd : Bornology.IsBounded P.carrier) (hf : Differentiable ℝ f)
    (hcont : Continuous (gradVec f)) {L : List ((Fin n → ℝ) × Finset F)}
    (hL : GeomHPolytope.IsActiveSetTrace P f L)
    (hhead : ∀ s ∈ L.head?, s.1 ∈ P.carrier ∧ s.2 ⊆ P.activeFacets s.1) :
    (∀ s ∈ L, s.1 ∈ P.carrier ∧ s.2 ⊆ P.activeFacets s.1) ∧ L.Pairwise (StateLt f) := by
  induction hL with
  | singleton s =>
    refine ⟨fun u hu ↦ ?_, by simp⟩
    simp only [List.mem_singleton] at hu; subst hu; exact hhead u rfl
  | cons hstep _ ih =>
    have hs := hhead _ rfl
    have hs' := And.intro (hstep.mem_carrier hbdd hcont hs.1) (hstep.subset_activeFacets hs.1 hs.2)
    obtain ⟨hmem_tail, hpair_tail⟩ := ih (fun u hu ↦ by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu; subst hu; exact hs')
    have hss' := Or.elim (hstep.lex_progress hbdd hf hcont hs.1) Or.inr Or.inl
    refine ⟨fun u hu ↦ ?_, List.pairwise_cons.mpr ⟨fun u hu ↦ ?_, hpair_tail⟩⟩
    · rcases List.mem_cons.mp hu with rfl | hu' <;> [exact hs; exact hmem_tail u hu']
    · rcases List.mem_cons.mp hu with rfl | hu'
      · exact hss'
      · exact stateLt_trans f hss' ((List.pairwise_cons.mp hpair_tail).1 u hu')

private lemma activeSetRun_eq_of_next {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ}
    {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ} (rule : ActiveSetPivotRule P f) :
    ∀ (L : List ((Fin n → ℝ) × Finset F)) (s₀ : (Fin n → ℝ) × Finset F), L.head? = some s₀ →
      (∀ k : ℕ, (hk : k + 1 < L.length) → activeSetNext rule L[k] = some L[k + 1]) →
      activeSetRun rule (L.length - 1) s₀ = L
  | [], _, hhead, _ => by simp at hhead
  | [s], s₀, hhead, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; cases hhead; rfl
  | s :: s' :: L, s₀, hhead, hnext => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; cases hhead
    have h0 : activeSetNext rule s = some s' := hnext 0 (by simp)
    have htail := activeSetRun_eq_of_next rule (s' :: L) s' rfl fun k hk ↦
      hnext (k + 1) (by simpa using hk)
    simp only [List.length_cons, Nat.add_sub_cancel] at htail ⊢
    simp only [activeSetRun_succ, h0, htail]

/-- Every finite relational trace `L` of `PaperLib.GeomHPolytope.IsActiveSetTrace` starting from
a valid state `(x₀, A₀)` (`x₀ ∈ P.carrier`, `A₀ ⊆ P.activeFacets x₀`) is realized by
`activeSetRun` for some deterministic `ActiveSetPivotRule P f`. -/
theorem exists_activeSetPivotRule_of_isActiveSetTrace {F : Type*} [Fintype F] [DecidableEq F]
    {n : ℕ} {P : _root_.GeomHPolytope F n} {f : (Fin n → ℝ) → ℝ}
    (hbdd : Bornology.IsBounded P.carrier) (hf : Differentiable ℝ f)
    (hcont : Continuous (gradVec f)) {L : List ((Fin n → ℝ) × Finset F)}
    (hL : GeomHPolytope.IsActiveSetTrace P f L)
    (hhead : ∀ s ∈ L.head?, s.1 ∈ P.carrier ∧ s.2 ⊆ P.activeFacets s.1) :
    ∃ rule : ActiveSetPivotRule P f,
      ∀ s₀, L.head? = some s₀ → activeSetRun rule (L.length - 1) s₀ = L := by
  classical
  obtain ⟨hmem_all, hpair⟩ := isActiveSetTrace_mem_and_pairwise hbdd hf hcont hL hhead
  have hnodup : L.Nodup := List.Pairwise.imp (R := StateLt f) (S := (· ≠ ·))
    (fun hab heq ↦ stateLt_irrefl f _ (heq ▸ hab)) hpair
  choose dOf hdOf amidOf hamidOf using (fun k : Fin (L.length - 1) ↦
    GeomHPolytope.isActiveSetStep_iff.mp (hL.step_getElem k.1 (by omega)))
  have hdrop_ex : ∀ {x : Fin n → ℝ} {A : Finset F} {d : Fin n → ℝ},
      (∃ k : Fin (L.length - 1), L[k.1] = (x, A) ∧ dOf k = d) →
      (∃ i ∈ A, P.normal i ⬝ᵥ d ≠ 0) → ∃ i ∈ A, P.normal i ⬝ᵥ d ≠ 0 ∧
        ∀ k : Fin (L.length - 1), L[k.1] = (x, A) → dOf k = d → amidOf k = A.erase i := by
    intro x A d ⟨k, hLk, hdk⟩ hdrop
    rcases (hamidOf k).1 with ⟨_, i, hi, hilt, heq⟩ | ⟨hzero, _⟩
    · refine ⟨i, ?_, hdk ▸ hilt.ne, fun k' hLk' _ ↦ ?_⟩
      · rw [hLk] at hi; exact hi
      · have hfin : (⟨k'.1, by omega⟩ : Fin L.length) = ⟨k.1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) (hLk'.trans hLk.symm)
        obtain rfl : k' = k := Fin.ext (Fin.mk.inj hfin); rw [hLk] at heq; exact heq
    · obtain ⟨i, hi, hne⟩ := hdrop; exact absurd (hzero i (hLk ▸ hi)) (hdk ▸ hne)
  have hf_mono : ∀ a b : ℕ, a ≤ b → (ha : a < L.length) → (hb : b < L.length) →
      f L[a].1 ≤ f L[b].1 := fun a b hab ha hb ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rcases (List.pairwise_iff_getElem.mp hpair) a b ha hb hlt with hlt' | ⟨heq', _⟩ <;>
        [exact hlt'.le; rw [heq']]
  have hadd_ex : ∀ {y : Fin n → ℝ} {A : Finset F},
      (∃ k : Fin (L.length - 1), (∀ i ∈ amidOf k, P.normal i ⬝ᵥ dOf k = 0) ∧
        L[k.1].1 + GeomHPolytope.activeSetStepLen P f L[k.1].1 (dOf k) • dOf k = y ∧
        amidOf k = A ∧ 0 < gradVec f y ⬝ᵥ dOf k) → ∃ j ∈ P.activeFacets y \ A,
        ∀ k : Fin (L.length - 1), (∀ i ∈ amidOf k, P.normal i ⬝ᵥ dOf k = 0) →
          L[k.1].1 + GeomHPolytope.activeSetStepLen P f L[k.1].1 (dOf k) • dOf k = y →
          amidOf k = A → 0 < gradVec f y ⬝ᵥ dOf k → L[k.1 + 1] = (y, insert j A) := by
    intro y A ⟨k, hrem_k, hy_k, hamid_k, hpos_k⟩
    have hy_step : ∀ m : Fin (L.length - 1), (∀ i ∈ amidOf m, P.normal i ⬝ᵥ dOf m = 0) →
        L[m.1].1 + GeomHPolytope.activeSetStepLen P f L[m.1].1 (dOf m) • dOf m = y →
        0 < gradVec f y ⬝ᵥ dOf m → L[m.1 + 1].1 = y ∧ f L[m.1].1 < f y := fun m hm hym hposm ↦ by
      rcases (hamidOf m).2 with ⟨⟨i, hi, hne'⟩, _⟩ | ⟨_, hm_next⟩
      · exact absurd (hm i hi) hne'
      · dsimp only at hm_next
        have hltm := GeomHPolytope.lt_of_activeSetStepLen hbdd hf hcont
          (hmem_all L[m.1] (List.getElem_mem _)).1 (hdOf m).1
        rw [hym] at hm_next hltm
        rcases hm_next with ⟨_, _, _, hm_eq⟩ | ⟨hlem, _⟩ <;>
          [exact ⟨by rw [hm_eq], hltm⟩; exact absurd hposm hlem.not_gt]
    rcases (hamidOf k).2 with ⟨⟨i, hi, hne⟩, _⟩ | ⟨_, hnext_k⟩
    · exact absurd (hrem_k i hi) hne
    · dsimp only at hnext_k; rw [hy_k] at hnext_k
      rcases hnext_k with ⟨_, j, hj, hLnext⟩ | ⟨hle, _⟩
      · refine ⟨j, hamid_k ▸ hj, fun k' hrem_k' hy_k' _hamid_k' hpos_k' ↦ ?_⟩
        have hk_eq : k' = k := by
          by_contra hne
          obtain ⟨hyk, _⟩ := hy_step k hrem_k hy_k hpos_k
          obtain ⟨hyk', _⟩ := hy_step k' hrem_k' hy_k' hpos_k'
          rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
          · have h1 := hf_mono (k'.1 + 1) k.1 hlt (by omega) (by omega); rw [hyk'] at h1; linarith
          · have h1 := hf_mono (k.1 + 1) k'.1 hgt (by omega) (by omega); rw [hyk] at h1; linarith
        subst hk_eq; rwa [hamid_k] at hLnext
      · exact absurd hpos_k hle.not_gt
  let rule : ActiveSetPivotRule P f :=
    { chooseDir := fun x A himp ↦ if h : ∃ k : Fin (L.length - 1), L[k.1] = (x, A) then
        dOf (Classical.choose h) else
        Classical.choose (GeomHPolytope.exists_isMaxZeroImprovingDir P f x A himp)
      chooseDir_spec := fun x A himp ↦ by
        split_ifs with h
        · have hLk := Classical.choose_spec h; have hk := hdOf (Classical.choose h); rwa [hLk] at hk
        · exact Classical.choose_spec (GeomHPolytope.exists_isMaxZeroImprovingDir P f x A himp)
      chooseDrop := fun x A d hdrop ↦ if h : ∃ k : Fin (L.length - 1), L[k.1] = (x, A) ∧ dOf k = d
        then Classical.choose (hdrop_ex h hdrop) else Classical.choose hdrop
      chooseDrop_spec := fun x A d hdrop ↦ by
        split_ifs with h
        · exact ⟨(Classical.choose_spec (hdrop_ex h hdrop)).1,
            (Classical.choose_spec (hdrop_ex h hdrop)).2.1⟩
        · exact Classical.choose_spec hdrop
      chooseAdd := fun y A hadd ↦ if h : ∃ k : Fin (L.length - 1),
          (∀ i ∈ amidOf k, P.normal i ⬝ᵥ dOf k = 0) ∧
          L[k.1].1 + GeomHPolytope.activeSetStepLen P f L[k.1].1 (dOf k) • dOf k = y ∧
          amidOf k = A ∧ 0 < gradVec f y ⬝ᵥ dOf k
        then Classical.choose (hadd_ex h) else Classical.choose hadd
      chooseAdd_spec := fun y A hadd ↦ by
        split_ifs with h
        · exact (Classical.choose_spec (hadd_ex h)).1
        · exact Classical.choose_spec hadd }
  refine ⟨rule, fun s₀ hhead₀ ↦ activeSetRun_eq_of_next rule L s₀ hhead₀ fun k hk ↦ ?_⟩
  let kf : Fin (L.length - 1) := ⟨k, by omega⟩
  rcases activeSetNext_cases rule L[k] with ⟨hnimp, _⟩ | ⟨himp, _, A_mid, rfl, hmid, hres⟩
  · exact absurd ⟨dOf kf, (hdOf kf).1⟩ hnimp
  · have hd_eq : rule.chooseDir L[k].1 L[k].2 himp = dOf kf := by
      dsimp only [rule]; split_ifs with h
      · have hfin : (⟨(Classical.choose h).1, by omega⟩ : Fin L.length) = ⟨kf.1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) (Classical.choose_spec h)
        exact congrArg dOf (Fin.ext (Fin.mk.inj hfin))
      · exact absurd ⟨kf, rfl⟩ h
    have hamid_eq : A_mid = amidOf kf := by
      rcases hmid with ⟨hdrop, rfl⟩ | ⟨hndrop, rfl⟩
      · have hex : ∃ m : Fin (L.length - 1), L[m.1] = (L[k].1, L[k].2) ∧ dOf m = dOf kf :=
          ⟨kf, rfl, rfl⟩
        have hch : rule.chooseDrop L[k].1 L[k].2 (dOf kf) (hd_eq ▸ hdrop) =
            Classical.choose (hdrop_ex hex (hd_eq ▸ hdrop)) := by
          dsimp only [rule]; split_ifs with h <;> [rfl; exact absurd hex h]
        simp_rw [hd_eq, hch]
        exact ((Classical.choose_spec (hdrop_ex hex (hd_eq ▸ hdrop))).2.2 kf rfl rfl).symm
      · rcases (hamidOf kf).1 with ⟨⟨i, hi, hne⟩, _⟩ | ⟨_, hamid⟩ <;>
          [exact absurd (hd_eq ▸ hndrop i hi) hne; exact hamid.symm]
    rcases hres with ⟨hrem, hsome⟩ | ⟨hzero, hres⟩
    · rcases (hamidOf kf).2 with ⟨_, hnext⟩ | ⟨hzero', _⟩
      · rw [hsome, hamid_eq, hnext]
      · exact absurd (hamid_eq ▸ hd_eq ▸ hrem) (by simpa using hzero')
    · rcases (hamidOf kf).2 with ⟨hrem', _⟩ | ⟨hzero', hnext⟩
      · exact absurd (hamid_eq ▸ hd_eq ▸ hrem') (by simpa using hzero)
      · dsimp only at hnext hres ⊢
        set y := L[k].1 + GeomHPolytope.activeSetStepLen P f L[k].1 (dOf kf) • dOf kf
        have hy_eq : L[k].1 + GeomHPolytope.activeSetStepLen P f L[k].1
            (rule.chooseDir L[k].1 L[k].2 himp) • rule.chooseDir L[k].1 L[k].2 himp = y := by
          rw [hd_eq]
        rcases hres with ⟨hy_pos, ⟨hadd, hsome⟩ | ⟨hnadd, _⟩⟩ | ⟨hle, hsome⟩
        · have hy_pos' : 0 < gradVec f y ⬝ᵥ dOf kf := by rwa [← hy_eq, ← hd_eq]
          rcases hnext with ⟨_, j, hj, hLnext⟩ | ⟨hle', _⟩
          · have hex : ∃ m : Fin (L.length - 1), (∀ i ∈ amidOf m, P.normal i ⬝ᵥ dOf m = 0) ∧
                L[m.1].1 + GeomHPolytope.activeSetStepLen P f L[m.1].1 (dOf m) • dOf m = y ∧
                amidOf m = amidOf kf ∧ 0 < gradVec f y ⬝ᵥ dOf m := ⟨kf, hzero', rfl, rfl, hy_pos'⟩
            have hch : rule.chooseAdd y (amidOf kf) ⟨j, hj⟩ =
                Classical.choose (hadd_ex hex) := by
              dsimp only [rule]; split_ifs with h <;> [rfl; exact absurd hex h]
            rw [hsome]; simp_rw [hy_eq, hamid_eq]
            rw [hch, ← (Classical.choose_spec (hadd_ex hex)).2 kf hzero' rfl rfl hy_pos', hLnext]
          · exact absurd hy_pos' hle'.not_gt
        · rcases hnext with ⟨_, j, hj, _⟩ | ⟨hle', _⟩ <;>
            [exact absurd ⟨j, hy_eq ▸ hamid_eq ▸ hj⟩ hnadd;
             exact absurd (by rwa [← hy_eq, ← hd_eq] : 0 < gradVec f y ⬝ᵥ dOf kf) hle'.not_gt]
        · rcases hnext with ⟨hy_pos', _⟩ | ⟨_, hLnext⟩ <;>
            [exact absurd (by rwa [hy_eq, hd_eq] :
              0 < gradVec f (L[k].1 +
                GeomHPolytope.activeSetStepLen P f L[k].1 _ • _) ⬝ᵥ _) hle.not_gt;
             rw [hsome, hy_eq, hamid_eq, hLnext]]

end PivotRules

section Benchmarks

private lemma unitCube_two_activeFacets_zero :
    (GeomHPolytope.unitCube 2).activeFacets 0 = {(0, true), (1, true)} := by
  ext ⟨i, b⟩; rcases i with ⟨_ | _ | _, hi⟩ <;> cases b <;> simp; omega

private lemma unitCube_two_activeFacets_e0 :
    (GeomHPolytope.unitCube 2).activeFacets ![1, 0] = {(0, false), (1, true)} := by
  ext ⟨i, b⟩; rcases i with ⟨_ | _ | _, hi⟩ <;> cases b <;> simp; omega

private lemma unitCube_two_activeFacets_one :
    (GeomHPolytope.unitCube 2).activeFacets (fun _ : Fin 2 ↦ 1) = {(0, false), (1, false)} := by
  ext ⟨i, b⟩; rcases i with ⟨_ | _ | _, hi⟩ <;> cases b <;> simp; omega

/-- Non-vacuity benchmark: `ActiveSetPivotRule` is inhabited on `unitCube 2` with linear
objective `x ↦ x 0 + x 1`. -/
theorem unitCube_two_pivotRule_nonempty :
    Nonempty (ActiveSetPivotRule (GeomHPolytope.unitCube 2)
      (fun x ↦ (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x)) := nonempty_activeSetPivotRule _ _

/-- Concrete improving step from `(0, 0)` to `(1, 0)` on `unitCube 2` for `x ↦ x 0 + x 1`. -/
theorem unitCube_two_step_from_zero :
    GeomHPolytope.IsActiveSetStep (GeomHPolytope.unitCube 2) (fun x ↦ (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x)
      (0, (GeomHPolytope.unitCube 2).activeFacets 0)
      (![1, 0], (GeomHPolytope.unitCube 2).activeFacets ![1, 0]) := by
  classical
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x
  let d : Fin 2 → ℝ := ![1, 0]
  have hd_feas : d ∈ GeomHPolytope.feasibleDirs (GeomHPolytope.unitCube 2) 0 := by
    rw [GeomHPolytope.mem_feasibleDirs_iff, unitCube_two_activeFacets_zero]; rintro ⟨i, b⟩ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [dotProduct, d]
  have hd_pos : 0 < gradVec f 0 ⬝ᵥ d := by dsimp only [f, d]; rw [gradVec_linear]; simp [dotProduct]
  have hzero_d : GeomHPolytope.zeroActiveCount (GeomHPolytope.unitCube 2)
      ((GeomHPolytope.unitCube 2).activeFacets 0) d = 1 := by
    rw [GeomHPolytope.zeroActiveCount_def, unitCube_two_activeFacets_zero]
    have h0 : ¬ ((GeomHPolytope.unitCube 2).normal (0, true) ⬝ᵥ d = 0) := by simp [dotProduct, d]
    have h1 : (GeomHPolytope.unitCube 2).normal (1, true) ⬝ᵥ d = 0 := by simp [dotProduct, d]
    rw [Finset.filter_insert, Finset.filter_singleton]; split_ifs; simp
  have hd_max : GeomHPolytope.IsMaxZeroImprovingDir (GeomHPolytope.unitCube 2) f 0
      ((GeomHPolytope.unitCube 2).activeFacets 0) d := by
    refine ⟨⟨hd_feas, hd_pos⟩, fun d' hd' ↦ ?_⟩
    rw [hzero_d, GeomHPolytope.zeroActiveCount_def, unitCube_two_activeFacets_zero,
      Finset.filter_insert, Finset.filter_singleton]
    split_ifs with h0 h1
    · have h0' : d' 0 = 0 := by simpa [dotProduct] using h0
      have h1' : d' 1 = 0 := by simpa [dotProduct] using h1
      exact absurd (funext fun i ↦ by fin_cases i <;> [exact h0'; exact h1'])
        (GeomHPolytope.ne_zero_of_mem_improvingDirs hd')
    · simp
    · simp
    · decide
  have hstep_len : GeomHPolytope.activeSetStepLen (GeomHPolytope.unitCube 2) f 0 d = 1 := by
    rw [GeomHPolytope.activeSetStepLen_def]
    set S : Set ℝ := {μ : ℝ | 0 ≤ μ ∧ ((0 : Fin 2 → ℝ) + μ • d ∉
      (GeomHPolytope.unitCube 2).carrier ∨ gradVec f ((0 : Fin 2 → ℝ) + μ • d) ⬝ᵥ d ≤ 0)}
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      (le_csInf ⟨2, by norm_num, Or.inl fun hmem ↦ ?_⟩ fun μ ⟨h0, hcond⟩ ↦ ?_)
    · have hbddS : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
      have hmemS : (1 + ε / 2 : ℝ) ∈ S := ⟨by positivity, Or.inl fun hmem ↦ by
        rw [GeomHPolytope.mem_unitCube_carrier_iff] at hmem
        have h := (hmem 0).2; simp [d] at h; linarith⟩
      exact (csInf_le hbddS hmemS).trans_lt (by linarith)
    · rw [GeomHPolytope.mem_unitCube_carrier_iff] at hmem; have h := (hmem 0).2; simp [d] at h
    · by_contra hlt; have hμ1 : μ < 1 := lt_of_not_ge hlt
      rcases hcond with hnot | hle
      · exact hnot (GeomHPolytope.mem_unitCube_carrier_iff.mpr fun i ↦ by
          fin_cases i <;> [simpa [d] using ⟨h0, hμ1.le⟩; simp [d]])
      · have hg : gradVec f ((0 : Fin 2 → ℝ) + μ • d) ⬝ᵥ d = 1 := by
          dsimp only [f, d]; rw [gradVec_linear]; simp [dotProduct]
        linarith
  rw [GeomHPolytope.isActiveSetStep_iff]
  have hdrop : ∃ i ∈ (GeomHPolytope.unitCube 2).activeFacets 0,
      (GeomHPolytope.unitCube 2).normal i ⬝ᵥ d ≠ 0 :=
    ⟨(0, true), by rw [unitCube_two_activeFacets_zero]; simp, by simp [dotProduct, d]⟩
  have hmid_eq : ({(1, true)} : Finset (Fin 2 × Bool)) =
      ((GeomHPolytope.unitCube 2).activeFacets 0).erase (0, true) := by
    rw [unitCube_two_activeFacets_zero]; decide
  refine ⟨d, hd_max, {(1, true)}, Or.inl ⟨hdrop, (0, true),
      by rw [unitCube_two_activeFacets_zero]; simp, by simp [dotProduct, d], hmid_eq⟩,
    Or.inr ⟨by simp [dotProduct, d], ?_⟩⟩
  have hy : (0 : Fin 2 → ℝ) +
      GeomHPolytope.activeSetStepLen (GeomHPolytope.unitCube 2) f 0 d • d = ![1, 0] := by
    rw [hstep_len, funext_iff, Fin.forall_fin_two]; simp [d]
  dsimp only; rw [hy]
  exact Or.inl ⟨by dsimp only [f, d]; rw [gradVec_linear]; simp [dotProduct],
    (0, false), by rw [Finset.mem_sdiff, unitCube_two_activeFacets_e0]; simp,
    by rw [unitCube_two_activeFacets_e0]⟩

/-- Critical point attainment at `(1, 1)` on `unitCube 2` for `x ↦ x 0 + x 1`. -/
theorem unitCube_two_isCriticalPoint_one :
    GeomHPolytope.IsCriticalPoint (GeomHPolytope.unitCube 2)
      (fun x ↦ (![1, 1] : Fin 2 → ℝ) ⬝ᵥ x) (fun _ : Fin 2 ↦ 1) := by
  rw [GeomHPolytope.isCriticalPoint_iff_forall_dotProduct_nonpos]
  refine ⟨GeomHPolytope.mem_unitCube_carrier_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun d hd ↦ ?_⟩
  rw [GeomHPolytope.mem_feasibleDirs_iff, unitCube_two_activeFacets_one] at hd
  have h0 : d 0 ≤ 0 := by simpa [dotProduct, Pi.single_apply] using hd (0, false) (by simp)
  have h1 : d 1 ≤ 0 := by simpa [dotProduct, Pi.single_apply] using hd (1, false) (by simp)
  rw [gradVec_linear]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  linarith

end Benchmarks
end PaperLib.Optimization
