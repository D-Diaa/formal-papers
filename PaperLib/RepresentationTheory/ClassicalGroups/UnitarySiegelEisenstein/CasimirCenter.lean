module

public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basis
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Lie.Classical
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Matrix.Single

/-!
# Center and Quadratic Casimir Element of `U(gl_N(K))`

We construct the linear trace central element and quadratic Casimir element inside the center
`Subalgebra.center K (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K))` of `U(gl_N(K))`
and establish their spectral theory on parabolic evaluation functionals, highest-weight vectors,
and concrete `gl_N(K)`-modules.

## Main definitions

* `PaperLib.UnitarySiegelEisenstein.glUEA`: the universal enveloping algebra `U(gl_N(K))`.
* `PaperLib.UnitarySiegelEisenstein.glUnit` and `PaperLib.UnitarySiegelEisenstein.ueaUnit`:
  standard matrix units `E_{ij}` in `gl_N(K)` and their images in `U(gl_N(K))`.
* `PaperLib.UnitarySiegelEisenstein.glTraceCentral` and
  `PaperLib.UnitarySiegelEisenstein.glCasimir`: the linear trace central element and quadratic
  Casimir element in `U(gl_N(K))`, packaged in `Subalgebra.center K (glUEA N K)` as
  `glTraceCenterElem` and `glCasimirCenterElem`.
* `PaperLib.UnitarySiegelEisenstein.casimirPolyEval`: the algebra homomorphism evaluating
  polynomials at `glCasimirCenterElem N K` inside the center of `U(gl_N(K))`.
* `PaperLib.UnitarySiegelEisenstein.casimirEigenvalue` and
  `PaperLib.UnitarySiegelEisenstein.highestWeightCasimirEigenvalue`: quadratic Casimir eigenvalue
  formulas for parabolic evaluation functionals and highest-weight vectors.
* `PaperLib.UnitarySiegelEisenstein.TraceCharModule`: one-dimensional `gl_N(K)`-modules afforded
  by a scalar multiple of the matrix trace character.

## Main results

* `PaperLib.UnitarySiegelEisenstein.glTraceCentral_mem_center` and
  `PaperLib.UnitarySiegelEisenstein.glCasimir_mem_center`: unconditional centrality in
  `U(gl_N(K))`.
* `PaperLib.UnitarySiegelEisenstein.glCasimir_eq_parabolic_normal_form` and
  `PaperLib.UnitarySiegelEisenstein.glCasimir_eq_highestWeight_normal_form`: upper-left and
  upper-right normal-form decompositions of the quadratic Casimir element.
* `PaperLib.UnitarySiegelEisenstein.eval_glCasimir_apply`,
  `PaperLib.UnitarySiegelEisenstein.eval_casimirPolyEval_apply`,
  `PaperLib.UnitarySiegelEisenstein.glCasimir_apply_of_highestWeight`,
  `PaperLib.UnitarySiegelEisenstein.casimirPolyEval_apply_of_highestWeight`, and
  `PaperLib.UnitarySiegelEisenstein.casimirPolyEval_apply_of_trivial_action`: exact scalar action
  of central Casimir polynomials on parabolic evaluation functionals, highest-weight vectors, and
  trivial modules.
* `PaperLib.UnitarySiegelEisenstein.TraceCharModule.casimirPolyEval_apply`: exact action of
  central Casimir polynomials on one-dimensional trace character modules.

## References

* James E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
  Springer-Verlag, New York, 1972 (DOI: `10.1007/978-1-4612-6398-2`).
* Roger Howe, *Remarks on Classical Invariant Theory*, 1989
  (DOI: `10.1090/s0002-9947-1989-0986027-x`).

All results are proved unconditionally under standard Lean axioms.
-/

namespace PaperLib.UnitarySiegelEisenstein

public section

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix

/-! ### Section 1: Matrix units in `gl_N(K)` and the center of `U(gl_N(K))` -/

/-- The universal enveloping algebra `U(gl_N(K))` of the general linear Lie algebra
`Matrix (Fin N) (Fin N) K`. -/
abbrev glUEA (N : ℕ) (K : Type*) [CommRing K] : Type _ :=
  UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)

/-- The standard matrix unit `E_{ij}` in `gl_N(K)` with entry `1` at `(i, j)` and `0` elsewhere. -/
def glUnit (N : ℕ) (K : Type*) [CommRing K] (i j : Fin N) : Matrix (Fin N) (Fin N) K :=
  Matrix.single i j (1 : K)

/-- Unfolding lemma for `glUnit`. -/
theorem glUnit_def (N : ℕ) (K : Type*) [CommRing K] (i j : Fin N) :
    glUnit N K i j = Matrix.single i j (1 : K) := by rfl

/-- Entrywise evaluation of `glUnit`. -/
@[simp]
theorem glUnit_apply {N : ℕ} {K : Type*} [CommRing K] (i j a b : Fin N) :
    glUnit N K i j a b = if i = a ∧ j = b then 1 else 0 := by
  rw [glUnit_def, Matrix.single_apply]

/-- Product of two matrix units with matching inner index. -/
theorem glUnit_mul_glUnit_same {N : ℕ} {K : Type*} [CommRing K] (i j l : Fin N) :
    glUnit N K i j * glUnit N K j l = glUnit N K i l := by
  rw [glUnit_def, glUnit_def, glUnit_def, Matrix.single_mul_single_same, one_mul]

/-- Product of two matrix units with mismatching inner index. -/
theorem glUnit_mul_glUnit_of_ne {N : ℕ} {K : Type*} [CommRing K]
    (i j k l : Fin N) (h : j ≠ k) :
    glUnit N K i j * glUnit N K k l = 0 := by
  rw [glUnit_def, glUnit_def, Matrix.single_mul_single_of_ne (1 : K) i j k h (1 : K)]

/-- General product formula for standard matrix units. -/
theorem glUnit_mul_glUnit {N : ℕ} {K : Type*} [CommRing K] (i j k l : Fin N) :
    glUnit N K i j * glUnit N K k l = if j = k then glUnit N K i l else 0 := by
  split_ifs with h
  · subst h
    exact glUnit_mul_glUnit_same i j l
  · exact glUnit_mul_glUnit_of_ne i j k l h

/-- Standard Lie bracket identity `[E_{ij}, E_{kl}] = δ_{jk} E_{il} - δ_{li} E_{kj}` in
`gl_N(K)`. -/
theorem glUnit_lie {N : ℕ} {K : Type*} [CommRing K] (i j k l : Fin N) :
    ⁅glUnit N K i j, glUnit N K k l⁆ =
      (if j = k then glUnit N K i l else 0) - (if l = i then glUnit N K k j else 0) := by
  simp [glUnit_def]

/-- Lie bracket of transposed matrix units `[E_{ij}, E_{ji}] = E_{ii} - E_{jj}`. -/
theorem glUnit_lie_self_transpose {N : ℕ} {K : Type*} [CommRing K] (i j : Fin N) :
    ⁅glUnit N K i j, glUnit N K j i⁆ = glUnit N K i i - glUnit N K j j := by
  simp [glUnit_lie]

/-- Expansion of any `N × N` matrix in the basis of standard matrix units `glUnit N K i j`. -/
theorem eq_sum_glUnit {N : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin N) (Fin N) K) :
    A = ∑ i : Fin N, ∑ j : Fin N, A i j • glUnit N K i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [glUnit_def, Matrix.smul_single, smul_eq_mul, mul_one]

/-- The standard matrix units span `Matrix (Fin N) (Fin N) K` over `K`. -/
theorem span_glUnit (N : ℕ) (K : Type*) [CommRing K] :
    Submodule.span K (Set.range fun p : Fin N × Fin N => glUnit N K p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  rw [eq_sum_glUnit A]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨(i, j), rfl⟩

/-- The canonical image `ι(E_{ij})` of a matrix unit in the universal enveloping algebra
`glUEA N K`. -/
noncomputable def ueaUnit (N : ℕ) (K : Type*) [CommRing K] (i j : Fin N) : glUEA N K :=
  UniversalEnvelopingAlgebra.ι K (glUnit N K i j)

/-- Unfolding lemma for `ueaUnit`. -/
theorem ueaUnit_def (N : ℕ) (K : Type*) [CommRing K] (i j : Fin N) :
    ueaUnit N K i j = UniversalEnvelopingAlgebra.ι K (glUnit N K i j) := by rfl

/-- Commutator identity for matrix units inside `U(gl_N(K))`. -/
theorem ueaUnit_lie {N : ℕ} {K : Type*} [CommRing K] (i j k l : Fin N) :
    ⁅ueaUnit N K i j, ueaUnit N K k l⁆ =
      (if j = k then ueaUnit N K i l else 0) - (if l = i then ueaUnit N K k j else 0) := by
  rw [ueaUnit_def, ueaUnit_def, ← LieHom.map_lie, glUnit_lie, map_sub]
  split_ifs <;> simp [ueaUnit_def]

/-- Commutator of transposed generators in `U(gl_N(K))`. -/
theorem ueaUnit_mul_sub_mul {N : ℕ} {K : Type*} [CommRing K] (i j : Fin N) :
    ueaUnit N K i j * ueaUnit N K j i - ueaUnit N K j i * ueaUnit N K i j =
      ueaUnit N K i i - ueaUnit N K j j := by
  rw [← LieRing.of_associative_ring_bracket, ueaUnit_lie]
  simp

/-- Reordering `e_{ji} e_{ij}` into `e_{ij} e_{ji} - (e_{ii} - e_{jj})` for parabolic
normal form. -/
theorem ueaUnit_mul_comm_swap_left {N : ℕ} {K : Type*} [CommRing K] (i j : Fin N) :
    ueaUnit N K j i * ueaUnit N K i j =
      ueaUnit N K i j * ueaUnit N K j i - (ueaUnit N K i i - ueaUnit N K j j) := by
  have h := ueaUnit_mul_sub_mul (N := N) (K := K) i j
  rw [← h]
  abel

/-- Reordering `e_{ij} e_{ji}` into `e_{ji} e_{ij} + (e_{ii} - e_{jj})` for highest-weight
normal form. -/
theorem ueaUnit_mul_comm_swap_right {N : ℕ} {K : Type*} [CommRing K] (i j : Fin N) :
    ueaUnit N K i j * ueaUnit N K j i =
      ueaUnit N K j i * ueaUnit N K i j + (ueaUnit N K i i - ueaUnit N K j j) := by
  have h := ueaUnit_mul_sub_mul (N := N) (K := K) i j
  exact sub_eq_iff_eq_add'.mp h

/-- The linear trace central element `∑ i, ι(E_{ii})` in `U(gl_N(K))`. -/
noncomputable def glTraceCentral (N : ℕ) (K : Type*) [CommRing K] : glUEA N K :=
  ∑ i : Fin N, ueaUnit N K i i

/-- Unfolding lemma for `glTraceCentral`. -/
theorem glTraceCentral_def (N : ℕ) (K : Type*) [CommRing K] :
    glTraceCentral N K = ∑ i : Fin N, ueaUnit N K i i := by rfl

/-- The linear trace element commutes with every generator `ueaUnit N K a b`. -/
theorem lie_glTraceCentral_ueaUnit {N : ℕ} {K : Type*} [CommRing K] (a b : Fin N) :
    ⁅glTraceCentral N K, ueaUnit N K a b⁆ = 0 := by
  rw [glTraceCentral_def, sum_lie]
  simp_rw [ueaUnit_lie, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin N, if i = a then ueaUnit N K i b else 0) = ueaUnit N K a b := by
    simp
  have h2 : (∑ i : Fin N, if b = i then ueaUnit N K a i else 0) = ueaUnit N K a b := by
    simp
  rw [h1, h2, sub_self]

/-- Unconditional centrality of `glTraceCentral N K` in `U(gl_N(K))`. -/
theorem glTraceCentral_mem_center (N : ℕ) (K : Type*) [CommRing K] :
    glTraceCentral N K ∈ Subalgebra.center K (glUEA N K) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
  intro A
  rw [eq_sum_glUnit A, map_sum, lie_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum, lie_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, lie_smul, ← ueaUnit_def, lie_glTraceCentral_ueaUnit, smul_zero]

/-- The quadratic Casimir element `∑ i, ∑ j, ι(E_{ij}) * ι(E_{ji})` in `U(gl_N(K))`,
canonicalized to `TauCeti.glCasimir K (Fin N)`. -/
noncomputable abbrev glCasimir (N : ℕ) (K : Type*) [CommRing K] : glUEA N K :=
  TauCeti.glCasimir K (Fin N)

/-- Unfolding lemma for `glCasimir`. -/
theorem glCasimir_def (N : ℕ) (K : Type*) [CommRing K] :
    glCasimir N K = ∑ i : Fin N, ∑ j : Fin N, ueaUnit N K i j * ueaUnit N K j i := by
  simpa only [ueaUnit_def, glUnit_def] using TauCeti.glCasimir_def K (Fin N)

/-- The quadratic Casimir element commutes with every matrix-unit generator `ueaUnit N K a b`. -/
theorem lie_glCasimir_ueaUnit {N : ℕ} {K : Type*} [CommRing K] (a b : Fin N) :
    ⁅glCasimir N K, ueaUnit N K a b⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, ueaUnit_def, glUnit_def,
    ← TauCeti.ι_mul_glCasimir K (Fin N) (Matrix.single a b (1 : K)), sub_self]

/-- Unconditional centrality of `glCasimir N K` in `U(gl_N(K))`. -/
theorem glCasimir_mem_center (N : ℕ) (K : Type*) [CommRing K] :
    glCasimir N K ∈ Subalgebra.center K (glUEA N K) :=
  TauCeti.glCasimir_mem_center K (Fin N)

/-- The linear trace central element packaged as an element of `Subalgebra.center K (glUEA N K)`. -/
noncomputable def glTraceCenterElem (N : ℕ) (K : Type*) [CommRing K] :
    Subalgebra.center K (glUEA N K) :=
  ⟨glTraceCentral N K, glTraceCentral_mem_center N K⟩

/-- Coercion of `glTraceCenterElem N K` back to `glUEA N K`. -/
@[simp]
theorem coe_glTraceCenterElem (N : ℕ) (K : Type*) [CommRing K] :
    ((glTraceCenterElem N K : Subalgebra.center K (glUEA N K)) : glUEA N K) =
      glTraceCentral N K := by rfl

/-- The quadratic Casimir element packaged as an element of `Subalgebra.center K (glUEA N K)`. -/
noncomputable def glCasimirCenterElem (N : ℕ) (K : Type*) [CommRing K] :
    Subalgebra.center K (glUEA N K) :=
  ⟨glCasimir N K, glCasimir_mem_center N K⟩

/-- Coercion of `glCasimirCenterElem N K` back to `glUEA N K`. -/
@[simp]
theorem coe_glCasimirCenterElem (N : ℕ) (K : Type*) [CommRing K] :
    ((glCasimirCenterElem N K : Subalgebra.center K (glUEA N K)) : glUEA N K) =
      glCasimir N K := by rfl

/-- Algebra homomorphism evaluating a univariate polynomial `p : Polynomial K` at the central
quadratic Casimir element `glCasimirCenterElem N K` inside `Subalgebra.center K (glUEA N K)`. -/
noncomputable def casimirPolyEval (N : ℕ) (K : Type*) [CommRing K] :
    Polynomial K →ₐ[K] Subalgebra.center K (glUEA N K) :=
  Polynomial.aeval (glCasimirCenterElem N K)

/-- Unfolding lemma for `casimirPolyEval`. -/
theorem casimirPolyEval_def (N : ℕ) (K : Type*) [CommRing K] :
    casimirPolyEval N K = Polynomial.aeval (glCasimirCenterElem N K) := by rfl

/-- Evaluating `X` under `casimirPolyEval` yields `glCasimirCenterElem N K`. -/
@[simp]
theorem casimirPolyEval_X (N : ℕ) (K : Type*) [CommRing K] :
    casimirPolyEval N K Polynomial.X = glCasimirCenterElem N K := by
  rw [casimirPolyEval_def, Polynomial.aeval_X]

/-- Evaluating a constant polynomial under `casimirPolyEval` yields the scalar center element. -/
@[simp]
theorem casimirPolyEval_C (N : ℕ) (K : Type*) [CommRing K] (c : K) :
    casimirPolyEval N K (Polynomial.C c) =
      algebraMap K (Subalgebra.center K (glUEA N K)) c := by
  rw [casimirPolyEval_def, Polynomial.aeval_C]

/-- The underlying element of `glUEA N K` associated to `casimirPolyEval N K p` is
`Polynomial.aeval (glCasimir N K) p`. -/
theorem coe_casimirPolyEval (N : ℕ) (K : Type*) [CommRing K] (p : Polynomial K) :
    ((casimirPolyEval N K p : Subalgebra.center K (glUEA N K)) : glUEA N K) =
      Polynomial.aeval (glCasimir N K) p := by
  rw [casimirPolyEval_def]
  change (Subalgebra.center K (glUEA N K)).val
    (Polynomial.aeval (glCasimirCenterElem N K) p) = Polynomial.aeval (glCasimir N K) p
  rw [← Polynomial.aeval_algHom_apply]
  rfl

/-! ### Section 2: Action of `glCasimir` on parabolic functionals and highest-weight vectors -/

/-- The quadratic Casimir eigenvalue `∑ i, (μ i ^ 2 - (N - 1 - 2 i) * μ i)` associated to a
Cartan weight `μ : Fin N → K` on a left-annihilated parabolic evaluation functional. -/
def casimirEigenvalue (N : ℕ) {K : Type*} [Ring K] (μ : Fin N → K) : K :=
  ∑ i : Fin N, (μ i ^ 2 - ((N : K) - 1 - 2 * (i : K)) * μ i)

/-- Unfolding lemma for `casimirEigenvalue`. -/
theorem casimirEigenvalue_def (N : ℕ) {K : Type*} [Ring K] (μ : Fin N → K) :
    casimirEigenvalue N μ = ∑ i : Fin N, (μ i ^ 2 - ((N : K) - 1 - 2 * (i : K)) * μ i) := by rfl

/-- The Casimir eigenvalue of the zero weight vanishes. -/
@[simp]
theorem casimirEigenvalue_zero (N : ℕ) {K : Type*} [Ring K] :
    casimirEigenvalue N (0 : Fin N → K) = 0 := by
  simp [casimirEigenvalue_def]

/-- The quadratic Casimir eigenvalue `∑ i, (μ i ^ 2 + (N - 1 - 2 i) * μ i)` associated to a
highest-weight vector of Cartan weight `μ : Fin N → K`. -/
def highestWeightCasimirEigenvalue (N : ℕ) {K : Type*} [Ring K] (μ : Fin N → K) : K :=
  ∑ i : Fin N, (μ i ^ 2 + ((N : K) - 1 - 2 * (i : K)) * μ i)

/-- Unfolding lemma for `highestWeightCasimirEigenvalue`. -/
theorem highestWeightCasimirEigenvalue_def (N : ℕ) {K : Type*} [Ring K] (μ : Fin N → K) :
    highestWeightCasimirEigenvalue N μ =
      ∑ i : Fin N, (μ i ^ 2 + ((N : K) - 1 - 2 * (i : K)) * μ i) := by rfl

/-- The highest-weight Casimir eigenvalue of the zero weight vanishes. -/
@[simp]
theorem highestWeightCasimirEigenvalue_zero (N : ℕ) {K : Type*} [Ring K] :
    highestWeightCasimirEigenvalue N (0 : Fin N → K) = 0 := by
  simp [highestWeightCasimirEigenvalue_def]

/-- Duality between highest-weight and parabolic Casimir eigenvalues via weight negation. -/
theorem highestWeightCasimirEigenvalue_eq_casimirEigenvalue_neg (N : ℕ) {K : Type*} [Ring K]
    (μ : Fin N → K) :
    highestWeightCasimirEigenvalue N μ = casimirEigenvalue N (-μ) := by
  rw [highestWeightCasimirEigenvalue_def, casimirEigenvalue_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply, neg_sq, mul_neg, sub_neg_eq_add]

private theorem card_filter_gt_fin {N : ℕ} (i : Fin N) :
    (Finset.univ.filter fun j : Fin N => i < j).card = N - 1 - i.val := by
  have hbij :
      (Finset.univ.filter fun j : Fin N => i < j).card =
        (Finset.Ioo i.val N).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Ioo.mpr ⟨hj, j.isLt⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      rcases Finset.mem_Ioo.mp hk with ⟨hik, hkN⟩
      exact ⟨⟨k, hkN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩
  rw [hbij, Nat.card_Ioo]
  omega

private theorem card_filter_lt_fin {N : ℕ} (i : Fin N) :
    (Finset.univ.filter fun j : Fin N => j < i).card = i.val := by
  have hbij :
      (Finset.univ.filter fun j : Fin N => j < i).card =
        (Finset.range i.val).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      have hki : k < i.val := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_trans hki i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki⟩, rfl⟩
  rw [hbij, Finset.card_range]

private theorem sum_fin_lt_sub_eq {N : ℕ} {K : Type*} [Ring K] (μ : Fin N → K) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (μ i - μ j)) =
      ∑ i : Fin N, ((N : K) - 1 - 2 * (i : K)) * μ i := by
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hswap :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), μ j) =
        ∑ j : Fin N, ((Finset.univ.filter fun i : Fin N => i < j).card : K) * μ j := by
    have h1 :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), μ j) =
          ∑ i : Fin N, ∑ j : Fin N, if i < j then μ j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [card_filter_gt_fin i, card_filter_lt_fin i, ← sub_mul]
  congr 1
  have hi : i.val + 1 ≤ N := i.isLt
  have hcast : ((N - 1 - i.val : ℕ) : K) = (N : K) - 1 - (i.val : K) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, two_mul, sub_sub]

private theorem sum_double_split_diag_lt {N : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin N → Fin N → A) :
    (∑ i : Fin N, ∑ j : Fin N, f i j) =
      (∑ i : Fin N, f i i) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (f i j + f j i) := by
  have hsplit : ∀ i : Fin N,
      (∑ j : Fin N, f i j) =
        f i i + (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), f i j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), f i j) := by
    intro i
    have hpart :
        (∑ j : Fin N, f i j) =
          (∑ j : Fin N, if j = i then f i j else 0) +
            (∑ j : Fin N, if i < j then f i j else 0) +
            (∑ j : Fin N, if j < i then f i j else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hne : j ≠ i := ne_of_lt hlt
        have hnotgt : ¬ i < j := not_lt_of_gt hlt
        simp [hne, hnotgt, hlt]
      · simp
      · have hne : j ≠ i := ne_of_gt hgt
        have hnotlt : ¬ j < i := not_lt_of_gt hgt
        simp [hne, hnotlt, hgt]
    rw [hpart]
    simp [Finset.sum_filter]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hlt_swap :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < i), f i j) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), f j i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hlt_swap, add_assoc]

/-- Parabolic normal-form decomposition of `glCasimir N K`, placing upper-triangular generators
`ueaUnit N K i j` (`i < j`) on the left. -/
theorem glCasimir_eq_parabolic_normal_form (N : ℕ) (K : Type*) [CommRing K] :
    glCasimir N K =
      (∑ i : Fin N, ueaUnit N K i i * ueaUnit N K i i) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (2 * (ueaUnit N K i j * ueaUnit N K j i) - (ueaUnit N K i i - ueaUnit N K j j)) := by
  rw [glCasimir_def, sum_double_split_diag_lt]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ueaUnit_mul_comm_swap_left i j, two_mul, add_sub_assoc]

/-- Highest-weight normal-form decomposition of `glCasimir N K`, placing upper-triangular
generators `ueaUnit N K i j` (`i < j`) on the right. -/
theorem glCasimir_eq_highestWeight_normal_form (N : ℕ) (K : Type*) [CommRing K] :
    glCasimir N K =
      (∑ i : Fin N, ueaUnit N K i i * ueaUnit N K i i) +
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (2 * (ueaUnit N K j i * ueaUnit N K i j) + (ueaUnit N K i i - ueaUnit N K j j)) := by
  rw [glCasimir_def, sum_double_split_diag_lt]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ueaUnit_mul_comm_swap_right i j, two_mul, add_right_comm]

/-- Action of the linear trace central element on any linear functional with Cartan weight `μ`. -/
theorem eval_glTraceCentral_apply {N : ℕ} {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin N) (Fin N) K) M]
    [LieModule K (Matrix (Fin N) (Fin N) K) M]
    (ev : M →ₗ[K] K) (μ : Fin N → K)
    (hCartan : ∀ (i : Fin N) (v : M), ev ⁅glUnit N K i i, v⁆ = μ i * ev v) (v : M) :
    ev (TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K) M
      (glTraceCentral N K) v) = (∑ i : Fin N, μ i) * ev v := by
  rw [glTraceCentral_def, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ueaUnit_def, TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply, hCartan]

/-- **Parabolic Evaluation Casimir Eigenvalue Theorem**: if a linear functional `ev : M →ₗ[K] K`
is annihilated on the left by all strictly upper-triangular matrix units `E_{ij}` (`i < j`) and
transforms by a Cartan weight `μ` under the diagonal units `E_{ii}`, then `glCasimir N K` acts
on `ev` by the scalar `casimirEigenvalue N μ`. -/
theorem eval_glCasimir_apply {N : ℕ} {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin N) (Fin N) K) M]
    [LieModule K (Matrix (Fin N) (Fin N) K) M]
    (ev : M →ₗ[K] K) (μ : Fin N → K)
    (hUpper : ∀ (i j : Fin N), i < j → ∀ v : M, ev ⁅glUnit N K i j, v⁆ = 0)
    (hCartan : ∀ (i : Fin N) (v : M), ev ⁅glUnit N K i i, v⁆ = μ i * ev v) (v : M) :
    ev (TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K) M
      (glCasimir N K) v) = casimirEigenvalue N μ * ev v := by
  set ρ := TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K) M
  rw [glCasimir_eq_parabolic_normal_form, map_add, LinearMap.add_apply, map_add]
  have hdiag :
      ev (ρ (∑ i : Fin N, ueaUnit N K i i * ueaUnit N K i i) v) =
        (∑ i : Fin N, μ i ^ 2) * ev v := by
    rw [map_sum, LinearMap.sum_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_apply_eq_comp, ueaUnit_def,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
      hCartan, hCartan, sq, mul_assoc]
  have hoff :
      ev (ρ (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        (2 * (ueaUnit N K i j * ueaUnit N K j i) - (ueaUnit N K i i - ueaUnit N K j j))) v) =
      -(∑ i : Fin N, ((N : K) - 1 - 2 * (i : K)) * μ i) * ev v := by
    rw [map_sum, LinearMap.sum_apply, map_sum]
    have hinner :
        (∑ i : Fin N, ev (ρ (∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (2 * (ueaUnit N K i j * ueaUnit N K j i) -
            (ueaUnit N K i i - ueaUnit N K j j))) v)) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          (-(μ i - μ j)) * ev v := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [map_sub, LinearMap.sub_apply, map_sub, map_sub, LinearMap.sub_apply, map_sub,
        map_mul, map_ofNat, mul_apply_eq_comp, Module.End.ofNat_apply,
        map_mul, mul_apply_eq_comp, ueaUnit_def, ueaUnit_def, ueaUnit_def, ueaUnit_def,
        TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
        TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
        TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
        TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
        map_nsmul, hUpper i j hij, smul_zero, zero_sub, hCartan i, hCartan j]
      ring
    rw [hinner]
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [sum_fin_lt_sub_eq]
  rw [hdiag, hoff, casimirEigenvalue_def, Finset.sum_sub_distrib, sub_mul, neg_mul,
    ← sub_eq_add_neg]

/-- **Polynomial Extension of the Parabolic Casimir Eigenvalue Theorem**: under the parabolic
evaluation hypotheses on `ev`, every central Casimir polynomial `casimirPolyEval N K p` acts on
`ev` by `p.eval (casimirEigenvalue N μ)`. -/
theorem eval_casimirPolyEval_apply {N : ℕ} {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin N) (Fin N) K) M]
    [LieModule K (Matrix (Fin N) (Fin N) K) M]
    (ev : M →ₗ[K] K) (μ : Fin N → K)
    (hUpper : ∀ (i j : Fin N), i < j → ∀ v : M, ev ⁅glUnit N K i j, v⁆ = 0)
    (hCartan : ∀ (i : Fin N) (v : M), ev ⁅glUnit N K i i, v⁆ = μ i * ev v)
    (p : Polynomial K) (v : M) :
    ev (TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K) M
      ((casimirPolyEval N K p : Subalgebra.center K (glUEA N K)) : glUEA N K) v) =
      p.eval (casimirEigenvalue N μ) * ev v := by
  rw [coe_casimirPolyEval]
  set ρ := TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K) M
  set c := casimirEigenvalue N μ
  have hstep : ∀ w : M, ev (ρ (glCasimir N K) w) = c * ev w :=
    fun w => eval_glCasimir_apply ev μ hUpper hCartan w
  have hpow : ∀ (k : ℕ) (w : M), ev (ρ (glCasimir N K ^ k) w) = c ^ k * ev w := by
    intro k
    induction k with
    | zero =>
      intro w
      simp [ρ]
    | succ k ih =>
      intro w
      rw [pow_succ', map_mul, mul_apply_eq_comp, hstep, ih, pow_succ', mul_assoc]
  revert v
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq v
    rw [map_add, map_add, LinearMap.add_apply, map_add, Polynomial.eval_add, add_mul, hp v, hq v]
  · intro k a v
    rw [Polynomial.aeval_monomial, map_mul, AlgHom.commutes,
      mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, map_smul, smul_eq_mul, hpow k v, Polynomial.eval_monomial, mul_assoc]

/-- **Highest-Weight Vector Casimir Eigenvalue Theorem**: on any highest-weight vector `v` of
weight `μ`, the quadratic Casimir element acts by `highestWeightCasimirEigenvalue N μ`. -/
theorem glCasimir_apply_of_highestWeight {N : ℕ} {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin N) (Fin N) K) M]
    [LieModule K (Matrix (Fin N) (Fin N) K) M]
    (v : M) (μ : Fin N → K)
    (hUpper : ∀ (i j : Fin N), i < j → ⁅glUnit N K i j, v⁆ = 0)
    (hCartan : ∀ (i : Fin N), ⁅glUnit N K i i, v⁆ = μ i • v) :
    TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K) M
      (glCasimir N K) v = highestWeightCasimirEigenvalue N μ • v := by
  set ρ := TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K) M
  rw [glCasimir_eq_highestWeight_normal_form, map_add, LinearMap.add_apply]
  have hdiag :
      ρ (∑ i : Fin N, ueaUnit N K i i * ueaUnit N K i i) v =
        (∑ i : Fin N, μ i ^ 2) • v := by
    rw [map_sum, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_apply_eq_comp, ueaUnit_def,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
      hCartan i, lie_smul, hCartan i, smul_smul, sq]
  have hoff :
      ρ (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        (2 * (ueaUnit N K j i * ueaUnit N K i j) + (ueaUnit N K i i - ueaUnit N K j j))) v =
      (∑ i : Fin N, ((N : K) - 1 - 2 * (i : K)) * μ i) • v := by
    rw [map_sum, LinearMap.sum_apply, ← sum_fin_lt_sub_eq μ, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    rw [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply,
      map_mul, map_ofNat, mul_apply_eq_comp, Module.End.ofNat_apply,
      map_mul, mul_apply_eq_comp, ueaUnit_def, ueaUnit_def, ueaUnit_def, ueaUnit_def,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
      hUpper i j hij, lie_zero, smul_zero, zero_add, hCartan i, hCartan j, sub_smul]
  rw [hdiag, hoff, highestWeightCasimirEigenvalue_def, Finset.sum_add_distrib, add_smul]

/-- **Polynomial Extension for Highest-Weight Vectors**: every central Casimir polynomial
`casimirPolyEval N K p` acts on a highest-weight vector `v` of weight `μ` by
`p.eval (highestWeightCasimirEigenvalue N μ)`. -/
theorem casimirPolyEval_apply_of_highestWeight {N : ℕ} {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin N) (Fin N) K) M]
    [LieModule K (Matrix (Fin N) (Fin N) K) M]
    (v : M) (μ : Fin N → K)
    (hUpper : ∀ (i j : Fin N), i < j → ⁅glUnit N K i j, v⁆ = 0)
    (hCartan : ∀ (i : Fin N), ⁅glUnit N K i i, v⁆ = μ i • v)
    (p : Polynomial K) :
    TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K) M
      ((casimirPolyEval N K p : Subalgebra.center K (glUEA N K)) : glUEA N K) v =
      p.eval (highestWeightCasimirEigenvalue N μ) • v := by
  rw [coe_casimirPolyEval]
  set ρ := TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K) M
  set c := highestWeightCasimirEigenvalue N μ
  have h1 : ρ (glCasimir N K) v = c • v :=
    glCasimir_apply_of_highestWeight v μ hUpper hCartan
  have hpow : ∀ k : ℕ, ρ (glCasimir N K ^ k) v = c ^ k • v := by
    intro k
    induction k with
    | zero =>
      simp [ρ]
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, h1, smul_smul, pow_succ]
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    rw [map_add, map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp, hq]
  · intro k a
    rw [Polynomial.aeval_monomial, map_mul, AlgHom.commutes,
      mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, hpow k, smul_smul, Polynomial.eval_monomial]

/-- On any trivial `gl_N(K)`-module, every central Casimir polynomial `casimirPolyEval N K p`
acts by its constant term `p.eval 0`. -/
theorem casimirPolyEval_apply_of_trivial_action {N : ℕ} {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [LieRingModule (Matrix (Fin N) (Fin N) K) M]
    [LieModule K (Matrix (Fin N) (Fin N) K) M]
    (hTriv : ∀ (A : Matrix (Fin N) (Fin N) K) (w : M), ⁅A, w⁆ = 0)
    (p : Polynomial K) (v : M) :
    TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K) M
      ((casimirPolyEval N K p : Subalgebra.center K (glUEA N K)) : glUEA N K) v =
      p.eval 0 • v := by
  have h := casimirPolyEval_apply_of_highestWeight (N := N) (K := K) (M := M) v 0
    (fun i j _ => hTriv (glUnit N K i j) v)
    (fun i => by rw [hTriv, Pi.zero_apply, zero_smul]) p
  simpa using h

/-! ### Non-vacuity witnesses on concrete `gl_N(K)`-modules -/

/-- Non-vacuity witness for the parabolic evaluation theorem on the standard `(n + 1)`-dimensional
representation `Fin (n + 1) → K`: evaluating at the last coordinate `Fin.last n` satisfies the
upper-triangular annihilation and Cartan weight hypotheses with weight `Pi.single (Fin.last n) 1`
and quadratic Casimir eigenvalue `(n + 1 : K)`. -/
private theorem stdRep_evalLast_parabolic_witness (n : ℕ) (K : Type*) [CommRing K]
    (p : Polynomial K) (v : Fin (n + 1) → K) :
    let ev : (Fin (n + 1) → K) →ₗ[K] K := LinearMap.proj (Fin.last n)
    let μ : Fin (n + 1) → K := Pi.single (Fin.last n) (1 : K)
    (∀ (i j : Fin (n + 1)), i < j → ∀ w, ev ⁅glUnit (n + 1) K i j, w⁆ = 0) ∧
    (∀ (i : Fin (n + 1)) (w : Fin (n + 1) → K),
      ev ⁅glUnit (n + 1) K i i, w⁆ = μ i * ev w) ∧
    casimirEigenvalue (n + 1) μ = ((n + 1 : ℕ) : K) ∧
    ev (TauCeti.UniversalEnvelopingAlgebra.representation K
      (Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin (n + 1) → K)
      ((casimirPolyEval (n + 1) K p : Subalgebra.center K (glUEA (n + 1) K)) :
        glUEA (n + 1) K) v) =
      p.eval ((n + 1 : ℕ) : K) * v (Fin.last n) := by
  intro ev μ
  have hUpper : ∀ (i j : Fin (n + 1)), i < j → ∀ w, ev ⁅glUnit (n + 1) K i j, w⁆ = 0 := by
    intro i j hij w
    change (glUnit (n + 1) K i j *ᵥ w) (Fin.last n) = 0
    rw [glUnit_def, Matrix.single_mulVec_eq, Pi.smul_apply, smul_eq_mul]
    have hne : Fin.last n ≠ i := by
      intro h
      have hlt : i.val < n := lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)
      have hEq : n = i.val := congrArg Fin.val h
      omega
    rw [Pi.single_eq_of_ne hne, mul_zero]
  have hCartan : ∀ (i : Fin (n + 1)) (w : Fin (n + 1) → K),
      ev ⁅glUnit (n + 1) K i i, w⁆ = μ i * ev w := by
    intro i w
    change (glUnit (n + 1) K i i *ᵥ w) (Fin.last n) = μ i * w (Fin.last n)
    rw [glUnit_def, Matrix.single_mulVec_eq, Pi.smul_apply, smul_eq_mul, one_mul]
    by_cases h : Fin.last n = i
    · subst h
      simp [μ]
    · have h' : i ≠ Fin.last n := Ne.symm h
      simp [μ, h, h']
  have heig : casimirEigenvalue (n + 1) μ = ((n + 1 : ℕ) : K) := by
    rw [casimirEigenvalue_def]
    have hsum :
        (∑ i : Fin (n + 1),
          (μ i ^ 2 - (((n + 1 : ℕ) : K) - 1 - 2 * (i : K)) * μ i)) =
        (μ (Fin.last n) ^ 2 -
          (((n + 1 : ℕ) : K) - 1 - 2 * ((Fin.last n : Fin (n + 1)) : K)) * μ (Fin.last n)) := by
      refine Finset.sum_eq_single (Fin.last n) ?_ ?_
      · intro i _ hne
        simp [μ, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum]
    simp only [μ, Pi.single_eq_same, Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨hUpper, hCartan, heig, ?_⟩
  have hact := eval_casimirPolyEval_apply ev μ hUpper hCartan p v
  rw [heig] at hact
  exact hact

/-- Non-vacuity witness for the highest-weight theorem on the standard `(n + 1)`-dimensional
representation `Fin (n + 1) → K`: the first basis vector `e_0` is a highest-weight vector of
weight `Pi.single 0 1` with quadratic Casimir eigenvalue `(n + 1 : K)`. -/
private theorem stdRep_e0_highestWeight_witness (n : ℕ) (K : Type*) [CommRing K]
    (p : Polynomial K) :
    let v : Fin (n + 1) → K := Pi.single (0 : Fin (n + 1)) (1 : K)
    let μ : Fin (n + 1) → K := Pi.single (0 : Fin (n + 1)) (1 : K)
    (∀ (i j : Fin (n + 1)), i < j → ⁅glUnit (n + 1) K i j, v⁆ = 0) ∧
    (∀ (i : Fin (n + 1)), ⁅glUnit (n + 1) K i i, v⁆ = μ i • v) ∧
    highestWeightCasimirEigenvalue (n + 1) μ = ((n + 1 : ℕ) : K) ∧
    TauCeti.UniversalEnvelopingAlgebra.representation K
      (Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin (n + 1) → K)
      ((casimirPolyEval (n + 1) K p : Subalgebra.center K (glUEA (n + 1) K)) :
        glUEA (n + 1) K) v =
      p.eval ((n + 1 : ℕ) : K) • v := by
  intro v μ
  have hUpper : ∀ (i j : Fin (n + 1)), i < j → ⁅glUnit (n + 1) K i j, v⁆ = 0 := by
    intro i j hij
    change glUnit (n + 1) K i j *ᵥ v = 0
    rw [glUnit_def, Matrix.single_mulVec_eq]
    have hne : j ≠ 0 := by
      intro h
      rw [h] at hij
      exact Nat.not_lt_zero i.val hij
    simp [v, hne]
  have hCartan : ∀ (i : Fin (n + 1)), ⁅glUnit (n + 1) K i i, v⁆ = μ i • v := by
    intro i
    change glUnit (n + 1) K i i *ᵥ v = μ i • v
    rw [glUnit_def, Matrix.single_mulVec_eq, one_mul]
    by_cases h : i = 0
    · subst h
      simp [v, μ]
    · simp [v, μ, h]
  have heig : highestWeightCasimirEigenvalue (n + 1) μ = ((n + 1 : ℕ) : K) := by
    rw [highestWeightCasimirEigenvalue_def]
    have hsum :
        (∑ i : Fin (n + 1),
          (μ i ^ 2 + (((n + 1 : ℕ) : K) - 1 - 2 * (i : K)) * μ i)) =
        (μ 0 ^ 2 + (((n + 1 : ℕ) : K) - 1 - 2 * ((0 : Fin (n + 1)) : K)) * μ 0) := by
      refine Finset.sum_eq_single (0 : Fin (n + 1)) ?_ ?_
      · intro i _ hne
        simp [μ, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum]
    simp only [μ, Pi.single_eq_same, Fin.val_zero, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨hUpper, hCartan, heig, ?_⟩
  have hact := casimirPolyEval_apply_of_highestWeight v μ hUpper hCartan p
  rw [heig] at hact
  exact hact

/-- One-dimensional `gl_N(K)`-module with action `⁅A, x⁆ = (c * A.trace) * x`, yielding a
concrete nontrivial witness for any scalar trace character `c : K` (and the trivial
one-dimensional representation when `c = 0`). -/
@[ext]
structure TraceCharModule (N : ℕ) (K : Type*) (c : K) where
  /-- Underlying scalar coordinate. -/
  val : K

namespace TraceCharModule

variable {N : ℕ} {K : Type*} [CommRing K] {c : K}

instance instAddCommGroup : AddCommGroup (TraceCharModule N K c) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n x.val
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _

instance instModule : Module K (TraceCharModule N K c) where
  smul r x := ⟨r * x.val⟩
  one_smul x := by ext; exact one_mul _
  mul_smul r s x := by ext; exact mul_assoc _ _ _
  smul_zero r := by ext; exact mul_zero _
  smul_add r x y := by ext; exact mul_add _ _ _
  add_smul r s x := by ext; exact add_mul _ _ _
  zero_smul x := by ext; exact zero_mul _

instance instLieRingModule :
    LieRingModule (Matrix (Fin N) (Fin N) K) (TraceCharModule N K c) where
  bracket A x := ⟨(c * A.trace) * x.val⟩
  add_lie A B x := by
    ext
    change (c * (A + B).trace) * x.val = (c * A.trace) * x.val + (c * B.trace) * x.val
    rw [Matrix.trace_add]
    ring
  lie_add A x y := by
    ext
    change (c * A.trace) * (x.val + y.val) = (c * A.trace) * x.val + (c * A.trace) * y.val
    ring
  leibniz_lie A B x := by
    ext
    change (c * A.trace) * ((c * B.trace) * x.val) =
      (c * ⁅A, B⁆.trace) * x.val + (c * B.trace) * ((c * A.trace) * x.val)
    rw [LieAlgebra.matrix_trace_commutator_zero]
    ring

instance instLieModule :
    LieModule K (Matrix (Fin N) (Fin N) K) (TraceCharModule N K c) where
  smul_lie r A x := by
    ext
    change (c * (r • A).trace) * x.val = r * ((c * A.trace) * x.val)
    rw [Matrix.trace_smul, smul_eq_mul]
    ring
  lie_smul r A x := by
    ext
    change (c * A.trace) * (r * x.val) = r * ((c * A.trace) * x.val)
    ring

/-- Evaluation of the bracket on `TraceCharModule`. -/
@[simp]
theorem lie_val (A : Matrix (Fin N) (Fin N) K) (x : TraceCharModule N K c) :
    (⁅A, x⁆ : TraceCharModule N K c).val = (c * A.trace) * x.val := by rfl

/-- Coordinate projection linear map `TraceCharModule N K c →ₗ[K] K`. -/
def evalLinear : TraceCharModule N K c →ₗ[K] K where
  toFun x := x.val
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Evaluation lemma for `evalLinear`. -/
@[simp]
theorem evalLinear_apply (x : TraceCharModule N K c) :
    (evalLinear : TraceCharModule N K c →ₗ[K] K) x = x.val := by rfl

/-- Action of a central Casimir polynomial on `TraceCharModule N K c`: the quadratic Casimir
eigenvalue is `(N : K) * c ^ 2`. -/
theorem casimirPolyEval_apply (p : Polynomial K) (x : TraceCharModule N K c) :
    (TauCeti.UniversalEnvelopingAlgebra.representation K (Matrix (Fin N) (Fin N) K)
      (TraceCharModule N K c)
      ((casimirPolyEval N K p : Subalgebra.center K (glUEA N K)) : glUEA N K) x).val =
      p.eval ((N : K) * c ^ 2) * x.val := by
  have hUpper : ∀ (i j : Fin N), i < j → ∀ w : TraceCharModule N K c,
      evalLinear ⁅glUnit N K i j, w⁆ = 0 := by
    intro i j hij w
    rw [evalLinear_apply, lie_val, glUnit_def, Matrix.trace,
      Matrix.diag_single_of_ne i j (1 : K) (ne_of_lt hij)]
    simp
  have hCartan : ∀ (i : Fin N) (w : TraceCharModule N K c),
      evalLinear ⁅glUnit N K i i, w⁆ = c * evalLinear w := by
    intro i w
    rw [evalLinear_apply, evalLinear_apply, lie_val, glUnit_def, Matrix.trace,
      Matrix.diag_single_same]
    simp
  have heig : casimirEigenvalue N (fun _ : Fin N => c) = (N : K) * c ^ 2 := by
    rw [casimirEigenvalue_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    have hzero : (∑ i : Fin N, ((N : K) - 1 - 2 * (i : K))) = 0 := by
      have h := sum_fin_lt_sub_eq (N := N) (K := K) (fun _ : Fin N => (1 : K))
      simpa using h.symm
    rw [hzero, zero_mul, sub_zero]
  have hact := eval_casimirPolyEval_apply (evalLinear : TraceCharModule N K c →ₗ[K] K)
    (fun _ => c) hUpper hCartan p x
  rw [heig] at hact
  exact hact

end TraceCharModule

end

end PaperLib.UnitarySiegelEisenstein
