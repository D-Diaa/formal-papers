module

public import PaperLib.Geometry.HermitianLie.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.FinCases

/-!
# Odd Graded Derivations, Unitary Coframe, and Kähler Form

Universal odd graded derivations on `ExteriorAlgebra R V` and the complexified
Chevalley–Eilenberg exterior calculus on a Hermitian metric Lie algebra
`(L, J, ⟪·, ·⟫_ℝ)` with unitary frame `e : J.UnitaryFrame n`:

1. **Universal odd graded derivations (`ExteriorAlgebra.oddDeriv`)**:
   - Construction of an odd graded derivation of degree `+1` on `ExteriorAlgebra R V` from any
     linear map `δ₁ : V →ₗ[R] ExteriorAlgebra R V` whose image commutes with generators, via a
     `2 × 2` matrix lift, yielding the graded Leibniz rule `oddDeriv_mul`, anticommutation with
     `CliffordAlgebra.involute` (`involute_oddDeriv`), and power rule
     `oddDeriv_pow_of_even_commute`.
2. **Unitary coframe and Chevalley–Eilenberg / Dolbeault operators**:
   - Dual unitary coframe `e.coframe i` (`φ_i`), conjugate coframe `e.coframeBar i` (`φ̄_i`),
     their exterior-algebra embeddings `e.form i`, `e.formBar i`, and `2n`-element coframe basis
     `e.coframeBasis`.
   - Dolbeault operators `e.del` (`∂`) and `e.dbar` (`∂̄`), total Chevalley–Eilenberg differential
     `e.ceDeriv = e.del + e.dbar`, Maurer–Cartan structure equations `ceDeriv_form` and
     `ceDeriv_formBar`, and intrinsic pairing `evalTwoForm_ceDeriv_ι`
     (`(d α)(u, v) = -α ⁅u, v⁆`).
3. **Kähler form and power rules**:
   - Fundamental `(1, 1)`-form `e.kahlerForm = Complex.I • ∑ j, e.form j * e.formBar j`, unitary
     rotation invariance `kahlerForm_rotate`, frame independence `kahlerForm_eq_kahlerForm`, even
     parity `involute_kahlerForm`, centrality `commute_kahlerForm`, and power rules
     `del_kahlerForm_pow`, `dbar_kahlerForm_pow`, and `ceDeriv_kahlerForm_pow`.

## Main declarations

- `ExteriorAlgebra.oddDeriv`, `ExteriorAlgebra.oddDeriv_ι`, `ExteriorAlgebra.oddDeriv_one`,
  `ExteriorAlgebra.oddDeriv_algebraMap`, `ExteriorAlgebra.oddDeriv_mul`,
  `ExteriorAlgebra.mul_ι_comm_of_two`, `ExteriorAlgebra.mul_ι_anticomm_of_three`,
  `ExteriorAlgebra.three_mul_three_anticomm`, `ExteriorAlgebra.involute_oddDeriv`,
  `ExteriorAlgebra.oddDeriv_pow_of_even_commute`.
- `LieAlgebra.HermitianStructure.UnitaryFrame.coframe`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.coframeBar`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.coframeBasis`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.form`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.formBar`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.del`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.dbar`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.ceDeriv`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.del_add_dbar`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.ceDeriv_form`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.ceDeriv_formBar`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.evalVec`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.evalTwoForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.evalTwoForm_ceDeriv_ι`.
- `LieAlgebra.HermitianStructure.UnitaryFrame.kahlerForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.kahlerForm_rotate`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.kahlerForm_eq_kahlerForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.involute_kahlerForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.commute_kahlerForm`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.del_kahlerForm_pow`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.dbar_kahlerForm_pow`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.ceDeriv_kahlerForm_pow`.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

/-! ### 1. Universal Odd Graded Derivations on Exterior Algebras -/

section OddDeriv

open CliffordAlgebra

namespace ExteriorAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private def oddDerivMat (δ₁ : V →ₗ[R] ExteriorAlgebra R V) (v : V) :
    Matrix (Fin 2) (Fin 2) (ExteriorAlgebra R V) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ι R v
    | 0, 1 => 0
    | 1, 0 => δ₁ v
    | 1, 1 => -ι R v

private def oddDerivMatLinear (δ₁ : V →ₗ[R] ExteriorAlgebra R V) :
    V →ₗ[R] Matrix (Fin 2) (Fin 2) (ExteriorAlgebra R V) where
  toFun := oddDerivMat δ₁
  map_add' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp [oddDerivMat, add_comm]
  map_smul' c u := by ext i j; fin_cases i <;> fin_cases j <;> simp [oddDerivMat]

private lemma oddDerivMat_mul_self (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v) (v : V) :
    oddDerivMatLinear δ₁ v * oddDerivMatLinear δ₁ v = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, oddDerivMatLinear, oddDerivMat, hcentral v v]

private def oddDerivLift (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v) :
    ExteriorAlgebra R V →ₐ[R] Matrix (Fin 2) (Fin 2) (ExteriorAlgebra R V) :=
  ExteriorAlgebra.lift R ⟨oddDerivMatLinear δ₁, oddDerivMat_mul_self δ₁ hcentral⟩

private lemma oddDerivLift_01 (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v) (x : ExteriorAlgebra R V) :
    oddDerivLift δ₁ hcentral x 0 1 = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp [oddDerivLift, Algebra.algebraMap_eq_smul_one]
  | ι v => simp [oddDerivLift, oddDerivMatLinear, oddDerivMat]
  | mul a b ha hb => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

private lemma oddDerivLift_00 (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v) (x : ExteriorAlgebra R V) :
    oddDerivLift δ₁ hcentral x 0 0 = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp [oddDerivLift, Algebra.algebraMap_eq_smul_one]
  | ι v => simp [oddDerivLift, oddDerivMatLinear, oddDerivMat]
  | mul a b ha hb => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, oddDerivLift_01]
  | add a b ha hb => simp [map_add, ha, hb]

private lemma oddDerivLift_11 (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v) (x : ExteriorAlgebra R V) :
    oddDerivLift δ₁ hcentral x 1 1 = involute (Q := (0 : QuadraticForm R V)) x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp [oddDerivLift, Algebra.algebraMap_eq_smul_one]
  | ι v => simp [oddDerivLift, oddDerivMatLinear, oddDerivMat]
  | mul a b ha hb => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, oddDerivLift_01]
  | add a b ha hb => simp [map_add, ha, hb]

/-- Construct the unique odd graded derivation `ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V`
sending `ι R v` to `δ₁ v`, for any linear map `δ₁` whose values commute with every `ι R w`. -/
@[no_expose]
def oddDeriv (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v) :
    ExteriorAlgebra R V →ₗ[R] ExteriorAlgebra R V where
  toFun x := (oddDerivLift δ₁ hcentral x) 1 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private theorem oddDeriv_def (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v) (x : ExteriorAlgebra R V) :
    oddDeriv δ₁ hcentral x = (oddDerivLift δ₁ hcentral x) 1 0 := rfl

/-- Evaluation of `oddDeriv` on a `1`-form generator `ι R v`. -/
@[simp, grind =]
theorem oddDeriv_ι (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v) (v : V) :
    oddDeriv δ₁ hcentral (ι R v) = δ₁ v := by
  simp [oddDeriv_def, oddDerivLift, oddDerivMatLinear, oddDerivMat]

/-- Vanishing of `oddDeriv` on `1`. -/
@[simp, grind =]
theorem oddDeriv_one (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v) :
    oddDeriv δ₁ hcentral 1 = 0 := by
  simp [oddDeriv_def]

/-- Vanishing of `oddDeriv` on scalar multiples `algebraMap R _ r`. -/
@[simp, grind =]
theorem oddDeriv_algebraMap (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v) (r : R) :
    oddDeriv δ₁ hcentral (algebraMap R (ExteriorAlgebra R V) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, oddDeriv_one, smul_zero]

/-- Graded Leibniz rule for `oddDeriv`:
`oddDeriv δ₁ h (x * y) = oddDeriv δ₁ h x * y + involute x * oddDeriv δ₁ h y`. -/
theorem oddDeriv_mul (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v)
    (x y : ExteriorAlgebra R V) :
    oddDeriv δ₁ hcentral (x * y) =
      oddDeriv δ₁ hcentral x * y +
        involute (Q := (0 : QuadraticForm R V)) x * oddDeriv δ₁ hcentral y := by
  simp only [oddDeriv_def, map_mul, Matrix.mul_apply, Fin.sum_univ_two,
    oddDerivLift_00, oddDerivLift_11]

/-- Any `2`-form `ι R a * ι R b` commutes with `ι R w` in `ExteriorAlgebra R V`. -/
theorem mul_ι_comm_of_two (a b w : V) :
    (ι R a * ι R b) * ι R w = ι R w * (ι R a * ι R b) := by
  have h1 : ι R b * ι R w = -(ι R w * ι R b) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap b w)
  have h2 : ι R a * ι R w = -(ι R w * ι R a) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap a w)
  rw [mul_assoc, h1, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg, mul_assoc]

/-- Any `3`-form `ι R a * ι R b * ι R c` anticommutes with `ι R w` in `ExteriorAlgebra R V`. -/
theorem mul_ι_anticomm_of_three (a b c w : V) :
    (ι R a * ι R b * ι R c) * ι R w = -(ι R w * (ι R a * ι R b * ι R c)) := by
  have hcw : ι R c * ι R w = -(ι R w * ι R c) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap c w)
  rw [mul_assoc (ι R a * ι R b), hcw, mul_neg, ← mul_assoc (ι R a * ι R b),
    mul_ι_comm_of_two a b w, mul_assoc]

/-- Any two `3`-forms `ι R a * ι R b * ι R c` and `ι R x * ι R y * ι R z` anticommute in
`ExteriorAlgebra R V`. -/
theorem three_mul_three_anticomm (a b c x y z : V) :
    (ι R a * ι R b * ι R c) * (ι R x * ι R y * ι R z) =
      -((ι R x * ι R y * ι R z) * (ι R a * ι R b * ι R c)) := by
  rw [← mul_assoc (ι R a * ι R b * ι R c), ← mul_assoc (ι R a * ι R b * ι R c),
    mul_ι_anticomm_of_three a b c x, neg_mul, mul_assoc (ι R x),
    mul_ι_anticomm_of_three a b c y, mul_neg, neg_neg, ← mul_assoc, mul_assoc (ι R x * ι R y),
    mul_ι_anticomm_of_three a b c z, mul_neg, ← mul_assoc]

/-- If `δ₁` takes values fixed by `involute`, then `oddDeriv δ₁ h` anticommutes with `involute`. -/
theorem involute_oddDeriv (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v)
    (heven : ∀ v : V, involute (Q := (0 : QuadraticForm R V)) (δ₁ v) = δ₁ v)
    (x : ExteriorAlgebra R V) :
    involute (Q := (0 : QuadraticForm R V)) (oddDeriv δ₁ hcentral x) =
      -oddDeriv δ₁ hcentral (involute (Q := (0 : QuadraticForm R V)) x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [oddDeriv_algebraMap, map_zero, AlgHom.commutes, oddDeriv_algebraMap, neg_zero]
  | ι v => rw [oddDeriv_ι, heven, involute_ι, map_neg, oddDeriv_ι, neg_neg]
  | mul a b ha hb =>
    rw [oddDeriv_mul, map_add, map_mul, map_mul, involute_involute, ha, hb, map_mul, oddDeriv_mul,
      involute_involute]
    simp only [neg_mul, mul_neg, neg_add_rev]; abel
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, neg_add_rev]; abel

/-- Power rule for `oddDeriv` on a central even element:
`oddDeriv δ₁ h (x ^ k) = k • (oddDeriv δ₁ h x * x ^ (k - 1))`. -/
theorem oddDeriv_pow_of_even_commute (δ₁ : V →ₗ[R] ExteriorAlgebra R V)
    (hcentral : ∀ v w : V, δ₁ v * ι R w = ι R w * δ₁ v)
    {x : ExteriorAlgebra R V} (heven : involute (Q := (0 : QuadraticForm R V)) x = x)
    (hcomm : Commute x (oddDeriv δ₁ hcentral x)) :
    ∀ k : ℕ, oddDeriv δ₁ hcentral (x ^ k) = k • (oddDeriv δ₁ hcentral x * x ^ (k - 1))
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := oddDeriv_pow_of_even_commute δ₁ hcentral heven hcomm (k + 1)
    rw [pow_succ', oddDeriv_mul, ih, heven, Nat.add_sub_cancel]
    have hcomm_pow : x * ((k + 1) • (oddDeriv δ₁ hcentral x * x ^ k)) =
        (k + 1) • (oddDeriv δ₁ hcentral x * x ^ (k + 1)) := by
      rw [mul_smul_comm, ← mul_assoc, hcomm.eq, mul_assoc, ← pow_succ']
    rw [hcomm_pow, show k + 2 - 1 = k + 1 by omega]
    calc
      oddDeriv δ₁ hcentral x * x ^ (k + 1) +
          (k + 1) • (oddDeriv δ₁ hcentral x * x ^ (k + 1))
        = 1 • (oddDeriv δ₁ hcentral x * x ^ (k + 1)) +
            (k + 1) • (oddDeriv δ₁ hcentral x * x ^ (k + 1)) := by rw [one_smul]
      _ = (k + 2) • (oddDeriv δ₁ hcentral x * x ^ (k + 1)) := by
          rw [← add_nsmul, add_comm 1 (k + 1)]

end ExteriorAlgebra

end OddDeriv

/-! ### 2. Unitary Coframe, Chevalley–Eilenberg Differential, and Dolbeault Operators -/

namespace LieAlgebra

section CoframeAndDiff

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
variable {J : HermitianStructure L} {n : ℕ}

namespace HermitianStructure.UnitaryFrame

/-- The `(1, 0)`-unitary coframe element `φ_i : (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ`, defined by
`φ_i(u) = complexMetric L u (e.bar i)`. -/
def coframe (e : J.UnitaryFrame n) (i : Fin n) : Module.Dual ℂ (ℂ ⊗[ℝ] L) :=
  (complexMetric L).flip (e.bar i)

/-- Definitional unfolding of `UnitaryFrame.coframe`. -/
theorem coframe_def (e : J.UnitaryFrame n) (i : Fin n) (u : ℂ ⊗[ℝ] L) :
    e.coframe i u = complexMetric L u (e.bar i) := rfl

/-- The conjugate `(0, 1)`-unitary coframe element `φ̄_i : (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ`, defined by
`φ̄_i(u) = complexMetric L u (e i)`. -/
def coframeBar (e : J.UnitaryFrame n) (i : Fin n) : Module.Dual ℂ (ℂ ⊗[ℝ] L) :=
  (complexMetric L).flip (e i)

/-- Definitional unfolding of `UnitaryFrame.coframeBar`. -/
theorem coframeBar_def (e : J.UnitaryFrame n) (i : Fin n) (u : ℂ ⊗[ℝ] L) :
    e.coframeBar i u = complexMetric L u (e i) := rfl

/-- Evaluation of `e.coframe i` on `e j`: `φ_i(e_j) = δ_{ij}`. -/
@[simp, grind =]
theorem coframe_apply_frame (e : J.UnitaryFrame n) (i j : Fin n) :
    e.coframe i (e j) = if i = j then 1 else 0 := by
  rw [coframe_def, e.complexMetric_apply_bar]; by_cases h : i = j <;> simp [h, eq_comm]

/-- Evaluation of `e.coframe i` on `e.bar j`: `φ_i(ē_j) = 0`. -/
@[simp, grind =]
theorem coframe_apply_bar (e : J.UnitaryFrame n) (i j : Fin n) :
    e.coframe i (e.bar j) = 0 := by rw [coframe_def, e.complexMetric_bar_bar]

/-- Evaluation of `e.coframeBar i` on `e j`: `φ̄_i(e_j) = 0`. -/
@[simp, grind =]
theorem coframeBar_apply_frame (e : J.UnitaryFrame n) (i j : Fin n) :
    e.coframeBar i (e j) = 0 := by rw [coframeBar_def, e.complexMetric_apply_apply]

/-- Evaluation of `e.coframeBar i` on `e.bar j`: `φ̄_i(ē_j) = δ_{ij}`. -/
@[simp, grind =]
theorem coframeBar_apply_bar (e : J.UnitaryFrame n) (i j : Fin n) :
    e.coframeBar i (e.bar j) = if i = j then 1 else 0 := by
  rw [coframeBar_def, e.complexMetric_bar_apply]; by_cases h : i = j <;> simp [h, eq_comm]

/-- The dual basis `{φ_0, …, φ_{n-1}, φ̄_0, …, φ̄_{n-1}}` of `Module.Dual ℂ (ℂ ⊗[ℝ] L)`. -/
def coframeBasis (e : J.UnitaryFrame n) :
    Module.Basis (Fin n ⊕ Fin n) ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  e.toSumBasis.dualBasis

/-- Evaluation of `e.coframeBasis` on `Sum.inl i` returns `e.coframe i`. -/
@[simp, grind =]
theorem coframeBasis_inl (e : J.UnitaryFrame n) (i : Fin n) :
    e.coframeBasis (Sum.inl i) = e.coframe i := by
  refine LinearMap.ext fun u ↦ ?_
  change e.toSumBasis.dualBasis (Sum.inl i) u = e.coframe i u
  rw [Module.Basis.dualBasis_apply, e.toSumBasis_repr_inl, coframe_def]

/-- Evaluation of `e.coframeBasis` on `Sum.inr i` returns `e.coframeBar i`. -/
@[simp, grind =]
theorem coframeBasis_inr (e : J.UnitaryFrame n) (i : Fin n) :
    e.coframeBasis (Sum.inr i) = e.coframeBar i := by
  refine LinearMap.ext fun u ↦ ?_
  change e.toSumBasis.dualBasis (Sum.inr i) u = e.coframeBar i u
  rw [Module.Basis.dualBasis_apply, e.toSumBasis_repr_inr, coframeBar_def]

/-- The `1`-form `φ_i` embedded into `ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))`. -/
def form (e : J.UnitaryFrame n) (i : Fin n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  ExteriorAlgebra.ι ℂ (e.coframe i)

/-- Definitional unfolding of `UnitaryFrame.form`. -/
theorem form_def (e : J.UnitaryFrame n) (i : Fin n) :
    e.form i = ExteriorAlgebra.ι ℂ (e.coframe i) := rfl

/-- The conjugate `1`-form `φ̄_i` embedded into `ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))`. -/
def formBar (e : J.UnitaryFrame n) (i : Fin n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  ExteriorAlgebra.ι ℂ (e.coframeBar i)

/-- Definitional unfolding of `UnitaryFrame.formBar`. -/
theorem formBar_def (e : J.UnitaryFrame n) (i : Fin n) :
    e.formBar i = ExteriorAlgebra.ι ℂ (e.coframeBar i) := rfl

/-- Odd parity of `e.form i` under `CliffordAlgebra.involute`. -/
@[simp, grind =]
theorem involute_form (e : J.UnitaryFrame n) (i : Fin n) :
    CliffordAlgebra.involute (Q := 0) (e.form i) = -e.form i := by
  rw [form_def, CliffordAlgebra.involute_ι]

/-- Odd parity of `e.formBar i` under `CliffordAlgebra.involute`. -/
@[simp, grind =]
theorem involute_formBar (e : J.UnitaryFrame n) (i : Fin n) :
    CliffordAlgebra.involute (Q := 0) (e.formBar i) = -e.formBar i := by
  rw [formBar_def, CliffordAlgebra.involute_ι]

/-- Degree-zero projection `algebraMapInv` vanishes on `e.form i`. -/
@[simp, grind =]
theorem algebraMapInv_form (e : J.UnitaryFrame n) (i : Fin n) :
    ExteriorAlgebra.algebraMapInv (e.form i) = 0 := by
  rw [form_def, ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply]; rfl

/-- Degree-zero projection `algebraMapInv` vanishes on `e.formBar i`. -/
@[simp, grind =]
theorem algebraMapInv_formBar (e : J.UnitaryFrame n) (i : Fin n) :
    ExteriorAlgebra.algebraMapInv (e.formBar i) = 0 := by
  rw [formBar_def, ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply]; rfl

/-- Anticommutation `φ_i ∧ φ_j = - φ_j ∧ φ_i`. -/
theorem form_mul_form_swap (e : J.UnitaryFrame n) (i j : Fin n) :
    e.form i * e.form j = -(e.form j * e.form i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- Anticommutation `φ̄_i ∧ φ̄_j = - φ̄_j ∧ φ̄_i`. -/
theorem formBar_mul_formBar_swap (e : J.UnitaryFrame n) (i j : Fin n) :
    e.formBar i * e.formBar j = -(e.formBar j * e.formBar i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- Anticommutation `φ̄_i ∧ φ_j = - φ_j ∧ φ̄_i`. -/
theorem formBar_mul_form_swap (e : J.UnitaryFrame n) (i j : Fin n) :
    e.formBar i * e.form j = -(e.form j * e.formBar i) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- Square-zero law `φ_i ∧ φ_i = 0`. -/
@[simp, grind =]
theorem form_mul_self (e : J.UnitaryFrame n) (i : Fin n) : e.form i * e.form i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

/-- Square-zero law `φ̄_i ∧ φ̄_i = 0`. -/
@[simp, grind =]
theorem formBar_mul_self (e : J.UnitaryFrame n) (i : Fin n) : e.formBar i * e.formBar i = 0 :=
  ExteriorAlgebra.ι_sq_zero _

/-- Dual coframe transformation law under unitary rotation `e.rotate U`. -/
theorem coframe_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    (e.rotate U).coframe i = ∑ j : Fin n, star (U.1 i j) • e.coframe j := by
  refine LinearMap.ext fun u ↦ ?_
  simp only [coframe_def, rotate_bar, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]

/-- Conjugate dual coframe transformation law under unitary rotation `e.rotate U`. -/
theorem coframeBar_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    (e.rotate U).coframeBar i = ∑ j : Fin n, U.1 i j • e.coframeBar j := by
  refine LinearMap.ext fun u ↦ ?_
  simp only [coframeBar_def, rotate_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

/-- Form transformation law `(e.rotate U).form i = ∑ j, star (U i j) • e.form j`. -/
theorem form_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    (e.rotate U).form i = ∑ j : Fin n, star (U.1 i j) • e.form j := by
  rw [form_def, e.coframe_rotate U i, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, form_def]

/-- Conjugate form transformation law `(e.rotate U).formBar i = ∑ j, U i j • e.formBar j`. -/
theorem formBar_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) :
    (e.rotate U).formBar i = ∑ j : Fin n, U.1 i j • e.formBar j := by
  rw [formBar_def, e.coframeBar_rotate U i, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, formBar_def]

private def delOneForm (e : J.UnitaryFrame n) :
    Module.Dual ℂ (ℂ ⊗[ℝ] L) →ₗ[ℂ] ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  e.coframeBasis.constr ℂ fun s ↦
    match s with
    | Sum.inl i =>
      -(1 / 2 : ℂ) • ∑ j : Fin n, ∑ k : Fin n, e.structC i j k • (e.form j * e.form k)
    | Sum.inr i =>
      ∑ j : Fin n, ∑ k : Fin n, e.structD j i k • (e.form k * e.formBar j)

private def dbarOneForm (e : J.UnitaryFrame n) :
    Module.Dual ℂ (ℂ ⊗[ℝ] L) →ₗ[ℂ] ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  e.coframeBasis.constr ℂ fun s ↦
    match s with
    | Sum.inl i =>
      -∑ j : Fin n, ∑ k : Fin n, star (e.structD j i k) • (e.form j * e.formBar k)
    | Sum.inr i =>
      -(1 / 2 : ℂ) • ∑ j : Fin n, ∑ k : Fin n,
        star (e.structC i j k) • (e.formBar j * e.formBar k)

private lemma delOneForm_central (e : J.UnitaryFrame n) (α w : Module.Dual ℂ (ℂ ⊗[ℝ] L)) :
    delOneForm e α * ExteriorAlgebra.ι ℂ w = ExteriorAlgebra.ι ℂ w * delOneForm e α := by
  rw [← e.coframeBasis.sum_repr α]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
  rcases s with i | i
  · simp only [delOneForm, Module.Basis.constr_basis, neg_smul, neg_mul, mul_neg]
    congr 1; rw [smul_mul_assoc, mul_smul_comm]; congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      congrArg _ (ExteriorAlgebra.mul_ι_comm_of_two _ _ w)
  · simp only [delOneForm, Module.Basis.constr_basis, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      congrArg _ (ExteriorAlgebra.mul_ι_comm_of_two _ _ w)

private lemma dbarOneForm_central (e : J.UnitaryFrame n) (α w : Module.Dual ℂ (ℂ ⊗[ℝ] L)) :
    dbarOneForm e α * ExteriorAlgebra.ι ℂ w = ExteriorAlgebra.ι ℂ w * dbarOneForm e α := by
  rw [← e.coframeBasis.sum_repr α]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
  rcases s with i | i
  · simp only [dbarOneForm, Module.Basis.constr_basis, neg_mul, mul_neg, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      congrArg _ (ExteriorAlgebra.mul_ι_comm_of_two _ _ w)
  · simp only [dbarOneForm, Module.Basis.constr_basis, neg_smul, neg_mul, mul_neg]
    congr 1; rw [smul_mul_assoc, mul_smul_comm]; congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      congrArg _ (ExteriorAlgebra.mul_ι_comm_of_two _ _ w)

private lemma involute_delOneForm (e : J.UnitaryFrame n) (α : Module.Dual ℂ (ℂ ⊗[ℝ] L)) :
    CliffordAlgebra.involute (Q := 0) (delOneForm e α) = delOneForm e α := by
  rw [← e.coframeBasis.sum_repr α, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  rcases s with i | i <;>
    simp only [delOneForm, Module.Basis.constr_basis, map_smul, map_sum, form_def, formBar_def,
      map_mul, CliffordAlgebra.involute_ι, neg_mul_neg]

private lemma involute_dbarOneForm (e : J.UnitaryFrame n) (α : Module.Dual ℂ (ℂ ⊗[ℝ] L)) :
    CliffordAlgebra.involute (Q := 0) (dbarOneForm e α) = dbarOneForm e α := by
  rw [← e.coframeBasis.sum_repr α, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  rcases s with i | i <;>
    simp only [dbarOneForm, Module.Basis.constr_basis, map_neg, map_smul, map_sum, form_def,
      formBar_def, map_mul, CliffordAlgebra.involute_ι, neg_mul_neg]

/-- The `(1, 0)`-Dolbeault operator `∂` relative to a unitary frame `e`. -/
@[no_expose]
def del (e : J.UnitaryFrame n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  ExteriorAlgebra.oddDeriv (delOneForm e) (delOneForm_central e)

/-- The `(0, 1)`-Dolbeault operator `∂̄` relative to a unitary frame `e`. -/
@[no_expose]
def dbar (e : J.UnitaryFrame n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  ExteriorAlgebra.oddDeriv (dbarOneForm e) (dbarOneForm_central e)

/-- The Chevalley–Eilenberg exterior differential `d = ∂ + ∂̄` associated to a unitary frame `e`. -/
def ceDeriv (e : J.UnitaryFrame n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) →ₗ[ℂ]
      ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  e.del + e.dbar

/-- Definitional unfolding of `UnitaryFrame.ceDeriv`. -/
theorem ceDeriv_def (e : J.UnitaryFrame n) : e.ceDeriv = e.del + e.dbar := rfl

/-- Splitting `d = ∂ + ∂̄` on `ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))`. -/
theorem del_add_dbar (e : J.UnitaryFrame n)
    (x : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    e.del x + e.dbar x = e.ceDeriv x := rfl

/-- Graded Leibniz rule for `e.del`: `∂(x ∧ y) = ∂x ∧ y + involute x ∧ ∂y`. -/
theorem del_mul (e : J.UnitaryFrame n)
    (x y : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    e.del (x * y) = e.del x * y + CliffordAlgebra.involute (Q := 0) x * e.del y :=
  ExteriorAlgebra.oddDeriv_mul _ _ x y

/-- Graded Leibniz rule for `e.dbar`: `∂̄(x ∧ y) = ∂̄x ∧ y + involute x ∧ ∂̄y`. -/
theorem dbar_mul (e : J.UnitaryFrame n)
    (x y : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    e.dbar (x * y) = e.dbar x * y + CliffordAlgebra.involute (Q := 0) x * e.dbar y :=
  ExteriorAlgebra.oddDeriv_mul _ _ x y

/-- Graded Leibniz rule for `e.ceDeriv`: `d(x ∧ y) = dx ∧ y + involute x ∧ dy`. -/
theorem ceDeriv_mul (e : J.UnitaryFrame n)
    (x y : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    e.ceDeriv (x * y) = e.ceDeriv x * y + CliffordAlgebra.involute (Q := 0) x * e.ceDeriv y := by
  simp only [ceDeriv_def, LinearMap.add_apply, e.del_mul, e.dbar_mul, add_mul, mul_add]; abel

/-- Anticommutation of `e.del` with `CliffordAlgebra.involute`. -/
theorem involute_del (e : J.UnitaryFrame n)
    (x : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    CliffordAlgebra.involute (Q := 0) (e.del x) = -e.del (CliffordAlgebra.involute (Q := 0) x) :=
  ExteriorAlgebra.involute_oddDeriv _ _ (involute_delOneForm e) x

/-- Anticommutation of `e.dbar` with `CliffordAlgebra.involute`. -/
theorem involute_dbar (e : J.UnitaryFrame n)
    (x : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    CliffordAlgebra.involute (Q := 0) (e.dbar x) = -e.dbar (CliffordAlgebra.involute (Q := 0) x) :=
  ExteriorAlgebra.involute_oddDeriv _ _ (involute_dbarOneForm e) x

/-- Vanishing of `e.del` on `1`. -/
@[simp, grind =]
theorem del_one (e : J.UnitaryFrame n) : e.del 1 = 0 := ExteriorAlgebra.oddDeriv_one _ _

/-- Vanishing of `e.dbar` on `1`. -/
@[simp, grind =]
theorem dbar_one (e : J.UnitaryFrame n) : e.dbar 1 = 0 := ExteriorAlgebra.oddDeriv_one _ _

/-- Vanishing of `e.ceDeriv` on `1`. -/
@[simp, grind =]
theorem ceDeriv_one (e : J.UnitaryFrame n) : e.ceDeriv 1 = 0 := by
  simp [ceDeriv_def]

/-- Formula for `∂(e.form i)`: `∂ φ_i = -(1/2) ∑_{j,k} C^i_{jk} φ_j ∧ φ_k`. -/
@[simp, grind =]
theorem del_form (e : J.UnitaryFrame n) (i : Fin n) :
    e.del (e.form i) =
      -(1 / 2 : ℂ) • ∑ j : Fin n, ∑ k : Fin n, e.structC i j k • (e.form j * e.form k) := by
  rw [del, form_def, ExteriorAlgebra.oddDeriv_ι, ← e.coframeBasis_inl i, delOneForm,
    Module.Basis.constr_basis]

/-- Formula for `∂̄(e.form i)`: `∂̄ φ_i = - ∑_{j,k} \overline{D^j_{ik}} φ_j ∧ φ̄_k`. -/
@[simp, grind =]
theorem dbar_form (e : J.UnitaryFrame n) (i : Fin n) :
    e.dbar (e.form i) =
      -∑ j : Fin n, ∑ k : Fin n, star (e.structD j i k) • (e.form j * e.formBar k) := by
  rw [dbar, form_def, ExteriorAlgebra.oddDeriv_ι, ← e.coframeBasis_inl i, dbarOneForm,
    Module.Basis.constr_basis]

/-- Formula for `∂(e.formBar i)`: `∂ φ̄_i = ∑_{j,k} D^j_{ik} φ_k ∧ φ̄_j`. -/
@[simp, grind =]
theorem del_formBar (e : J.UnitaryFrame n) (i : Fin n) :
    e.del (e.formBar i) =
      ∑ j : Fin n, ∑ k : Fin n, e.structD j i k • (e.form k * e.formBar j) := by
  rw [del, formBar_def, ExteriorAlgebra.oddDeriv_ι, ← e.coframeBasis_inr i, delOneForm,
    Module.Basis.constr_basis]

/-- Formula for `∂̄(e.formBar i)`: `∂̄ φ̄_i = -(1/2) ∑_{j,k} \overline{C^i_{jk}} φ̄_j ∧ φ̄_k`. -/
@[simp, grind =]
theorem dbar_formBar (e : J.UnitaryFrame n) (i : Fin n) :
    e.dbar (e.formBar i) =
      -(1 / 2 : ℂ) • ∑ j : Fin n, ∑ k : Fin n,
        star (e.structC i j k) • (e.formBar j * e.formBar k) := by
  rw [dbar, formBar_def, ExteriorAlgebra.oddDeriv_ι, ← e.coframeBasis_inr i, dbarOneForm,
    Module.Basis.constr_basis]

/-- **Maurer–Cartan structure equation** for `φ_i`:
`d φ_i = -(1/2) ∑_{j,k} C^i_{jk} φ_j ∧ φ_k - ∑_{j,k} \overline{D^j_{ik}} φ_j ∧ φ̄_k`. -/
theorem ceDeriv_form (e : J.UnitaryFrame n) (i : Fin n) :
    e.ceDeriv (e.form i) =
      -(1 / 2 : ℂ) • ∑ j : Fin n, ∑ k : Fin n, e.structC i j k • (e.form j * e.form k) -
        ∑ j : Fin n, ∑ k : Fin n, star (e.structD j i k) • (e.form j * e.formBar k) := by
  rw [← e.del_add_dbar, e.del_form, e.dbar_form, sub_eq_add_neg]

/-- **Maurer–Cartan structure equation** for `φ̄_i`:
`d φ̄_i = -(1/2) ∑_{j,k} \overline{C^i_{jk}} φ̄_j ∧ φ̄_k + ∑_{j,k} D^j_{ik} φ_k ∧ φ̄_j`. -/
theorem ceDeriv_formBar (e : J.UnitaryFrame n) (i : Fin n) :
    e.ceDeriv (e.formBar i) =
      -(1 / 2 : ℂ) • ∑ j : Fin n, ∑ k : Fin n,
          star (e.structC i j k) • (e.formBar j * e.formBar k) +
        ∑ j : Fin n, ∑ k : Fin n, e.structD j i k • (e.form k * e.formBar j) := by
  rw [← e.del_add_dbar, e.del_formBar, e.dbar_formBar, add_comm]

/-! #### Contraction Evaluations and Intrinsic `1`-Form Formula -/

/-- Evaluation functional `evalVec u : Dual ℂ (ℂ ⊗[ℝ] L) →ₗ[ℂ] ℂ` at a vector `u : ℂ ⊗[ℝ] L`. -/
def evalVec (u : ℂ ⊗[ℝ] L) : Module.Dual ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  Module.Dual.eval ℂ (ℂ ⊗[ℝ] L) u

/-- Definitional unfolding of `evalVec`. -/
theorem evalVec_def (u : ℂ ⊗[ℝ] L) :
    evalVec u = Module.Dual.eval ℂ (ℂ ⊗[ℝ] L) u := rfl

@[simp, grind =]
theorem evalVec_apply (u : ℂ ⊗[ℝ] L) (α : Module.Dual ℂ (ℂ ⊗[ℝ] L)) : evalVec u α = α u := rfl

/-- Interior contraction of `e.form i` by `evalVec u`. -/
theorem contract_form (e : J.UnitaryFrame n) (u : ℂ ⊗[ℝ] L) (i : Fin n) :
    CliffordAlgebra.contractLeft (Q := 0) (evalVec u) (e.form i) =
      algebraMap ℂ _ (e.coframe i u) := by
  rw [form_def, CliffordAlgebra.contractLeft_ι]; rfl

/-- Interior contraction of `e.formBar i` by `evalVec u`. -/
theorem contract_formBar (e : J.UnitaryFrame n) (u : ℂ ⊗[ℝ] L) (i : Fin n) :
    CliffordAlgebra.contractLeft (Q := 0) (evalVec u) (e.formBar i) =
      algebraMap ℂ _ (e.coframeBar i u) := by
  rw [formBar_def, CliffordAlgebra.contractLeft_ι]; rfl

/-- Interior contraction of `e.form i * x` by `evalVec u`. -/
theorem contract_form_mul (e : J.UnitaryFrame n) (u : ℂ ⊗[ℝ] L) (i : Fin n)
    (x : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    CliffordAlgebra.contractLeft (Q := 0) (evalVec u) (e.form i * x) =
      (e.coframe i u) • x - e.form i * CliffordAlgebra.contractLeft (Q := 0) (evalVec u) x := by
  rw [form_def, CliffordAlgebra.contractLeft_ι_mul, evalVec_apply]

/-- Interior contraction of `e.formBar i * x` by `evalVec u`. -/
theorem contract_formBar_mul (e : J.UnitaryFrame n) (u : ℂ ⊗[ℝ] L) (i : Fin n)
    (x : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    CliffordAlgebra.contractLeft (Q := 0) (evalVec u) (e.formBar i * x) =
      (e.coframeBar i u) • x -
        e.formBar i * CliffordAlgebra.contractLeft (Q := 0) (evalVec u) x := by
  rw [formBar_def, CliffordAlgebra.contractLeft_ι_mul, evalVec_apply]

/-- Pairing a `2`-form `ω ∈ ExteriorAlgebra ℂ (Dual ℂ (ℂ ⊗[ℝ] L))` with `(u, v)` via iterated
interior contraction `algebraMapInv (ι_v (ι_u ω))`. -/
def evalTwoForm (ω : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) (u v : ℂ ⊗[ℝ] L) : ℂ :=
  ExteriorAlgebra.algebraMapInv
    (CliffordAlgebra.contractLeft (Q := 0) (evalVec v)
      (CliffordAlgebra.contractLeft (Q := 0) (evalVec u) ω))

/-- Definitional unfolding of `evalTwoForm`. -/
theorem evalTwoForm_def (ω : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) (u v : ℂ ⊗[ℝ] L) :
    evalTwoForm ω u v =
      ExteriorAlgebra.algebraMapInv
        (CliffordAlgebra.contractLeft (Q := 0) (evalVec v)
          (CliffordAlgebra.contractLeft (Q := 0) (evalVec u) ω)) := rfl

/-- Evaluation of a decomposable `2`-form `ι α ∧ ι β` on `(u, v)`:
`evalTwoForm (ι α * ι β) u v = α u * β v - α v * β u`. -/
theorem evalTwoForm_ι_mul_ι (α β : Module.Dual ℂ (ℂ ⊗[ℝ] L)) (u v : ℂ ⊗[ℝ] L) :
    evalTwoForm (ExteriorAlgebra.ι ℂ α * ExteriorAlgebra.ι ℂ β) u v =
      α u * β v - α v * β u := by
  rw [evalTwoForm_def, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_sub, map_smul, map_smul,
    CliffordAlgebra.contractLeft_ι, CliffordAlgebra.contractLeft_ι, map_sub, map_smul, map_smul,
    ExteriorAlgebra.algebraMap_leftInverse, ExteriorAlgebra.algebraMap_leftInverse]
  simp [evalVec_apply, smul_eq_mul, mul_comm (β u) (α v)]

private lemma evalTwoForm_add_left (ω : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (u₁ u₂ v : ℂ ⊗[ℝ] L) :
    evalTwoForm ω (u₁ + u₂) v = evalTwoForm ω u₁ v + evalTwoForm ω u₂ v := by
  have hev : evalVec (u₁ + u₂) = evalVec u₁ + evalVec u₂ :=
    LinearMap.ext fun α ↦ by simp [evalVec_apply]
  simp [evalTwoForm_def, hev]

private lemma evalTwoForm_smul_left (ω : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (c : ℂ) (u v : ℂ ⊗[ℝ] L) :
    evalTwoForm ω (c • u) v = c * evalTwoForm ω u v := by
  have hev : evalVec (c • u) = c • evalVec u :=
    LinearMap.ext fun α ↦ by simp [evalVec_apply]
  simp [evalTwoForm_def, hev]

private lemma evalTwoForm_sum_left {ι : Type*} (s : Finset ι) (x : ι → ℂ ⊗[ℝ] L)
    (ω : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) (v : ℂ ⊗[ℝ] L) :
    evalTwoForm ω (∑ i ∈ s, x i) v = ∑ i ∈ s, evalTwoForm ω (x i) v := by
  have hev : evalVec (∑ i ∈ s, x i) = ∑ i ∈ s, evalVec (x i) :=
    LinearMap.ext fun α ↦ by simp [evalVec_apply]
  simp [evalTwoForm_def, hev]

private lemma evalTwoForm_add_right (ω : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (u v₁ v₂ : ℂ ⊗[ℝ] L) :
    evalTwoForm ω u (v₁ + v₂) = evalTwoForm ω u v₁ + evalTwoForm ω u v₂ := by
  have hev : evalVec (v₁ + v₂) = evalVec v₁ + evalVec v₂ :=
    LinearMap.ext fun α ↦ by simp [evalVec_apply]
  simp [evalTwoForm_def, hev]

private lemma evalTwoForm_smul_right (ω : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (c : ℂ) (u v : ℂ ⊗[ℝ] L) :
    evalTwoForm ω u (c • v) = c * evalTwoForm ω u v := by
  have hev : evalVec (c • v) = c • evalVec v :=
    LinearMap.ext fun α ↦ by simp [evalVec_apply]
  simp [evalTwoForm_def, hev]

private lemma evalTwoForm_sum_right {ι : Type*} (s : Finset ι) (y : ι → ℂ ⊗[ℝ] L)
    (ω : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) (u : ℂ ⊗[ℝ] L) :
    evalTwoForm ω u (∑ j ∈ s, y j) = ∑ j ∈ s, evalTwoForm ω u (y j) := by
  have hev : evalVec (∑ j ∈ s, y j) = ∑ j ∈ s, evalVec (y j) :=
    LinearMap.ext fun α ↦ by simp [evalVec_apply]
  simp [evalTwoForm_def, hev]

private lemma evalTwoForm_add (ω₁ ω₂ : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (u v : ℂ ⊗[ℝ] L) :
    evalTwoForm (ω₁ + ω₂) u v = evalTwoForm ω₁ u v + evalTwoForm ω₂ u v := by simp [evalTwoForm_def]

private lemma evalTwoForm_sub (ω₁ ω₂ : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (u v : ℂ ⊗[ℝ] L) :
    evalTwoForm (ω₁ - ω₂) u v = evalTwoForm ω₁ u v - evalTwoForm ω₂ u v := by simp [evalTwoForm_def]

private lemma evalTwoForm_smul (c : ℂ) (ω : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)))
    (u v : ℂ ⊗[ℝ] L) :
    evalTwoForm (c • ω) u v = c * evalTwoForm ω u v := by simp [evalTwoForm_def]

private lemma evalTwoForm_sum {ι : Type*} (s : Finset ι)
    (f : ι → ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) (u v : ℂ ⊗[ℝ] L) :
    evalTwoForm (∑ i ∈ s, f i) u v = ∑ i ∈ s, evalTwoForm (f i) u v := by simp [evalTwoForm_def]

/-- Intrinsic formula `(d α)(u, v) = -α ⁅u, v⁆` for the Chevalley–Eilenberg differential of any
`1`-form `α : Module.Dual ℂ (ℂ ⊗[ℝ] L)`. -/
theorem evalTwoForm_ceDeriv_ι (e : J.UnitaryFrame n) (α : Module.Dual ℂ (ℂ ⊗[ℝ] L))
    (u v : ℂ ⊗[ℝ] L) :
    evalTwoForm (e.ceDeriv (ExteriorAlgebra.ι ℂ α)) u v = -α ⁅u, v⁆ := by
  have hbasis_α : ∀ s a b : Fin n ⊕ Fin n,
      evalTwoForm (e.ceDeriv (ExteriorAlgebra.ι ℂ (e.coframeBasis s)))
        (e.toSumBasis a) (e.toSumBasis b) =
      -e.coframeBasis s ⁅e.toSumBasis a, e.toSumBasis b⁆ := by
    rintro (i | i) (p | p) (q | q)
    · rw [e.coframeBasis_inl, ← e.form_def, e.ceDeriv_form]
      simp only [toSumBasis_inl, evalTwoForm_sub, evalTwoForm_smul, evalTwoForm_sum, form_def,
        formBar_def, evalTwoForm_ι_mul_ι, coframe_apply_frame, coframeBar_apply_frame, mul_zero,
        sub_self, Finset.sum_const_zero, sub_zero]
      have hs : ∑ j : Fin n, ∑ k : Fin n, e.structC i j k *
          ((if j = p then (1 : ℂ) else 0) * (if k = q then 1 else 0) -
            (if j = q then 1 else 0) * (if k = p then 1 else 0)) =
          e.structC i p q - e.structC i q p := by
        simp only [mul_sub, Finset.sum_sub_distrib]; congr 1 <;> simp [mul_ite]
      rw [hs, e.structC_skew i q p, sub_neg_eq_add, e.lie_frame_frame p q, map_sum]
      have hr : ∑ k : Fin n, e.coframe i (e.structC k p q • e k) = e.structC i p q := by
        simp [map_smul, coframe_apply_frame]
      rw [hr]; ring
    · rw [e.coframeBasis_inl, ← e.form_def, e.ceDeriv_form]
      simp only [toSumBasis_inl, toSumBasis_inr, evalTwoForm_sub, evalTwoForm_smul,
        evalTwoForm_sum, form_def, formBar_def, evalTwoForm_ι_mul_ι, coframe_apply_frame,
        coframe_apply_bar, coframeBar_apply_frame, coframeBar_apply_bar, mul_zero, zero_mul,
        sub_zero, sub_self, Finset.sum_const_zero, zero_sub]
      have hs : ∑ j : Fin n, ∑ k : Fin n, star (e.structD j i k) *
          ((if j = p then (1 : ℂ) else 0) * (if k = q then 1 else 0)) =
          star (e.structD p i q) := by simp [mul_ite]
      rw [hs, coframe_def, e.complexMetric_lie_frame_bar_bar]
    · rw [e.coframeBasis_inl, ← e.form_def, e.ceDeriv_form]
      simp only [toSumBasis_inr, toSumBasis_inl, evalTwoForm_sub, evalTwoForm_smul,
        evalTwoForm_sum, form_def, formBar_def, evalTwoForm_ι_mul_ι, coframe_apply_frame,
        coframe_apply_bar, coframeBar_apply_frame, coframeBar_apply_bar, mul_zero, zero_mul,
        zero_sub, sub_self, Finset.sum_const_zero]
      have hs : ∑ j : Fin n, ∑ k : Fin n, star (e.structD j i k) *
          -((if j = q then (1 : ℂ) else 0) * (if k = p then 1 else 0)) =
          -star (e.structD q i p) := by simp [mul_ite]
      rw [hs, neg_neg, coframe_def, ← lie_skew (e.bar p) (e q), map_neg, LinearMap.neg_apply,
        e.complexMetric_lie_frame_bar_bar, neg_neg]
    · rw [e.coframeBasis_inl, ← e.form_def, e.ceDeriv_form, toSumBasis_inr, toSumBasis_inr,
        coframe_def, complexMetric_eq_zero_of_mem_antiholSubalgebra L
          (J.antiholSubalgebra.lie_mem (e.bar_mem_antihol p) (e.bar_mem_antihol q))
          (e.bar_mem_antihol i), neg_zero, evalTwoForm_sub, evalTwoForm_smul]
      simp only [evalTwoForm_sum, evalTwoForm_smul, form_def, formBar_def, evalTwoForm_ι_mul_ι,
        coframe_apply_bar, zero_mul, mul_zero, sub_self, Finset.sum_const_zero]
    · rw [e.coframeBasis_inr, ← e.formBar_def, e.ceDeriv_formBar, toSumBasis_inl, toSumBasis_inl,
        coframeBar_def, complexMetric_eq_zero_of_mem_holSubalgebra L
          (J.holSubalgebra.lie_mem (e.mem_hol p) (e.mem_hol q)) (e.mem_hol i), neg_zero,
        evalTwoForm_add, evalTwoForm_smul]
      simp only [evalTwoForm_sum, evalTwoForm_smul, form_def, formBar_def, evalTwoForm_ι_mul_ι,
        coframeBar_apply_frame, mul_zero, sub_self, Finset.sum_const_zero, add_zero]
    · rw [e.coframeBasis_inr, ← e.formBar_def, e.ceDeriv_formBar]
      simp only [toSumBasis_inl, toSumBasis_inr, evalTwoForm_add, evalTwoForm_smul,
        evalTwoForm_sum, form_def, formBar_def, evalTwoForm_ι_mul_ι, coframe_apply_frame,
        coframe_apply_bar, coframeBar_apply_frame, coframeBar_apply_bar, zero_mul, mul_zero,
        sub_zero, sub_self, Finset.sum_const_zero, zero_add]
      have hs : ∑ j : Fin n, ∑ k : Fin n, e.structD j i k *
          ((if k = p then (1 : ℂ) else 0) * (if j = q then 1 else 0)) =
          e.structD q i p := by simp [mul_ite]
      rw [hs, coframeBar_def, e.complexMetric_lie_frame_bar_frame, neg_neg]
    · rw [e.coframeBasis_inr, ← e.formBar_def, e.ceDeriv_formBar]
      simp only [toSumBasis_inr, toSumBasis_inl, evalTwoForm_add, evalTwoForm_smul,
        evalTwoForm_sum, form_def, formBar_def, evalTwoForm_ι_mul_ι, coframe_apply_frame,
        coframe_apply_bar, coframeBar_apply_frame, coframeBar_apply_bar, zero_mul, mul_zero,
        zero_sub, sub_self, Finset.sum_const_zero, zero_add]
      have hs : ∑ j : Fin n, ∑ k : Fin n, e.structD j i k *
          -((if k = q then (1 : ℂ) else 0) * (if j = p then 1 else 0)) =
          -e.structD p i q := by simp [mul_ite]
      rw [hs, coframeBar_def, structD_def]
    · rw [e.coframeBasis_inr, ← e.formBar_def, e.ceDeriv_formBar]
      simp only [toSumBasis_inr, evalTwoForm_add, evalTwoForm_smul, evalTwoForm_sum, form_def,
        formBar_def, evalTwoForm_ι_mul_ι, coframe_apply_bar, coframeBar_apply_bar, zero_mul,
        sub_self, mul_zero, Finset.sum_const_zero, add_zero]
      have hs : ∑ j : Fin n, ∑ k : Fin n, star (e.structC i j k) *
          ((if j = p then (1 : ℂ) else 0) * (if k = q then 1 else 0) -
            (if j = q then 1 else 0) * (if k = p then 1 else 0)) =
          star (e.structC i p q) - star (e.structC i q p) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; congr 1 <;> simp [mul_ite]
      rw [hs, e.structC_skew i q p, star_neg, sub_neg_eq_add, e.lie_bar_bar p q, map_sum]
      have hr : ∑ k : Fin n, e.coframeBar i (star (e.structC k p q) • e.bar k) =
          star (e.structC i p q) := by simp [map_smul, coframeBar_apply_bar]
      rw [hr]; ring
  have hbasis_uv : ∀ s : Fin n ⊕ Fin n,
      evalTwoForm (e.ceDeriv (ExteriorAlgebra.ι ℂ (e.coframeBasis s))) u v =
      -e.coframeBasis s ⁅u, v⁆ := fun s ↦ by
    have hff (a b : Fin n) := by
      simpa only [toSumBasis_inl] using hbasis_α s (Sum.inl a) (Sum.inl b)
    have hfb (a b : Fin n) := by
      simpa only [toSumBasis_inl, toSumBasis_inr] using hbasis_α s (Sum.inl a) (Sum.inr b)
    have hbf (a b : Fin n) := by
      simpa only [toSumBasis_inr, toSumBasis_inl] using hbasis_α s (Sum.inr a) (Sum.inl b)
    have hbb (a b : Fin n) := by
      simpa only [toSumBasis_inr] using hbasis_α s (Sum.inr a) (Sum.inr b)
    conv_lhs => rw [e.eq_sum_frame u, e.eq_sum_frame v]
    conv_rhs => rw [e.eq_sum_frame u, e.eq_sum_frame v]
    rw [evalTwoForm_sum_left, sum_lie, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [evalTwoForm_sum_right, lie_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [evalTwoForm_add_left, evalTwoForm_add_right, evalTwoForm_smul_left,
      evalTwoForm_smul_right, add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul,
      smul_eq_mul, hff, hfb, hbf, hbb]
    ring
  rw [← e.coframeBasis.sum_repr α]
  simp only [map_sum, map_smul, evalTwoForm_sum, evalTwoForm_smul, hbasis_uv, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib, mul_neg]

/-! ### 3. Kähler Form and Power Rules -/

/-- The **Kähler form** `ω = i ∑_{j=0}^{n-1} φ_j ∧ φ̄_j`. -/
def kahlerForm (e : J.UnitaryFrame n) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L)) :=
  Complex.I • ∑ j : Fin n, e.form j * e.formBar j

/-- Definitional unfolding of `UnitaryFrame.kahlerForm`. -/
theorem kahlerForm_def (e : J.UnitaryFrame n) :
    e.kahlerForm = Complex.I • ∑ j : Fin n, e.form j * e.formBar j := rfl

/-- **Unitary-frame invariance of the Kähler form**: `(e.rotate U).kahlerForm = e.kahlerForm`. -/
@[simp, grind =]
theorem kahlerForm_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (e.rotate U).kahlerForm = e.kahlerForm := by
  rw [kahlerForm_def, kahlerForm_def]; congr 1
  simp_rw [e.form_rotate U, e.formBar_rotate U, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hmul : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hunit : ∀ a b : Fin n,
      ∑ i : Fin n, star (U.1 i a) * U.1 i b = if a = b then 1 else 0 := fun a b ↦ by
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) hmul
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hentry
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  trans ∑ b : Fin n, (∑ i : Fin n, star (U.1 i a) * U.1 i b) • (e.form a * e.formBar b)
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  · simp only [hunit, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]

/-- Any two unitary frames produce the exact same Kähler form. -/
theorem kahlerForm_eq_kahlerForm {m : ℕ} (e₁ : J.UnitaryFrame n) (e₂ : J.UnitaryFrame m) :
    e₁.kahlerForm = e₂.kahlerForm := by
  have hnm : n = m := e₁.finrank_holSubalgebra_eq.symm.trans e₂.finrank_holSubalgebra_eq
  subst hnm; obtain ⟨U, rfl⟩ := e₁.exists_unitary_rotate_eq e₂; exact (e₁.kahlerForm_rotate U).symm

/-- `kahlerForm` is fixed by `CliffordAlgebra.involute`. -/
@[simp, grind =]
theorem involute_kahlerForm (e : J.UnitaryFrame n) :
    CliffordAlgebra.involute (Q := 0) e.kahlerForm = e.kahlerForm := by
  rw [kahlerForm_def, map_smul, map_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, involute_form, involute_formBar, neg_mul_neg]

/-- `kahlerForm` commutes with every element of `ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))`. -/
theorem commute_kahlerForm (e : J.UnitaryFrame n)
    (x : ExteriorAlgebra ℂ (Module.Dual ℂ (ℂ ⊗[ℝ] L))) :
    Commute e.kahlerForm x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r e.kahlerForm).symm
  | ι w =>
    rw [Commute, SemiconjBy, kahlerForm_def, smul_mul_assoc, mul_smul_comm]; congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ ExteriorAlgebra.mul_ι_comm_of_two _ _ w
  | mul a b ha hb => exact ha.mul_right hb
  | add a b ha hb => exact ha.add_right hb

/-- Power rule `∂(ω ^ k) = k • (∂ω * ω ^ (k - 1))`. -/
theorem del_kahlerForm_pow (e : J.UnitaryFrame n) (k : ℕ) :
    e.del (e.kahlerForm ^ k) = k • (e.del e.kahlerForm * e.kahlerForm ^ (k - 1)) :=
  ExteriorAlgebra.oddDeriv_pow_of_even_commute _ _ e.involute_kahlerForm
    (e.commute_kahlerForm _) k

/-- Power rule `∂̄(ω ^ k) = k • (∂̄ω * ω ^ (k - 1))`. -/
theorem dbar_kahlerForm_pow (e : J.UnitaryFrame n) (k : ℕ) :
    e.dbar (e.kahlerForm ^ k) = k • (e.dbar e.kahlerForm * e.kahlerForm ^ (k - 1)) :=
  ExteriorAlgebra.oddDeriv_pow_of_even_commute _ _ e.involute_kahlerForm
    (e.commute_kahlerForm _) k

/-- Power rule `d(ω ^ k) = k • (dω * ω ^ (k - 1))`. -/
theorem ceDeriv_kahlerForm_pow (e : J.UnitaryFrame n) (k : ℕ) :
    e.ceDeriv (e.kahlerForm ^ k) = k • (e.ceDeriv e.kahlerForm * e.kahlerForm ^ (k - 1)) := by
  simp only [ceDeriv_def, LinearMap.add_apply, e.del_kahlerForm_pow, e.dbar_kahlerForm_pow,
    add_mul, smul_add]

end HermitianStructure.UnitaryFrame

end CoframeAndDiff

end LieAlgebra
