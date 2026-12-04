module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel
public import PaperLib.LinearAlgebra.QuantumInformation.Lindblad

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# GKSL Lindblad Generators, Conditional Complete Positivity, and Variance Decay

This module develops finite-dimensional Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) quantum
Markov semigroups on `Matrix n n ℂ`, the Hilbert–Schmidt Heisenberg dual superoperator, conditional
complete positivity and the full GKSL generator characterization theorem, existence of stationary
density matrices via Cesàro averaging, the exact carré-du-champ identity, finite-time
Kadison–Schwarz positivity, $L^2(\sigma)$ variance exponential decay under a Poincaré spectral-gap
inequality, GNS detailed balance (`IsGNSReversible`), and concrete depolarizing and qubit
thermal-damping examples with positive and negative separation witnesses.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.InformationTheory.Quantum

open scoped ComplexOrder Kronecker Matrix MatrixOrder Topology

/-! ### 1. Superoperator Exponentials and Hilbert–Schmidt Adjoints -/

section Superoperators

private lemma single_conjTranspose {n : Type*} [DecidableEq n] (a b : n) :
    (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a (1 : ℂ) := by
  ext u v; simp only [Matrix.conjTranspose_apply,
    Matrix.single_apply]; split_ifs <;> simp_all [and_comm]

private lemma isCPMap_conjTranspose {n : Type*} [Finite n] {Λ : Module.End ℂ (Matrix n n ℂ)}
    (hΛ : QuantumInformation.IsCPMap Λ) (X : Matrix n n ℂ) : Λ Xᴴ = (Λ X)ᴴ := by
  let : Fintype n := Fintype.ofFinite n
  obtain ⟨K, hK⟩ := QuantumInformation.isCPMap_iff_exists_kraus.mp hΛ
  rw [hK Xᴴ, hK X, Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma matrix_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    X = ∑ a : n, ∑ b : n, X a b • Matrix.single a b (1 : ℂ) := by
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp),
    Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (by simp)]; simp

private noncomputable def endToMatrix {n : Type*} [DecidableEq n]
    (L : Module.End ℂ (Matrix n n ℂ)) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun p q ↦ L (Matrix.single q.1 q.2 1) p.1 p.2

private def matrixToEnd {n : Type*} [Fintype n] (M : Matrix (n × n) (n × n) ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun X := Matrix.of fun i j ↦ ∑ q : n × n, M (i, j) q * X q.1 q.2
  map_add' X Y := by ext i j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by ext i j; simp [Finset.mul_sum, mul_left_comm]

private lemma matrixToEnd_endToMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (L : Module.End ℂ (Matrix n n ℂ)) : matrixToEnd (endToMatrix L) = L := by
  ext X i j; simp only [matrixToEnd, endToMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Fintype.sum_prod_type]; conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma endToMatrix_matrixToEnd {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix (n × n) (n × n) ℂ) : endToMatrix (matrixToEnd M) = M := by
  ext ⟨i, j⟩ ⟨a, b⟩; simp only [endToMatrix, matrixToEnd, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Matrix.single_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm]) (by simp),
    Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp

private lemma matrixToEnd_one {n : Type*} [Fintype n] [DecidableEq n] :
    matrixToEnd (1 : Matrix (n × n) (n × n) ℂ) = LinearMap.id := by
  ext X i j; simp only [matrixToEnd, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, LinearMap.id_apply]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Prod.ext_iff,
    h.symm]) (by simp), Finset.sum_eq_single j (fun _ _ h ↦ by simp [Prod.ext_iff, h.symm])
    (by simp)]; simp

private lemma matrixToEnd_mul {n : Type*} [Fintype n] (M N : Matrix (n × n) (n × n) ℂ) :
    matrixToEnd (M * N) = (matrixToEnd M).comp (matrixToEnd N) := by
  ext X i j; simp only [matrixToEnd, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

section L2Superop

open scoped Matrix.Norms.L2Operator

private noncomputable def traceCLM (n : Type*) [Fintype n] : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ)

private noncomputable def conjTransposeCLM (n : Type*) [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
  { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add
    map_smul' := fun (c : ℝ) A ↦ by simp }

private lemma hasDerivAt_matrix_of_l2 {n : Type*} [Finite n] {M : ℝ → Matrix n n ℂ}
    {D : Matrix n n ℂ} {t : ℝ} (h : ∀ i j : n, HasDerivAt (fun τ ↦ M τ i j) (D i j) t) :
    HasDerivAt M D t := by
  let : Fintype n := Fintype.ofFinite n; let : DecidableEq n := Classical.decEq n
  exact ((HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const
    (Matrix.single i j (1 : ℂ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦
      matrix_eq_sum_single (M τ))).congr_deriv (matrix_eq_sum_single D).symm

private noncomputable def expSuperopAux {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (L : Module.End ℂ (Matrix n n ℂ)) : Module.End ℂ (Matrix n n ℂ) :=
  matrixToEnd (NormedSpace.exp ((t : ℂ) • endToMatrix L))

/-- The one-parameter linear superoperator exponential `t ↦ exp (t L)` on `Matrix n n ℂ`. -/
noncomputable def expSuperop {n : Type*} [Finite n] (t : ℝ)
    (L : Module.End ℂ (Matrix n n ℂ)) : Module.End ℂ (Matrix n n ℂ) :=
  let : Fintype n := Fintype.ofFinite n; let : DecidableEq n := Classical.decEq n
  expSuperopAux t L

@[simp] theorem expSuperop_zero {n : Type*} [Finite n] (L : Module.End ℂ (Matrix n n ℂ)) :
    expSuperop 0 L = LinearMap.id := by
  let : Fintype n := Fintype.ofFinite n; let : DecidableEq n := Classical.decEq n
  simp only [expSuperop, expSuperopAux, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero,
    matrixToEnd_one]

theorem expSuperop_add {n : Type*} [Finite n] (s t : ℝ) (L : Module.End ℂ (Matrix n n ℂ)) :
    expSuperop (s + t) L = (expSuperop s L).comp (expSuperop t L) := by
  let : Fintype n := Fintype.ofFinite n; let : DecidableEq n := Classical.decEq n
  simp only [expSuperop, expSuperopAux, Complex.ofReal_add, add_smul]
  rw [Matrix.exp_add_of_commute _ _ (((Commute.refl (endToMatrix L)).smul_left
    (s : ℂ)).smul_right (t : ℂ)), matrixToEnd_mul]

theorem expSuperop_comm_gen {n : Type*} [Finite n] (t : ℝ) (L : Module.End ℂ (Matrix n n ℂ)) :
    (expSuperop t L).comp L = L.comp (expSuperop t L) := by
  let : Fintype n := Fintype.ofFinite n; let : DecidableEq n := Classical.decEq n
  have hcomm : Commute (NormedSpace.exp ((t : ℂ) • endToMatrix L)) (endToMatrix L) :=
    ((Commute.refl (endToMatrix L)).smul_left (t : ℂ)).exp_left
  conv_lhs => rw [← matrixToEnd_endToMatrix L]
  conv_rhs => rw [← matrixToEnd_endToMatrix L]
  simp only [expSuperop, expSuperopAux, endToMatrix_matrixToEnd, ← matrixToEnd_mul, hcomm.eq]

theorem hasDerivAt_expSuperop_apply {n : Type*} [Finite n] (L : Module.End ℂ (Matrix n n ℂ))
    (X : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun τ : ℝ ↦ expSuperop τ L X i j) (L (expSuperop t L X) i j) t := by
  let : Fintype n := Fintype.ofFinite n; let : DecidableEq n := Classical.decEq n
  let : NormedAlgebra ℝ (Matrix (n × n) (n × n) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hsmul (τ : ℝ) : τ • endToMatrix L = (τ : ℂ) • endToMatrix L :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) τ (endToMatrix L)
  have hM := ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) (endToMatrix L) t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ congrArg NormedSpace.exp (hsmul τ))).congr_deriv
    (by rw [hsmul t])
  let phi : Matrix (n × n) (n × n) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ matrixToEnd M X i j
      map_add' := fun M₁ M₂ ↦ by simp [matrixToEnd, add_mul, Finset.sum_add_distrib]
      map_smul' := fun (c : ℝ) M ↦ by
        simp [matrixToEnd, Complex.real_smul, Finset.mul_sum, mul_assoc] }
  refine ((phi.hasFDerivAt.comp_hasDerivAt t hM).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  change matrixToEnd (endToMatrix L * NormedSpace.exp ((t : ℂ) • endToMatrix L)) X i j =
    L (matrixToEnd (NormedSpace.exp ((t : ℂ) • endToMatrix L)) X) i j
  rw [matrixToEnd_mul, LinearMap.comp_apply, matrixToEnd_endToMatrix]

private lemma expSuperop_const_of_map_zero {n : Type*} [Finite n]
    {L : Module.End ℂ (Matrix n n ℂ)} {σ : Matrix n n ℂ} (hσ : L σ = 0) (t : ℝ) :
    expSuperop t L σ = σ := by
  ext i j; have hd (τ : ℝ) : HasDerivAt (fun u : ℝ ↦ expSuperop u L σ i j) 0 τ :=
    (hasDerivAt_expSuperop_apply L σ τ i j).congr_deriv (by rw [← LinearMap.comp_apply,
      ← expSuperop_comm_gen τ L, LinearMap.comp_apply, hσ, map_zero, Matrix.zero_apply])
  simpa only [expSuperop_zero, LinearMap.id_apply] using
    is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t 0

end L2Superop

/-- The Hilbert–Schmidt adjoint `Φ†` of a linear superoperator `Φ` on `Matrix n n ℂ`,
characterized by `Tr ((Φ† Y)ᴴ * X) = Tr (Yᴴ * Φ X)`. -/
noncomputable def heisenbergDual {n : Type*} [Finite n] (Φ : Module.End ℂ (Matrix n n ℂ)) :
    Module.End ℂ (Matrix n n ℂ) :=
  let : Fintype n := Fintype.ofFinite n; let : DecidableEq n := Classical.decEq n
  { toFun := fun X ↦ Matrix.of fun i j ↦ ((Φ (Matrix.single i j 1))ᴴ * X).trace
    map_add' := fun X Y ↦ by ext i j; simp [Matrix.mul_add, Matrix.trace_add]
    map_smul' := fun c X ↦ by ext i j; simp [Matrix.trace_smul] }

private lemma heisenbergDual_apply_entry {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) (X : Matrix n n ℂ) (i j : n) :
    heisenbergDual Φ X i j = ((Φ (Matrix.single i j 1))ᴴ * X).trace := by
  dsimp only [heisenbergDual, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]; convert rfl

theorem trace_conjTranspose_mul_heisenbergDual {n : Type*} [Fintype n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) (X Y : Matrix n n ℂ) :
    ((heisenbergDual Φ Y)ᴴ * X).trace = (Yᴴ * Φ X).trace := by
  let : DecidableEq n := Classical.decEq n
  rw [show ((heisenbergDual Φ Y)ᴴ * X).trace = ∑ i : n, ∑ j : n,
      star ((heisenbergDual Φ Y) i j) * X i j by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm]
  simp_rw [heisenbergDual_apply_entry, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]; conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_conjTranspose_mul_single {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (i j : n) : (Mᴴ * Matrix.single i j (1 : ℂ)).trace = star (M i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply]; rw [Finset.sum_eq_single j (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
      by simp [h.symm]) (by simp), Finset.sum_eq_single i (fun _ _ h ↦ by simp [h.symm]) (by simp)]
  simp

private lemma matrix_eq_of_trace_conjTranspose_mul_eq {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (h : ∀ X : Matrix n n ℂ, (Aᴴ * X).trace = (Bᴴ * X).trace) : A = B := by
  let : DecidableEq n := Classical.decEq n; ext i j; exact star_injective <| by
    simpa only [trace_conjTranspose_mul_single] using h (Matrix.single i j (1 : ℂ))

theorem heisenbergDual_eq_iff {n : Type*} [Fintype n] {Φ Ψ : Module.End ℂ (Matrix n n ℂ)} :
    heisenbergDual Φ = Ψ ↔ ∀ X Y : Matrix n n ℂ, (Yᴴ * Φ X).trace = ((Ψ Y)ᴴ * X).trace :=
  ⟨fun h X Y ↦ by subst h; exact (trace_conjTranspose_mul_heisenbergDual Φ X Y).symm,
    fun h ↦ LinearMap.ext fun Y ↦ matrix_eq_of_trace_conjTranspose_mul_eq fun X ↦ by
      rw [trace_conjTranspose_mul_heisenbergDual, h X Y]⟩

@[simp] theorem heisenbergDual_id {n : Type*} [Finite n] :
    heisenbergDual (LinearMap.id : Module.End ℂ (Matrix n n ℂ)) = LinearMap.id := by
  let : Fintype n := Fintype.ofFinite n; rw [heisenbergDual_eq_iff]; exact fun _ _ ↦ rfl

theorem heisenbergDual_comp {n : Type*} [Finite n] (Φ Ψ : Module.End ℂ (Matrix n n ℂ)) :
    heisenbergDual (Φ.comp Ψ) = (heisenbergDual Ψ).comp (heisenbergDual Φ) := by
  let : Fintype n := Fintype.ofFinite n; rw [heisenbergDual_eq_iff]; intro X Y
  simp only [LinearMap.comp_apply, trace_conjTranspose_mul_heisenbergDual]

@[simp] theorem heisenbergDual_heisenbergDual {n : Type*} [Finite n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) : heisenbergDual (heisenbergDual Φ) = Φ := by
  let : Fintype n := Fintype.ofFinite n; rw [heisenbergDual_eq_iff]; intro X Y
  simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using
    congrArg star (trace_conjTranspose_mul_heisenbergDual Φ Y X)

private lemma endToMatrix_heisenbergDual {n : Type*} [Finite n] [DecidableEq n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) : endToMatrix (heisenbergDual Φ) = (endToMatrix Φ)ᴴ := by
  let : Fintype n := Fintype.ofFinite n; ext ⟨i, j⟩ ⟨a, b⟩; rw [endToMatrix, Matrix.of_apply,
    heisenbergDual_apply_entry, Matrix.conjTranspose_apply, endToMatrix, Matrix.of_apply,
    trace_conjTranspose_mul_single]

theorem heisenbergDual_expSuperop {n : Type*} [Finite n]
    (t : ℝ) (L : Module.End ℂ (Matrix n n ℂ)) :
    heisenbergDual (expSuperop t L) = expSuperop t (heisenbergDual L) := by
  let : Fintype n := Fintype.ofFinite n; let : DecidableEq n := Classical.decEq n
  have hM : endToMatrix (expSuperopAux t (heisenbergDual L)) =
      (endToMatrix (expSuperopAux t L))ᴴ := by
    simp only [expSuperopAux, endToMatrix_matrixToEnd, endToMatrix_heisenbergDual]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
  change heisenbergDual (expSuperopAux t L) = expSuperopAux t (heisenbergDual L)
  rw [← matrixToEnd_endToMatrix (heisenbergDual (expSuperopAux t L)), endToMatrix_heisenbergDual,
    ← hM, matrixToEnd_endToMatrix]

theorem heisenbergDual_one_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) :
    heisenbergDual Φ 1 = 0 ↔ ∀ X : Matrix n n ℂ, (Φ X).trace = 0 :=
  ⟨fun h X ↦ by simpa [h] using (trace_conjTranspose_mul_heisenbergDual Φ X 1).symm,
    fun h ↦ matrix_eq_of_trace_conjTranspose_mul_eq fun X ↦ by
      simp [trace_conjTranspose_mul_heisenbergDual, h X]⟩

theorem heisenbergDual_one_eq_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    (Φ : Module.End ℂ (Matrix n n ℂ)) :
    heisenbergDual Φ 1 = 1 ↔ ∀ X : Matrix n n ℂ, (Φ X).trace = X.trace :=
  ⟨fun h X ↦ by simpa [h] using (trace_conjTranspose_mul_heisenbergDual Φ X 1).symm,
    fun h ↦ matrix_eq_of_trace_conjTranspose_mul_eq fun X ↦ by
      simp [trace_conjTranspose_mul_heisenbergDual, h X]⟩

theorem trace_mul_heisenbergDual_of_conjTranspose {n : Type*} [Fintype n]
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ) (X Y : Matrix n n ℂ) :
    (X * heisenbergDual Φ Y).trace = (Φ X * Y).trace := by
  rw [show (X * heisenbergDual Φ Y).trace = star (((heisenbergDual Φ Y)ᴴ * Xᴴ).trace) by
    simp [← Matrix.trace_conjTranspose], trace_conjTranspose_mul_heisenbergDual,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hΦ X, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

theorem heisenbergDual_conjTranspose {n : Type*} [Finite n]
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ) (Y : Matrix n n ℂ) :
    heisenbergDual Φ Yᴴ = (heisenbergDual Φ Y)ᴴ := by
  let : Fintype n := Fintype.ofFinite n; refine matrix_eq_of_trace_conjTranspose_mul_eq fun X ↦ ?_
  rw [trace_conjTranspose_mul_heisenbergDual, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm, ← trace_mul_heisenbergDual_of_conjTranspose hΦ X Y,
    Matrix.trace_mul_comm, Matrix.conjTranspose_conjTranspose]

theorem isCPMap_heisenbergDual_of_isCPMap {n : Type*} [Finite n]
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : QuantumInformation.IsCPMap Φ) :
    QuantumInformation.IsCPMap (heisenbergDual Φ) := by
  let : Fintype n := Fintype.ofFinite n
  obtain ⟨K, hK⟩ := QuantumInformation.isCPMap_iff_exists_kraus.mp hΦ
  rw [show heisenbergDual Φ = ∑ s : n × n, QuantumInformation.krausConjLinearMap (K s)ᴴ by
    rw [heisenbergDual_eq_iff]; intro X Y; simp only [LinearMap.sum_apply,
      QuantumInformation.krausConjLinearMap_apply, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Finset.sum_mul,
      Matrix.trace_sum, hK X, Matrix.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (K s)ᴴ]; simp only [Matrix.mul_assoc]]
  exact QuantumInformation.isCPMap_sum Finset.univ _ fun s _ ↦ QuantumInformation.isCPMap_conj _

end Superoperators

/-! ### 2. GKSL Lindblad Generators and CPTP Semigroups -/

/-- A finite-dimensional Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator parametrized
by a Hermitian Hamiltonian `hamiltonian` and jump operators `jumpOps : ι → Matrix n n ℂ`. -/
@[ext]
structure GKSLLindbladGenerator (n ι : Type*) [Fintype n] [Fintype ι] where
  /-- The Hermitian Hamiltonian operator driving coherent unitary evolution. -/
  hamiltonian : Matrix n n ℂ
  hamiltonian_isHermitian : hamiltonian.IsHermitian
  /-- The indexed family of Lindblad jump (collapse) operators. -/
  jumpOps : ι → Matrix n n ℂ

namespace GKSLLindbladGenerator

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- The Schrödinger-picture GKSL superoperator `QuantumInformation.lindbladOp H L`. -/
noncomputable def toLinearMap (G : GKSLLindbladGenerator n ι) : Module.End ℂ (Matrix n n ℂ) :=
  QuantumInformation.lindbladOp G.hamiltonian G.jumpOps

theorem toLinearMap_def (G : GKSLLindbladGenerator n ι) :
    G.toLinearMap = QuantumInformation.lindbladOp G.hamiltonian G.jumpOps := by rfl

@[simp, grind =] theorem toLinearMap_apply (G : GKSLLindbladGenerator n ι) (ρ : Matrix n n ℂ) :
    G.toLinearMap ρ = QuantumInformation.lindbladOp G.hamiltonian G.jumpOps ρ := by rfl

theorem toLinearMap_conjTranspose (G : GKSLLindbladGenerator n ι) (ρ : Matrix n n ℂ) :
    (G.toLinearMap ρ)ᴴ = G.toLinearMap ρᴴ :=
  QuantumInformation.lindbladOp_conjTranspose G.hamiltonian_isHermitian G.jumpOps ρ

theorem trace_toLinearMap_apply (G : GKSLLindbladGenerator n ι) (ρ : Matrix n n ℂ) :
    (G.toLinearMap ρ).trace = 0 :=
  QuantumInformation.trace_lindbladOp_eq_zero G.hamiltonian G.jumpOps ρ

/-- The Heisenberg-picture GKSL generator `G.toLinearMap†`. -/
noncomputable def heisenbergDual (G : GKSLLindbladGenerator n ι) : Module.End ℂ (Matrix n n ℂ) :=
  PaperLib.InformationTheory.Quantum.heisenbergDual G.toLinearMap

theorem heisenbergDual_def (G : GKSLLindbladGenerator n ι) : G.heisenbergDual =
    PaperLib.InformationTheory.Quantum.heisenbergDual G.toLinearMap := by rfl

theorem heisenbergDual_apply (G : GKSLLindbladGenerator n ι) (A : Matrix n n ℂ) :
    G.heisenbergDual A = Complex.I • (G.hamiltonian * A - A * G.hamiltonian) +
      ∑ k, (G.jumpOps k)ᴴ * A * G.jumpOps k - (1 / 2 : ℂ) •
        ((∑ k, (G.jumpOps k)ᴴ * G.jumpOps k) * A + A * (∑ k, (G.jumpOps k)ᴴ * G.jumpOps k)) := by
  refine matrix_eq_of_trace_conjTranspose_mul_eq fun X ↦ ?_
  rw [heisenbergDual_def, trace_conjTranspose_mul_heisenbergDual, toLinearMap_apply,
    QuantumInformation.lindbladOp_apply, QuantumInformation.lindbladian_apply]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    show star Complex.I = -Complex.I by simp, show star (1 / 2 : ℂ) = 1 / 2 by simp,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    G.hamiltonian_isHermitian.eq, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_sum, Matrix.mul_sum, Finset.sum_mul, smul_eq_mul, Matrix.mul_assoc]
  simp_rw [show ∀ k, (Aᴴ * (G.jumpOps k * (X * (G.jumpOps k)ᴴ))).trace =
      ((G.jumpOps k)ᴴ * (Aᴴ * (G.jumpOps k * X))).trace from fun k ↦ by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (G.jumpOps k)ᴴ]
        simp only [Matrix.mul_assoc],
    show ∀ k, (Aᴴ * (X * ((G.jumpOps k)ᴴ * G.jumpOps k))).trace =
      ((G.jumpOps k)ᴴ * (G.jumpOps k * (Aᴴ * X))).trace from fun k ↦ by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Aᴴ * X) _]; simp only [Matrix.mul_assoc]]
  rw [← Matrix.mul_assoc Aᴴ X G.hamiltonian, Matrix.trace_mul_comm (Aᴴ * X) G.hamiltonian]; ring

theorem heisenbergDual_conjTranspose (G : GKSLLindbladGenerator n ι) (A : Matrix n n ℂ) :
    G.heisenbergDual Aᴴ = (G.heisenbergDual A)ᴴ :=
  PaperLib.InformationTheory.Quantum.heisenbergDual_conjTranspose
    (fun X ↦ (G.toLinearMap_conjTranspose X).symm) A

@[simp] theorem heisenbergDual_one [DecidableEq n] (G : GKSLLindbladGenerator n ι) :
    G.heisenbergDual 1 = 0 := by
  rw [heisenbergDual_def, heisenbergDual_one_eq_zero_iff]; exact G.trace_toLinearMap_apply

/-- The Schrödinger-picture Markov semigroup `t ↦ exp (t G.toLinearMap)`. -/
noncomputable def semigroup (G : GKSLLindbladGenerator n ι) (t : ℝ) :
    Module.End ℂ (Matrix n n ℂ) := expSuperop t G.toLinearMap

theorem semigroup_def (G : GKSLLindbladGenerator n ι) (t : ℝ) :
    G.semigroup t = expSuperop t G.toLinearMap := by rfl

@[simp, grind =] theorem semigroup_apply (G : GKSLLindbladGenerator n ι) (t : ℝ)
    (ρ : Matrix n n ℂ) : G.semigroup t ρ = expSuperop t G.toLinearMap ρ := by rfl

@[simp] theorem semigroup_zero (G : GKSLLindbladGenerator n ι) : G.semigroup 0 = LinearMap.id :=
  expSuperop_zero G.toLinearMap

theorem semigroup_add (G : GKSLLindbladGenerator n ι) (s t : ℝ) :
    G.semigroup (s + t) = (G.semigroup s).comp (G.semigroup t) := expSuperop_add s t G.toLinearMap

/-- The Heisenberg-picture Markov semigroup `t ↦ (G.semigroup t)†`. -/
noncomputable def heisenbergSemigroup (G : GKSLLindbladGenerator n ι) (t : ℝ) :
    Module.End ℂ (Matrix n n ℂ) :=
  PaperLib.InformationTheory.Quantum.heisenbergDual (G.semigroup t)

theorem heisenbergSemigroup_def (G : GKSLLindbladGenerator n ι) (t : ℝ) : G.heisenbergSemigroup t =
    PaperLib.InformationTheory.Quantum.heisenbergDual (G.semigroup t) := by rfl

@[simp, grind =] theorem heisenbergSemigroup_apply (G : GKSLLindbladGenerator n ι) (t : ℝ)
    (A : Matrix n n ℂ) : G.heisenbergSemigroup t A =
      PaperLib.InformationTheory.Quantum.heisenbergDual (G.semigroup t) A := by rfl

theorem heisenbergSemigroup_eq_expSuperop (G : GKSLLindbladGenerator n ι) (t : ℝ) :
    G.heisenbergSemigroup t = expSuperop t G.heisenbergDual :=
  heisenbergDual_expSuperop t G.toLinearMap

@[simp] theorem heisenbergSemigroup_zero (G : GKSLLindbladGenerator n ι) :
    G.heisenbergSemigroup 0 = LinearMap.id := by
  rw [heisenbergSemigroup_def, semigroup_zero, heisenbergDual_id]

theorem heisenbergSemigroup_add (G : GKSLLindbladGenerator n ι) (s t : ℝ) :
    G.heisenbergSemigroup (s + t) = (G.heisenbergSemigroup s).comp (G.heisenbergSemigroup t) := by
  simp only [heisenbergSemigroup_eq_expSuperop, expSuperop_add]

private lemma blockLift_lindbladOp (k : Type*) [Fintype k] [DecidableEq k]
    (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) (M : Matrix (k × n) (k × n) ℂ) :
    QuantumInformation.blockLift k (QuantumInformation.lindbladOp H L) M =
      QuantumInformation.lindbladOp ((1 : Matrix k k ℂ) ⊗ₖ H)
        (fun a ↦ (1 : Matrix k k ℂ) ⊗ₖ L a) M := by
  have hmulL (A : Matrix n n ℂ) (r s : k) (i j : n) : ((1 : Matrix k k ℂ) ⊗ₖ A * M) (r, i)
      (s, j) = (A * Matrix.of fun a b ↦ M (r, a) (s, b)) i j := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply]; rw [Finset.sum_eq_single r (fun _ _ h ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm]) (by simp)]; simp
  have hmulR (A : Matrix n n ℂ) (r s : k) (i j : n) : (M * (1 : Matrix k k ℂ) ⊗ₖ A) (r, i)
      (s, j) = ((Matrix.of fun a b ↦ M (r, a) (s, b)) * A) i j := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply]; rw [Finset.sum_eq_single s (fun _ _ h ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)]; simp
  have hS : (∑ a : ι, ((1 : Matrix k k ℂ) ⊗ₖ L a)ᴴ * ((1 : Matrix k k ℂ) ⊗ₖ L a)) =
      (1 : Matrix k k ℂ) ⊗ₖ (∑ a : ι, (L a)ᴴ * L a) := by
    simp_rw [Matrix.conjTranspose_kronecker, Matrix.isHermitian_one.eq, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]; ext ⟨r, i⟩ ⟨s, j⟩; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
  ext ⟨r, i⟩ ⟨s, j⟩; rw [QuantumInformation.blockLift_apply, QuantumInformation.lindbladOp_apply,
    QuantumInformation.lindbladian_apply, QuantumInformation.lindbladOp_apply,
    QuantumInformation.lindbladian_apply]; simp only [Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [show (∑ a : ι, ((1 : Matrix k k ℂ) ⊗ₖ L a) * M * ((1 : Matrix k k ℂ) ⊗ₖ L a)ᴴ) (r, i)
      (s, j) = QuantumInformation.blockLift k (QuantumInformation.krausMap L) M (r, i) (s, j) by
    simpa only [QuantumInformation.krausMap_apply, QuantumInformation.ampliation_apply,
      QuantumInformation.blockLift_apply] using congrFun (congrFun
        (QuantumInformation.ampliation_krausMap k L M).symm (r, i)) (s, j),
    QuantumInformation.blockLift_apply]; dsimp only
  rw [QuantumInformation.krausMap_apply, Matrix.sum_apply, hmulL H r s i j, hmulR H r s i j, hS,
    hmulL _ r s i j, hmulR _ r s i j]

theorem semigroup_isQuantumChannel (G : GKSLLindbladGenerator n ι) {t : ℝ} (ht : 0 ≤ t) :
    QuantumInformation.IsQuantumChannel (G.semigroup t) := by
  let : DecidableEq n := Classical.decEq n
  open scoped Matrix.Norms.L2Operator in
  rw [QuantumInformation.isQuantumChannel_iff, QuantumInformation.isCPMap_iff]
  refine ⟨fun k M hM ↦ ?_, fun X ↦ ?_⟩
  · let ρ : ℝ → Matrix (Fin k × n) (Fin k × n) ℂ :=
      fun τ ↦ QuantumInformation.blockLift (Fin k) (G.semigroup τ) M
    have hderiv (τ : ℝ) : HasDerivAt ρ (QuantumInformation.lindbladOp
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ G.hamiltonian)
        (fun a ↦ (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ G.jumpOps a) (ρ τ)) τ :=
      (hasDerivAt_matrix_of_l2 (M := ρ)
        (D := QuantumInformation.blockLift (Fin k) (G.toLinearMap.comp (G.semigroup τ)) M)
        fun p q ↦ by
          simpa only [ρ, semigroup_apply, QuantumInformation.blockLift_apply,
            LinearMap.comp_apply] using hasDerivAt_expSuperop_apply G.toLinearMap
              (Matrix.of fun a b ↦ M (p.1, a) (q.1, b)) τ p.2 q.2).congr_deriv (by
        rw [QuantumInformation.blockLift_comp, G.toLinearMap_def, blockLift_lindbladOp])
    exact QuantumInformation.posSemidef_of_hasDerivAt_lindbladOp continuous_const (fun _ ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.isHermitian_one.eq,
        G.hamiltonian_isHermitian.eq]) hderiv
      (by simpa only [ρ, semigroup_zero, QuantumInformation.blockLift_id] using hM) ht
  · have htr (τ : ℝ) : HasDerivAt (fun u : ℝ ↦ (G.semigroup u X).trace) 0 τ :=
      ((traceCLM n).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_matrix_of_l2 fun i j ↦
        hasDerivAt_expSuperop_apply G.toLinearMap X τ i j)).congr_deriv
        (G.trace_toLinearMap_apply (G.semigroup τ X))
    simpa only [semigroup_zero, LinearMap.id_apply] using is_const_of_deriv_eq_zero
      (fun τ ↦ (htr τ).differentiableAt) (fun τ ↦ (htr τ).deriv) t 0

theorem semigroup_eq_self_of_toLinearMap_eq_zero (G : GKSLLindbladGenerator n ι)
    {σ : Matrix n n ℂ} (hσ : G.toLinearMap σ = 0) (t : ℝ) : G.semigroup t σ = σ :=
  expSuperop_const_of_map_zero hσ t

theorem heisenbergSemigroup_one (G : GKSLLindbladGenerator n ι) [DecidableEq n]
    {t : ℝ} (ht : 0 ≤ t) : G.heisenbergSemigroup t 1 = 1 :=
  (heisenbergDual_one_eq_one_iff (G.semigroup t)).mpr (G.semigroup_isQuantumChannel ht).trace_eq

end GKSLLindbladGenerator

/-! ### 3. Conditional Complete Positivity and the GKSL Characterization Theorem -/

/-- A linear superoperator `L : Module.End ℂ (Matrix n n ℂ)` is conditionally completely
positive (CCP) if its Choi matrix is positive semidefinite on the trace-zero subspace
`{w : n × n → ℂ | ∑ k, w (k, k) = 0}`. -/
def IsConditionallyCompletelyPositive {n : Type*} [Fintype n] [DecidableEq n]
    (L : Module.End ℂ (Matrix n n ℂ)) : Prop := ∀ w : n × n → ℂ,
  (∑ k : n, w (k, k)) = 0 → 0 ≤ (star w ⬝ᵥ (QuantumInformation.choiMatrix L *ᵥ w)).re

theorem isConditionallyCompletelyPositive_def {n : Type*} [Fintype n] [DecidableEq n]
    (L : Module.End ℂ (Matrix n n ℂ)) : IsConditionallyCompletelyPositive L = (∀ w : n × n → ℂ,
      (∑ k : n, w (k, k)) = 0 → 0 ≤ (star w ⬝ᵥ (QuantumInformation.choiMatrix L *ᵥ w)).re) := by
  rfl

@[grind =] theorem isConditionallyCompletelyPositive_iff {n : Type*} [Fintype n]
    [DecidableEq n] {L : Module.End ℂ (Matrix n n ℂ)} : IsConditionallyCompletelyPositive L ↔
      ∀ w : n × n → ℂ, (∑ k : n, w (k, k)) = 0 →
        0 ≤ (star w ⬝ᵥ (QuantumInformation.choiMatrix L *ᵥ w)).re := Iff.rfl

private lemma choiMatrix_id_quad {n : Type*} [Fintype n] [DecidableEq n] (w : n × n → ℂ) :
    star w ⬝ᵥ (QuantumInformation.choiMatrix (LinearMap.id : Module.End ℂ (Matrix n n ℂ)) *ᵥ w) =
      star (∑ a : n, w (a, a)) * (∑ b : n, w (b, b)) := by
  simp only [dotProduct, Matrix.mulVec, QuantumInformation.choiMatrix_apply, LinearMap.id_apply,
    Matrix.single_apply, Fintype.sum_prod_type, Pi.star_apply]
  rw [show (∑ a : n, ∑ i : n, star (w (a, i)) * ∑ b : n, ∑ j : n, (if a = i ∧ b = j then
      (1 : ℂ) else 0) * w (b, j)) = ∑ a : n, star (w (a, a)) * ∑ b : n, w (b, b) from
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [h.symm]) (by simp)]
      exact congrArg _ (Finset.sum_congr rfl fun b _ ↦ by
        rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp),
    ← Finset.sum_mul, star_sum]

private lemma choiMatrix_isHermitian_of_conjTranspose {n : Type*} [DecidableEq n]
    {L : Module.End ℂ (Matrix n n ℂ)} (hHerm : ∀ X : Matrix n n ℂ, L Xᴴ = (L X)ᴴ) :
    (QuantumInformation.choiMatrix L).IsHermitian := by
  ext ⟨a, i⟩ ⟨b, j⟩; rw [Matrix.conjTranspose_apply, QuantumInformation.choiMatrix_apply L
    (b, j) (a, i), QuantumInformation.choiMatrix_apply, ← single_conjTranspose a b, hHerm,
    Matrix.conjTranspose_apply, star_star]

private lemma choiMatrix_inj {n : Type*} [Finite n] [DecidableEq n]
    {L₁ L₂ : Module.End ℂ (Matrix n n ℂ)}
    (h : QuantumInformation.choiMatrix L₁ = QuantumInformation.choiMatrix L₂) : L₁ = L₂ := by
  let : Fintype n := Fintype.ofFinite n; ext X i j
  conv_lhs => rw [matrix_eq_sum_single X]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ congrArg (X a b * ·) ?_
  simpa only [QuantumInformation.choiMatrix_apply] using congrFun (congrFun h (a, i)) (b, j)

private lemma trace_eq_zero_of_isQuantumChannel_semigroup {n : Type*} [Fintype n] [DecidableEq n]
    {L : Module.End ℂ (Matrix n n ℂ)}
    (hL : ∀ t : ℝ, 0 ≤ t → QuantumInformation.IsQuantumChannel (expSuperop t L)) :
    heisenbergDual L 1 = 0 := by
  rw [heisenbergDual_one_eq_zero_iff]; intro X
  open scoped Matrix.Norms.L2Operator in
  have hd : HasDerivAt (fun t : ℝ ↦ (expSuperop t L X).trace) (L X).trace 0 :=
    ((traceCLM n).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_matrix_of_l2 fun i j ↦
      hasDerivAt_expSuperop_apply L X 0 i j)).congr_deriv (by simp [traceCLM])
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt
    ((hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) X.trace).congr
      (fun t ht ↦ (hL t ht).trace_eq X) (by simp))

private lemma conjTranspose_of_isQuantumChannel_semigroup {n : Type*} [Fintype n]
    {L : Module.End ℂ (Matrix n n ℂ)}
    (hL : ∀ t : ℝ, 0 ≤ t → QuantumInformation.IsQuantumChannel (expSuperop t L))
    (X : Matrix n n ℂ) : L Xᴴ = (L X)ᴴ := by
  ext i j
  have h1 : HasDerivAt (fun t : ℝ ↦ expSuperop t L Xᴴ i j) (L Xᴴ i j) 0 := by
    simpa only [expSuperop_zero, LinearMap.id_apply] using hasDerivAt_expSuperop_apply L Xᴴ 0 i j
  have h2 : HasDerivAt (fun t ↦ star (expSuperop t L X j i)) (star (L X j i)) 0 := by
    convert Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_expSuperop_apply L X 0 j i) <;> first | rfl | simp [expSuperop_zero]
  exact sub_eq_zero.mp ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
    ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).hasDerivWithinAt
    ((hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℂ)).congr (fun t ht ↦ by
      dsimp only [Pi.sub_apply]; rw [isCPMap_conjTranspose (hL t ht).isCPMap X,
        Matrix.conjTranspose_apply, sub_self]) (by simp)))

private lemma condCP_of_isQuantumChannel_semigroup {n : Type*} [Fintype n] [DecidableEq n]
    {L : Module.End ℂ (Matrix n n ℂ)}
    (hL : ∀ t : ℝ, 0 ≤ t → QuantumInformation.IsQuantumChannel (expSuperop t L)) :
    IsConditionallyCompletelyPositive L := by
  intro w hw
  let f : ℝ → ℝ := fun t ↦ (star w ⬝ᵥ (QuantumInformation.choiMatrix (expSuperop t L) *ᵥ w)).re
  have hf_deriv : HasDerivAt f (star w ⬝ᵥ (QuantumInformation.choiMatrix L *ᵥ w)).re 0 := by
    have hsum (Φ : Module.End ℂ (Matrix n n ℂ)) : (star w ⬝ᵥ (QuantumInformation.choiMatrix Φ *ᵥ
        w)).re = ∑ p : n × n, ∑ q : n × n, (star (w p) * Φ (Matrix.single p.1 q.1 1) p.2 q.2 *
          w q).re := by
      simp only [dotProduct, Matrix.mulVec, QuantumInformation.choiMatrix_apply, Complex.re_sum,
        Finset.mul_sum, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
    have hd : HasDerivAt (fun t ↦ ∑ p : n × n, ∑ q : n × n, (star (w p) * expSuperop t L
        (Matrix.single p.1 q.1 1) p.2 q.2 * w q).re) (∑ p : n × n, ∑ q : n × n,
          (star (w p) * L (Matrix.single p.1 q.1 1) p.2 q.2 * w q).re) 0 :=
      HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦ by
        simpa only [expSuperop_zero, LinearMap.id_apply, Function.comp_def, Complex.reCLM_apply]
          using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (((hasDerivAt_expSuperop_apply L
            (Matrix.single p.1 q.1 1) 0 p.2 q.2).const_mul (star (w p))).mul_const (w q))
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      hsum (expSuperop t L))).congr_deriv (hsum L).symm
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp
    (hf_deriv.hasDerivWithinAt (s := Set.Ioi 0))).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ⟨ht, ne_of_gt ht⟩)) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
  rw [slope_def_field, show f 0 = 0 by simp [f, expSuperop_zero, choiMatrix_id_quad, hw],
    sub_zero, sub_zero]
  exact div_nonneg ((QuantumInformation.isCPMap_iff_choiMatrix_posSemidef.mp
    (hL t ht.le).isCPMap).re_dotProduct_nonneg w) ht.le

private lemma gksl_generator_exists_of_condCP {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {L : Module.End ℂ (Matrix n n ℂ)} (hTr : heisenbergDual L 1 = 0)
    (hHerm : ∀ X, L Xᴴ = (L X)ᴴ) (hCCP : IsConditionallyCompletelyPositive L) :
    ∃ G : GKSLLindbladGenerator n (n × n), (∀ s, (G.jumpOps s).trace = 0) ∧ L = G.toLinearMap := by
  let N : ℂ := (Fintype.card n : ℂ); have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Ω : n × n → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  have hΩ_star : star Ω = Ω := funext fun _ ↦ by dsimp [Ω]; split_ifs <;> simp
  have hΩ (x : n × n) : star (Ω x) = Ω x := congrFun hΩ_star x
  have hΩ_dot : star Ω ⬝ᵥ Ω = N := by simp [dotProduct, Ω, N, Fintype.sum_prod_type]
  let P : Matrix (n × n) (n × n) ℂ := N⁻¹ • Matrix.vecMulVec Ω (star Ω)
  let Q : Matrix (n × n) (n × n) ℂ := 1 - P; let C := QuantumInformation.choiMatrix L
  have hC_herm : C.IsHermitian := choiMatrix_isHermitian_of_conjTranspose hHerm
  have hP_herm : P.IsHermitian := by ext p q; simp [P, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply, show star N⁻¹ = N⁻¹ by simp [N], hΩ, mul_comm]
  have hQ_herm : Q.IsHermitian := Matrix.IsHermitian.sub Matrix.isHermitian_one hP_herm
  have hQ_mul_Ω : Q *ᵥ Ω = 0 := funext fun p ↦ by
    simp only [Q, P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [show (Matrix.vecMulVec Ω (star Ω) *ᵥ Ω) p = Ω p * (star Ω ⬝ᵥ Ω) by
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc], hΩ_dot]
    field_simp [hN]; ring
  have hQ_diag_zero (x : n × n → ℂ) : (∑ k : n, (Q *ᵥ x) (k, k)) = 0 := by
    rw [show (∑ k : n, (Q *ᵥ x) (k, k)) = star Ω ⬝ᵥ (Q *ᵥ x) by
      simp only [dotProduct, hΩ_star, Ω, Fintype.sum_prod_type]
      exact (Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.sum_eq_single a (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp).symm,
      Matrix.dotProduct_mulVec, ← hQ_herm.eq, ← Matrix.star_mulVec, hQ_mul_Ω, star_zero,
      zero_dotProduct]
  let D : Matrix (n × n) (n × n) ℂ := Q * C * Q
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    simp [D, Matrix.IsHermitian, Matrix.conjTranspose_mul, hQ_herm.eq, hC_herm.eq,
      Matrix.mul_assoc]) fun x ↦ by
    rw [show star x ⬝ᵥ (D *ᵥ x) = star (Q *ᵥ x) ⬝ᵥ (C *ᵥ (Q *ᵥ x)) by
      rw [Matrix.star_mulVec, hQ_herm.eq, ← Matrix.dotProduct_mulVec]
      simp only [D, Matrix.mulVec_mulVec, Matrix.mul_assoc]]
    exact RCLike.nonneg_iff.mpr ⟨hCCP (Q *ᵥ x) (hQ_diag_zero x),
      hC_herm.im_star_dotProduct_mulVec_self (Q *ᵥ x)⟩
  let S : Matrix (n × n) (n × n) ℂ := cfc Real.sqrt D
  have hS_herm : S.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ D)
  have hSS : S * S = D := by
    rw [← cfc_mul Real.sqrt Real.sqrt D Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn, cfc_congr fun x hx ↦ Real.mul_self_sqrt
        (spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.mpr hD_psd) hx),
      cfc_id' ℝ D hD_psd.1.isSelfAdjoint]
  let L_op : (n × n) → Matrix n n ℂ := fun s ↦ Matrix.of fun i a ↦ S (a, i) s
  have hL_trace (s : n × n) : (L_op s).trace = 0 := by
    have h0 : (star (S *ᵥ Ω) ⬝ᵥ (S *ᵥ Ω)).re = 0 := by
      rw [Matrix.star_mulVec, hS_herm.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hSS]
      simp [D, ← Matrix.mulVec_mulVec, hQ_mul_Ω]
    have hn (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Complex.mul_re]
    have hSΩ : S *ᵥ Ω = 0 := funext fun p ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sq_nonneg ‖(S *ᵥ Ω) q‖).mp (by
        simpa only [dotProduct, Complex.re_sum, Pi.star_apply, hn] using h0) p (Finset.mem_univ p)
    have hs := congrArg star (congrFun hSΩ s)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, star_zero, star_sum, star_mul'] at hs
    simp only [Matrix.trace, Matrix.diag_apply, L_op, Matrix.of_apply]; rw [← hs]
    simp only [Ω, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h.symm]) (by simp)]
      simp [hS_herm.apply (k, k) s]
  have hchoi_kraus : QuantumInformation.choiMatrix (QuantumInformation.krausMap L_op) = D := by
    ext ⟨a, i⟩ ⟨b, j⟩; simp only [QuantumInformation.choiMatrix_apply,
      QuantumInformation.krausMap_apply, Matrix.sum_apply]; rw [← hSS, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [L_op, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.single_apply]
    simp_rw [show ∀ y : n, (∑ x : n, S (x, i) s * if a = x ∧ b = y then (1 : ℂ) else 0) =
      if b = y then S (a, i) s else 0 from fun y ↦ by by_cases hy : b = y <;> simp [hy]]
    rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
    simp only [↓reduceIte]; exact congrArg (S (a, i) s * ·) (hS_herm.apply s (b, j))
  let v : n × n → ℂ := C *ᵥ Ω; let α : ℂ := N⁻¹ * (star Ω ⬝ᵥ v)
  have hv_re : star (star Ω ⬝ᵥ v) = star Ω ⬝ᵥ v := by
    simp only [v, dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun x _ ↦ by rw [hC_herm.apply y x]; ring
  let K : Matrix n n ℂ :=
    Matrix.of fun i a ↦ N⁻¹ * v (a, i) - (1 / 2 : ℂ) * N⁻¹ * α * (if a = i then 1 else 0)
  let driftMap : Module.End ℂ (Matrix n n ℂ) :=
    { toFun := fun X ↦ K * X + X * Kᴴ, map_smul' := fun c X ↦ by simp
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel }
  have hchoi_drift : QuantumInformation.choiMatrix driftMap = C * P + P * C - P * C * P := by
    have hPC (p q : n × n) : (P * C) p q = N⁻¹ * Ω p * star (v q) := by
      simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        hΩ_star, v, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hC_herm.apply x q, hΩ x]; ring
    have hCP (p q : n × n) : (C * P) p q = N⁻¹ * v p * star (Ω q) := by
      simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        smul_eq_mul, v, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    ext ⟨a, i⟩ ⟨b, j⟩
    have hdot_v : ∑ x : n × n, star (v x) * Ω x = star Ω ⬝ᵥ v := by
      simpa only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm] using hv_re
    have hPCP : (P * C * P) (a, i) (b, j) = N⁻¹ * α * Ω (a, i) * star (Ω (b, j)) := by
      rw [Matrix.mul_apply]; simp_rw [hPC]; simp only [P, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, α, ← hdot_v, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hL1 : (K * Matrix.single a b (1 : ℂ)) i j = K i a * star (Ω (b, j)) := by
      simp only [Matrix.mul_apply, Matrix.single_apply, Ω]; rw [Finset.sum_eq_single a
        (fun _ _ h ↦ by simp [h.symm]) (by simp)]; by_cases hbj : b = j <;> simp [hbj]
    have hL2 : (Matrix.single a b (1 : ℂ) * Kᴴ) i j = Ω (a, i) * star (K j b) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Ω]
      rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
    simp only [QuantumInformation.choiMatrix_apply, driftMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.add_apply, hL1, hL2, Matrix.sub_apply, hCP, hPC, hPCP, K, Matrix.of_apply, Ω,
      star_sub, star_mul']
    rw [show ∀ x y : n, star (if x = y then (1 : ℂ) else 0) = if x = y then 1 else 0 from
      fun _ _ ↦ by split_ifs <;> simp, show star N⁻¹ = N⁻¹ by simp [N],
      show star α = α by simp [α, hv_re, N], show star (1 / 2 : ℂ) = 1 / 2 by simp]; ring
  have hL_eq : L = driftMap + QuantumInformation.krausMap L_op := choiMatrix_inj (by
    rw [show QuantumInformation.choiMatrix (driftMap + QuantumInformation.krausMap L_op) =
        QuantumInformation.choiMatrix driftMap + QuantumInformation.choiMatrix
          (QuantumInformation.krausMap L_op) by ext ⟨a, i⟩ ⟨b, j⟩; simp
          [QuantumInformation.choiMatrix_apply], hchoi_drift, hchoi_kraus]
    simp only [D, Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel)
  have hK_sum : K + Kᴴ + ∑ s, (L_op s)ᴴ * L_op s = 0 := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using congrArg
      Matrix.conjTranspose (matrix_eq_of_trace_conjTranspose_mul_eq (A := (K + Kᴴ + ∑ s, (L_op s)ᴴ *
        L_op s)ᴴ) (B := 0) fun X ↦ by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, Matrix.zero_mul,
          Matrix.trace_zero]; have hLX := (heisenbergDual_one_eq_zero_iff L).mp hTr X
        rw [hL_eq, LinearMap.add_apply] at hLX; simp only [driftMap, LinearMap.coe_mk,
          AddHom.coe_mk, QuantumInformation.trace_krausMap, Matrix.trace_add, Matrix.add_mul]
          at hLX ⊢; rwa [Matrix.trace_mul_comm X Kᴴ] at hLX)
  set H : Matrix n n ℂ := (Complex.I / 2 : ℂ) • (K - Kᴴ)
  have hH_herm : H.IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, show
    star (Complex.I / 2 : ℂ) = -(Complex.I / 2 : ℂ) by simp [div_eq_mul_inv],
    Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, neg_smul, ← smul_neg, neg_sub]
  refine ⟨⟨H, hH_herm, L_op⟩, hL_trace, ?_⟩
  have hK_split : K = -Complex.I • H - (1 / 2 : ℂ) • ∑ s, (L_op s)ᴴ * L_op s := by
    have hI : -Complex.I * (Complex.I / 2 : ℂ) = 1 / 2 := by rw [show (-Complex.I : ℂ) *
      (Complex.I / 2) = -(Complex.I * Complex.I) / 2 by ring, Complex.I_mul_I]; norm_num
    rw [show -Complex.I • H = (1 / 2 : ℂ) • (K - Kᴴ) by dsimp only [H]; rw [smul_smul, hI],
      show (1 / 2 : ℂ) • (K - Kᴴ) - (1 / 2 : ℂ) • ∑ s, (L_op s)ᴴ * L_op s = (1 / 2 : ℂ) •
        ((2 : ℂ) • K - (K + Kᴴ + ∑ s, (L_op s)ᴴ * L_op s)) by
      rw [two_smul, ← smul_sub]; congr 1; abel, hK_sum, sub_zero, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have hK_adj : Kᴴ = Complex.I • H - (1 / 2 : ℂ) • ∑ s, (L_op s)ᴴ * L_op s := by
    have hSherm : (∑ s, (L_op s)ᴴ * L_op s).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]; simp [Matrix.conjTranspose_mul]
    simpa [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hH_herm.eq, hSherm.eq] using
      congrArg Matrix.conjTranspose hK_split
  ext X i j; rw [hL_eq, LinearMap.add_apply, GKSLLindbladGenerator.toLinearMap_apply,
    QuantumInformation.lindbladOp_apply, QuantumInformation.lindbladian_apply]; simp only [driftMap,
    LinearMap.coe_mk, AddHom.coe_mk, QuantumInformation.krausMap_apply]; rw [hK_adj, hK_split]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]; ring

/-- A linear superoperator `L` generates a CPTP quantum Markov semigroup `t ↦ exp (t L)` (`t ≥ 0`)
if and only if `L†(1) = 0`, `L` preserves Hermiticity (`L(Xᴴ) = L(X)ᴴ`), and `L` is
conditionally completely positive. -/
theorem gksl_generates_cptpMarkovSemigroup_iff_condCP {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] (L : Module.End ℂ (Matrix n n ℂ)) :
    (∀ t : ℝ, 0 ≤ t → QuantumInformation.IsQuantumChannel (expSuperop t L)) ↔
      (heisenbergDual L 1 = 0 ∧ (∀ X, L Xᴴ = (L X)ᴴ) ∧ IsConditionallyCompletelyPositive L) := by
  refine ⟨fun hL ↦ ⟨trace_eq_zero_of_isQuantumChannel_semigroup hL,
    conjTranspose_of_isQuantumChannel_semigroup hL,
    condCP_of_isQuantumChannel_semigroup hL⟩, fun ⟨hTr, hHerm, hCCP⟩ t ht ↦ ?_⟩
  obtain ⟨G, _, rfl⟩ := gksl_generator_exists_of_condCP hTr hHerm hCCP
  exact G.semigroup_isQuantumChannel ht

/-- **GKSL Theorem**: a linear superoperator `L` generates a CPTP quantum Markov semigroup
`t ↦ exp (t L)` (`t ≥ 0`) if and only if `L` admits a GKSL Lindblad representation with
traceless jump operators. -/
theorem gksl_generates_cptpMarkovSemigroup_iff {n : Type*}
    [Fintype n] [Nonempty n] (L : Module.End ℂ (Matrix n n ℂ)) :
    (∀ t : ℝ, 0 ≤ t → QuantumInformation.IsQuantumChannel (expSuperop t L)) ↔
      ∃ G : GKSLLindbladGenerator n (n × n),
        (∀ s, (G.jumpOps s).trace = 0) ∧ L = G.toLinearMap := by
  let : DecidableEq n := Classical.decEq n
  refine ⟨fun hL ↦ ?_, fun ⟨G, _, hLG⟩ t ht ↦ ?_⟩
  · obtain ⟨hTr, hHerm, hCCP⟩ := (gksl_generates_cptpMarkovSemigroup_iff_condCP L).mp hL
    exact gksl_generator_exists_of_condCP hTr hHerm hCCP
  · rw [hLG]; exact G.semigroup_isQuantumChannel ht

/-! ### 4. Stationary State Existence via Continuous Cesàro Averaging -/

private lemma inv_card_smul_one_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] :
    QuantumInformation.IsDensityMatrix ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) := by
  have hm := Matrix.isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := n)
  rw [QuantumInformation.isDensityMatrix_iff]; exact ⟨hm.posSemidef, hm.trace⟩

section L2OpCompact

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_one_of_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : QuantumInformation.IsDensityMatrix ρ) : ‖ρ‖ ≤ 1 := by
  have htr_sq : ∑ a : n, ∑ b : n, ‖ρ a b‖ ^ 2 ≤ 1 := by
    have hsum1 : ∑ k : n, hρ.posSemidef.isHermitian.eigenvalues k = 1 := by
      have h1 := hρ.posSemidef.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
      rw [pow_one, hρ.trace_eq_one] at h1; simpa using (congrArg Complex.re h1).symm
    have hnn := hρ.posSemidef.eigenvalues_nonneg
    rw [← Matrix.re_trace_mul_conjTranspose_self ρ, show RCLike.re (ρ * ρᴴ).trace =
        ∑ k : n, (hρ.posSemidef.isHermitian.eigenvalues k) ^ 2 by
      rw [show (ρ * ρᴴ).trace = (ρ ^ 2).trace by rw [hρ.isHermitian.eq, sq],
        hρ.posSemidef.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2, RCLike.re_to_complex,
        Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [← Complex.ofReal_pow],
      ← hsum1]
    exact Finset.sum_le_sum fun k _ ↦ by
      nlinarith [hnn k, hsum1 ▸ Finset.single_le_sum (fun m _ ↦ hnn m) (Finset.mem_univ k)]
  rw [Matrix.cstar_norm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_; rw [PiLp.norm_sq_eq_of_L2]
  have hrow (i : n) : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) ρ x).ofLp i‖ ^ 2 ≤
      (∑ j : n, ‖ρ i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
    rw [show (Matrix.toEuclideanCLM (𝕜 := ℂ) ρ x).ofLp i = ∑ j : n, ρ i j * x.ofLp j by
      rw [Matrix.ofLp_toEuclideanCLM]; rfl]
    exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le))).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖ρ i j‖) fun j ↦ ‖x.ofLp j‖)
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans <| by
    rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2]
    exact (mul_le_mul_of_nonneg_right htr_sq
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (one_mul _)

private lemma isCompact_setOf_isDensityMatrix {n : Type*} [Fintype n] :
    IsCompact {ρ : Matrix n n ℂ | QuantumInformation.IsDensityMatrix ρ} := by
  let : DecidableEq n := Classical.decEq n
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_iff_forall_norm_le.mpr
    ⟨1, fun _ hρ ↦ l2_opNorm_le_one_of_isDensityMatrix hρ⟩)
  rw [show {ρ : Matrix n n ℂ | QuantumInformation.IsDensityMatrix ρ} = {ρ : Matrix n n ℂ | ρᴴ = ρ} ∩
      (⋂ x : n → ℂ, {ρ : Matrix n n ℂ | 0 ≤ (star x ⬝ᵥ (ρ *ᵥ x)).re}) ∩
      {ρ : Matrix n n ℂ | ρ.trace = 1} by
    ext ρ; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      QuantumInformation.isDensityMatrix_iff]
    exact ⟨fun ⟨hp, ht⟩ ↦ ⟨⟨hp.isHermitian.eq, fun x ↦ hp.re_dotProduct_nonneg x⟩, ht⟩,
      fun ⟨⟨hh, hq⟩, ht⟩ ↦ ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh fun x ↦
        RCLike.nonneg_iff.mpr ⟨hq x, Matrix.IsHermitian.im_star_dotProduct_mulVec_self hh x⟩, ht⟩⟩]
  exact ((isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x ↦ isClosed_le continuous_const (by fun_prop))).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- **Existence of a stationary state**: every CPTP quantum Markov semigroup `t ↦ exp (t L)`
on a nonempty finite-dimensional matrix algebra possesses at least one invariant density matrix
`σ` (`L σ = 0` and `exp (t L) σ = σ` for all `t ∈ ℝ`). -/
theorem exists_stationary_densityMatrix_of_semigroup {n : Type*} [Fintype n] [Nonempty n]
    {L : Module.End ℂ (Matrix n n ℂ)}
    (hL : ∀ t : ℝ, 0 ≤ t → QuantumInformation.IsQuantumChannel (expSuperop t L)) :
    ∃ σ : Matrix n n ℂ, QuantumInformation.IsDensityMatrix σ ∧ L σ = 0 ∧
      ∀ t : ℝ, expSuperop t L σ = σ := by
  let : DecidableEq n := Classical.decEq n
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let ρ₀ : Matrix n n ℂ := (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)
  have hρ₀ : QuantumInformation.IsDensityMatrix ρ₀ := inv_card_smul_one_isDensityMatrix
  let f : ℝ → Matrix n n ℂ := fun t ↦ expSuperop t L ρ₀
  have hf_deriv (t : ℝ) : HasDerivAt f (L (f t)) t :=
    hasDerivAt_matrix_of_l2 fun i j ↦ hasDerivAt_expSuperop_apply L ρ₀ t i j
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf_deriv t).continuousAt
  have hf_dm (t : ℝ) (ht : 0 ≤ t) : QuantumInformation.IsDensityMatrix (f t) :=
    ⟨(hL t ht).posSemidef hρ₀.posSemidef, ((hL t ht).trace_eq ρ₀).trans hρ₀.trace_eq_one⟩
  let T : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)
  have hT_pos (k : ℕ) : 0 < T k := by dsimp [T]; positivity
  let σ : ℕ → Matrix n n ℂ := fun k ↦ (T k)⁻¹ • ∫ t in (0 : ℝ)..T k, f t
  have hσ_mem (k : ℕ) : QuantumInformation.IsDensityMatrix (σ k) := by
    have hint := hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (T k)
    have htr : (σ k).trace = 1 := by
      have h1 : (∫ t in (0 : ℝ)..T k, traceCLM n (f t)) = ∫ _ in (0 : ℝ)..T k, (1 : ℂ) :=
        intervalIntegral.integral_congr fun t ht ↦
          (hf_dm t (Set.uIcc_of_le (hT_pos k).le ▸ ht).1).trace_eq_one
      dsimp [σ]; rw [Matrix.trace_smul, show (∫ t in (0 : ℝ)..T k, f t).trace =
          traceCLM n (∫ t in (0 : ℝ)..T k, f t) from rfl,
        ← (traceCLM n).intervalIntegral_comp_comm hint, h1, intervalIntegral.integral_const,
        sub_zero]; simp only [Complex.real_smul, mul_one, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (hT_pos k).ne', Complex.ofReal_one]
    have hherm : (σ k)ᴴ = σ k := by
      have h2 : (∫ t in (0 : ℝ)..T k, conjTransposeCLM n (f t)) = ∫ t in (0 : ℝ)..T k, f t :=
        intervalIntegral.integral_congr fun t ht ↦
          (hf_dm t (Set.uIcc_of_le (hT_pos k).le ▸ ht).1).isHermitian.eq
      dsimp [σ]; rw [Matrix.conjTranspose_smul, star_trivial, show (∫ t in (0 : ℝ)..T k, f t)ᴴ =
          conjTransposeCLM n (∫ t in (0 : ℝ)..T k, f t) from rfl,
        ← (conjTransposeCLM n).intervalIntegral_comp_comm hint, h2]
    refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_, htr⟩
    let qCLM : Matrix n n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (star x ⬝ᵥ (M *ᵥ x)).re
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun (r : ℝ) A ↦ by
          simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
    have hq_nonneg : 0 ≤ qCLM (∫ t in (0 : ℝ)..T k, f t) := by
      rw [← qCLM.intervalIntegral_comp_comm hint]; exact intervalIntegral.integral_nonneg
        (hT_pos k).le fun t ht ↦ (hf_dm t ht.1).posSemidef.re_dotProduct_nonneg x
    exact RCLike.nonneg_iff.mpr ⟨by simpa [σ, qCLM, Matrix.smul_mulVec, dotProduct_smul,
        Complex.real_smul] using mul_nonneg (inv_nonneg.mpr (hT_pos k).le) hq_nonneg,
      Matrix.IsHermitian.im_star_dotProduct_mulVec_self hherm x⟩
  obtain ⟨σ_lim, hσ_lim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_setOf_isDensityMatrix.tendsto_subseq hσ_mem
  let L_clm : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap (L.restrictScalars ℝ)
  have hLσ (k : ℕ) : L (σ k) = (T k)⁻¹ • (f (T k) - f 0) := by
    dsimp [σ]; rw [show L ((T k)⁻¹ • ∫ t in (0 : ℝ)..T k, f t) =
        (T k)⁻¹ • L_clm (∫ t in (0 : ℝ)..T k, f t) from (L.restrictScalars ℝ).map_smul _ _,
      ← L_clm.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (μ := MeasureTheory.volume)
        0 (T k))]
    congr 1; exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf_deriv t)
      ((L_clm.continuous.comp hf_cont).intervalIntegrable 0 (T k))
  have hLσ_norm (k : ℕ) : ‖L (σ k)‖ ≤ 2 / T k := by
    rw [hLσ k, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hT_pos k).le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
      linarith [l2_opNorm_le_one_of_isDensityMatrix (hf_dm (T k) (hT_pos k).le),
        l2_opNorm_le_one_of_isDensityMatrix (hf_dm 0 le_rfl)])) (inv_nonneg.mpr (hT_pos k).le)
  have hL_lim : L σ_lim = 0 := tendsto_nhds_unique
    ((L_clm.continuous.tendsto σ_lim).comp hφ_tendsto)
    (squeeze_zero_norm (fun k ↦ hLσ_norm (φ k)) (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp
        ((Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))))
  exact ⟨σ_lim, hσ_lim_mem, hL_lim, fun t ↦ expSuperop_const_of_map_zero hL_lim t⟩

end L2OpCompact

/-- Every GKSL Lindblad generator on a nonempty finite-dimensional space possesses a stationary
density matrix `σ`. -/
theorem GKSLLindbladGenerator.exists_stationary_densityMatrix
    {n ι : Type*} [Fintype n] [Fintype ι] [Nonempty n] (G : GKSLLindbladGenerator n ι) :
    ∃ σ : Matrix n n ℂ, QuantumInformation.IsDensityMatrix σ ∧ G.toLinearMap σ = 0 ∧
      ∀ t : ℝ, G.semigroup t σ = σ :=
  exists_stationary_densityMatrix_of_semigroup fun _ ht ↦ G.semigroup_isQuantumChannel ht

/-! ### 5. Carré-du-Champ Identity, Kadison–Schwarz Positivity, and Variance Decay -/

/-- **Carré-du-champ identity** for a GKSL Lindblad generator:
`G†(Aᴴ * A) - (G† A)ᴴ * A - Aᴴ * (G† A) = ∑ k, [L k, A]ᴴ * [L k, A]`. -/
theorem GKSLLindbladGenerator.carreDuChamp_eq {n ι : Type*} [Fintype n] [Fintype ι]
    (G : GKSLLindbladGenerator n ι) (A : Matrix n n ℂ) :
    G.heisenbergDual (Aᴴ * A) - (G.heisenbergDual A)ᴴ * A - Aᴴ * G.heisenbergDual A =
      ∑ k, (G.jumpOps k * A - A * G.jumpOps k)ᴴ * (G.jumpOps k * A - A * G.jumpOps k) := by
  rw [← G.heisenbergDual_conjTranspose A, G.heisenbergDual_apply, G.heisenbergDual_apply,
    G.heisenbergDual_apply]
  set H := G.hamiltonian; set L := G.jumpOps; set S := ∑ k, (L k)ᴴ * L k
  set T₁ := ∑ k, (L k)ᴴ * (Aᴴ * A) * L k; set T₂ := ∑ k, (L k)ᴴ * Aᴴ * L k
  set T₃ := ∑ k, (L k)ᴴ * A * L k
  rw [show (Complex.I • (H * (Aᴴ * A) - (Aᴴ * A) * H) + T₁ - (1 / 2 : ℂ) • (S * (Aᴴ * A) +
        (Aᴴ * A) * S)) - (Complex.I • (H * Aᴴ - Aᴴ * H) + T₂ - (1 / 2 : ℂ) • (S * Aᴴ +
        Aᴴ * S)) * A - Aᴴ * (Complex.I • (H * A - A * H) + T₃ - (1 / 2 : ℂ) • (S * A + A * S)) =
      (T₁ - T₂ * A - Aᴴ * T₃) + Aᴴ * S * A by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_mul,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, smul_eq_mul]; ring]
  simp only [S, T₁, T₂, T₃, Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]; abel

/-- Positivity of the GKSL carré-du-champ operator `Γ(A) ≥ 0`. -/
theorem GKSLLindbladGenerator.posSemidef_carreDuChamp {n ι : Type*} [Fintype n] [Fintype ι]
    (G : GKSLLindbladGenerator n ι) (A : Matrix n n ℂ) : (G.heisenbergDual (Aᴴ * A) -
      (G.heisenbergDual A)ᴴ * A - Aᴴ * G.heisenbergDual A).PosSemidef := by
  rw [G.carreDuChamp_eq]; exact Finset.sum_induction _ (fun M : Matrix n n ℂ ↦ M.PosSemidef)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
    fun _ _ ↦ Matrix.posSemidef_conjTranspose_mul_self _

private lemma kadisonSchwarz_of_isCPMap_one {n : Type*} [Fintype n] [DecidableEq n]
    {Λ : Module.End ℂ (Matrix n n ℂ)} (hΛ : QuantumInformation.IsCPMap Λ) (h1 : Λ 1 = 1)
    (A : Matrix n n ℂ) : (Λ (Aᴴ * A) - (Λ A)ᴴ * Λ A).PosSemidef := by
  let B : Matrix (Fin 2 × n) (Fin 2 × n) ℂ := Matrix.of fun p q ↦
    if p.1 = 0 then (if q.1 = 0 then (1 : Matrix n n ℂ) p.2 q.2 else A p.2 q.2) else 0
  let M : Matrix (Fin 2 × n) (Fin 2 × n) ℂ := Bᴴ * B
  have hM_blk (r s : Fin 2) : (Matrix.of fun i j ↦ M (r, i) (s, j)) =
      if r = 0 then (if s = 0 then 1 else A) else (if s = 0 then Aᴴ else Aᴴ * A) := by
    ext i j; simp only [M, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, B]
    fin_cases r <;> fin_cases s <;> simp [Matrix.one_apply, Matrix.mul_apply, eq_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.sub
    (hΛ.isHermitian (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian)
    (Matrix.posSemidef_conjTranspose_mul_self (Λ A)).isHermitian) fun x ↦ ?_
  let y : n → ℂ := -(Λ A *ᵥ x); let z : Fin 2 × n → ℂ := fun p ↦ if p.1 = 0 then y p.2 else x p.2
  have hblk (r s : Fin 2) (u v : n) : QuantumInformation.blockLift (Fin 2) Λ M (r, u) (s, v) =
      (if r = 0 then (if s = 0 then 1 else Λ A) else (if s = 0 then (Λ A)ᴴ else Λ (Aᴴ * A)))
        u v := by
    rw [QuantumInformation.blockLift_apply]; dsimp only; rw [hM_blk r s]
    fin_cases r <;> fin_cases s <;> simp [h1, isCPMap_conjTranspose hΛ A]
  have hquad : star z ⬝ᵥ (QuantumInformation.blockLift (Fin 2) Λ M *ᵥ z) =
      star x ⬝ᵥ ((Λ (Aᴴ * A) - (Λ A)ᴴ * Λ A) *ᵥ x) := by
    have hmul (r : Fin 2) (u : n) : (QuantumInformation.blockLift (Fin 2) Λ M *ᵥ z) (r, u) =
        if r = 0 then y u + (Λ A *ᵥ x) u else ((Λ A)ᴴ *ᵥ y) u + (Λ (Aᴴ * A) *ᵥ x) u := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hblk]
      fin_cases r <;> simp [z, Matrix.one_apply]
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, z, ↓reduceIte,
      Fin.reduceEq, hmul]
    rw [Finset.sum_eq_zero fun u _ ↦ by simp [y], zero_add, show (Λ A)ᴴ *ᵥ y =
        -(((Λ A)ᴴ * Λ A) *ᵥ x) by dsimp only [y]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]]
    exact Finset.sum_congr rfl fun u _ ↦ by
      simp only [Pi.neg_apply, Matrix.sub_mulVec, Pi.sub_apply]; ring
  simpa only [hquad] using (QuantumInformation.isCPMap_iff.mp hΛ 2 M
    (Matrix.posSemidef_conjTranspose_mul_self B)).dotProduct_mulVec_nonneg z

/-- **Finite-time Kadison–Schwarz inequality** for the Heisenberg GKSL Markov semigroup:
`(Φₜ(Aᴴ * A) - Φₜ(A)ᴴ * Φₜ(A)).PosSemidef` for all `t ≥ 0`. -/
theorem GKSLLindbladGenerator.kadisonSchwarz_heisenbergSemigroup
    {n ι : Type*} [Fintype n] [Fintype ι] (G : GKSLLindbladGenerator n ι)
    (A : Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) : (G.heisenbergSemigroup t (Aᴴ * A) -
      (G.heisenbergSemigroup t A)ᴴ * G.heisenbergSemigroup t A).PosSemidef := by
  let : DecidableEq n := Classical.decEq n
  exact kadisonSchwarz_of_isCPMap_one
    (isCPMap_heisenbergDual_of_isCPMap (G.semigroup_isQuantumChannel ht).isCPMap)
    (G.heisenbergSemigroup_one ht) A

/-- Löwner-order form of the finite-time Kadison–Schwarz inequality for `t ≥ 0`. -/
theorem GKSLLindbladGenerator.heisenbergSemigroup_conjTranspose_mul_self_le
    {n ι : Type*} [Fintype n] [Fintype ι] (G : GKSLLindbladGenerator n ι)
    (A : Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (G.heisenbergSemigroup t A)ᴴ * G.heisenbergSemigroup t A ≤ G.heisenbergSemigroup t (Aᴴ * A) :=
  Matrix.le_iff.mpr (G.kadisonSchwarz_heisenbergSemigroup A ht)

/-- Noncommutative $L^2(\sigma)$ variance
`Var_σ(A) := Re Tr(σ (A - Tr(σ A) 1)ᴴ (A - Tr(σ A) 1))`. -/
def stateVariance {n : Type*} [Fintype n] [DecidableEq n] (σ A : Matrix n n ℂ) : ℝ :=
  (σ * (A - (σ * A).trace • 1)ᴴ * (A - (σ * A).trace • 1)).trace.re

theorem stateVariance_def {n : Type*} [Fintype n] [DecidableEq n] (σ A : Matrix n n ℂ) :
    stateVariance σ A =
      (σ * (A - (σ * A).trace • 1)ᴴ * (A - (σ * A).trace • 1)).trace.re := by rfl

private lemma trace_mul_heisenbergDual_eq_zero {n ι : Type*} [Fintype n] [Fintype ι]
    {G : GKSLLindbladGenerator n ι} {σ : Matrix n n ℂ} (hσ : G.toLinearMap σ = 0)
    (M : Matrix n n ℂ) : (σ * G.heisenbergDual M).trace = 0 := by
  rw [G.heisenbergDual_def, trace_mul_heisenbergDual_of_conjTranspose
    (fun X ↦ (G.toLinearMap_conjTranspose X).symm), hσ, Matrix.zero_mul, Matrix.trace_zero]

/-- **Exponential $L^2(\sigma)$ variance decay** under a Poincaré spectral-gap inequality
`(2 * γ) * Var_σ(X) ≤ Tr(σ Γ(X))`: for all `t ≥ 0`,
`Var_σ(Φₜ(A)) ≤ exp(-2 γ t) Var_σ(A)`. -/
theorem gksl_kadisonSchwarz_varianceDecay {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq n]
    (G : GKSLLindbladGenerator n ι) {σ : Matrix n n ℂ}
    (hσ_dm : QuantumInformation.IsDensityMatrix σ) (hσ_stat : G.toLinearMap σ = 0)
    {γ : ℝ} (hPoin : ∀ X : Matrix n n ℂ, (2 * γ) * stateVariance σ X ≤
      ∑ k, (σ * (G.jumpOps k * X - X * G.jumpOps k)ᴴ *
        (G.jumpOps k * X - X * G.jumpOps k)).trace.re)
    (A : Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    stateVariance σ (G.heisenbergSemigroup t A) ≤ Real.exp (-2 * γ * t) * stateVariance σ A := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let c : ℂ := (σ * A).trace; let X : ℝ → Matrix n n ℂ :=
    fun τ ↦ G.heisenbergSemigroup τ (A - c • 1)
  let h : ℝ → ℝ := fun τ ↦ (σ * (X τ)ᴴ * X τ).trace.re
  have htr_A {τ : ℝ} (hτ : 0 ≤ τ) : (σ * G.heisenbergSemigroup τ A).trace = c := by
    rw [G.heisenbergSemigroup_apply, trace_mul_heisenbergDual_of_conjTranspose
      (isCPMap_conjTranspose (G.semigroup_isQuantumChannel hτ).isCPMap),
      G.semigroup_eq_self_of_toLinearMap_eq_zero hσ_stat τ]
  have hX_eq {τ : ℝ} (hτ : 0 ≤ τ) : X τ = G.heisenbergSemigroup τ A - c • 1 := by
    dsimp [X]; rw [map_sub, map_smul, G.heisenbergSemigroup_one hτ]
  have htr_X {τ : ℝ} (hτ : 0 ≤ τ) : (σ * X τ).trace = 0 := by
    rw [hX_eq hτ, Matrix.mul_sub, Matrix.trace_sub, htr_A hτ]
    simp [Matrix.trace_smul, hσ_dm.trace_eq_one, c]
  have hX_deriv (τ : ℝ) : HasDerivAt X (G.heisenbergDual (X τ)) τ :=
    hasDerivAt_matrix_of_l2 fun i j ↦ by
      simpa only [X, G.heisenbergSemigroup_eq_expSuperop] using
        hasDerivAt_expSuperop_apply G.heisenbergDual (A - c • 1) τ i j
  let trReCLM : Matrix n n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (σ * M).trace.re
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun (r : ℝ) M ↦ by simp [Matrix.trace_smul, Complex.real_smul] }
  let dir (Y : Matrix n n ℂ) : ℝ := ∑ k, (σ * (G.jumpOps k * Y - Y * G.jumpOps k)ᴴ *
    (G.jumpOps k * Y - Y * G.jumpOps k)).trace.re
  have hh_deriv (τ : ℝ) : HasDerivAt h (-dir (X τ)) τ := by
    refine ((trReCLM.hasFDerivAt.comp_hasDerivAt τ
      (((conjTransposeCLM n).hasFDerivAt.comp_hasDerivAt τ (hX_deriv τ)).mul
        (hX_deriv τ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
          by simp [h, trReCLM, conjTransposeCLM, Matrix.mul_assoc])).congr_deriv ?_
    change (σ * ((G.heisenbergDual (X τ))ᴴ * X τ + (X τ)ᴴ * G.heisenbergDual (X τ))).trace.re =
      -dir (X τ)
    rw [show (G.heisenbergDual (X τ))ᴴ * X τ + (X τ)ᴴ * G.heisenbergDual (X τ) =
        G.heisenbergDual ((X τ)ᴴ * X τ) - ∑ k, (G.jumpOps k * X τ - X τ * G.jumpOps k)ᴴ *
          (G.jumpOps k * X τ - X τ * G.jumpOps k) by rw [← G.carreDuChamp_eq (X τ)]; abel,
      Matrix.mul_sub, Matrix.trace_sub, trace_mul_heisenbergDual_eq_zero hσ_stat _, zero_sub,
      Complex.neg_re]; simp only [dir, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
        Matrix.mul_assoc]
  let g : ℝ → ℝ := fun τ ↦ Real.exp (2 * γ * τ) * h τ
  have hg_deriv (τ : ℝ) : HasDerivAt g (Real.exp (2 * γ * τ) * (2 * γ * h τ - dir (X τ))) τ :=
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * γ * u)) (2 * γ * Real.exp (2 * γ * τ)) τ :=
      (((Real.hasDerivAt_exp (2 * γ * τ)).comp τ ((hasDerivAt_id τ).const_mul
        (2 * γ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    (hexp.mul (hh_deriv τ)).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun τ ↦ (hg_deriv τ).continuousAt).continuousOn
    (fun τ _ ↦ (hg_deriv τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ by
      rw [interior_Ici] at hτ; rw [(hg_deriv τ).deriv]; have hp := hPoin (X τ)
      rw [stateVariance_def, htr_X hτ.le, zero_smul, sub_zero] at hp
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hp)
  rw [stateVariance_def, htr_A ht, ← hX_eq ht, show stateVariance σ A = h 0 by
      simp [stateVariance_def, h, X, c], show (σ * (X t)ᴴ * X t).trace.re =
      Real.exp (-2 * γ * t) * (Real.exp (2 * γ * t) * h t) by
      change h t = _; rw [← mul_assoc, ← Real.exp_add]; simp]
  exact mul_le_mul_of_nonneg_left (by
    simpa [g] using hg_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht) (Real.exp_pos _).le

/-! ### 6. GNS Detailed Balance, Concrete Channels, and Separation Witnesses -/

/-- A GKSL Lindblad generator `G` satisfies **GNS detailed balance** with respect to a density
matrix `σ` if `G.heisenbergDual` is self-adjoint for `⟪A, B⟫_σ = Tr(σ Aᴴ B)`. -/
def IsGNSReversible {n ι : Type*} [Fintype n] [Fintype ι]
    (G : GKSLLindbladGenerator n ι) (σ : Matrix n n ℂ) : Prop :=
  QuantumInformation.IsDensityMatrix σ ∧ ∀ A B : Matrix n n ℂ,
    (σ * (G.heisenbergDual A)ᴴ * B).trace = (σ * Aᴴ * G.heisenbergDual B).trace

theorem isGNSReversible_def {n ι : Type*} [Fintype n] [Fintype ι]
    (G : GKSLLindbladGenerator n ι) (σ : Matrix n n ℂ) :
    IsGNSReversible G σ = (QuantumInformation.IsDensityMatrix σ ∧ ∀ A B : Matrix n n ℂ,
      (σ * (G.heisenbergDual A)ᴴ * B).trace = (σ * Aᴴ * G.heisenbergDual B).trace) := by rfl

@[grind =] theorem isGNSReversible_iff {n ι : Type*} [Fintype n] [Fintype ι]
    {G : GKSLLindbladGenerator n ι} {σ : Matrix n n ℂ} :
    IsGNSReversible G σ ↔ QuantumInformation.IsDensityMatrix σ ∧ ∀ A B : Matrix n n ℂ,
      (σ * (G.heisenbergDual A)ᴴ * B).trace = (σ * Aᴴ * G.heisenbergDual B).trace := by rfl

theorem IsGNSReversible.toLinearMap_eq_zero {n ι : Type*} [Fintype n] [Fintype ι]
    {G : GKSLLindbladGenerator n ι} {σ : Matrix n n ℂ} (hG : IsGNSReversible G σ) :
    G.toLinearMap σ = 0 := by
  classical
  refine matrix_eq_of_trace_conjTranspose_mul_eq fun X ↦ ?_
  have h1 := hG.2 Xᴴ 1
  rw [G.heisenbergDual_one, Matrix.mul_zero, Matrix.trace_zero, ← G.heisenbergDual_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_one, G.heisenbergDual_def] at h1
  rw [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero, G.toLinearMap_conjTranspose,
    hG.1.isHermitian.eq, ← trace_mul_heisenbergDual_of_conjTranspose
      (fun M ↦ (G.toLinearMap_conjTranspose M).symm) σ X, h1]

private lemma dirichlet_form_eq_neg_re_trace {n ι : Type*} [Fintype n] [Fintype ι]
    (G : GKSLLindbladGenerator n ι) {σ : Matrix n n ℂ} (hstat : G.toLinearMap σ = 0)
    (X : Matrix n n ℂ) : (∑ k, (σ * (G.jumpOps k * X - X * G.jumpOps k)ᴴ *
      (G.jumpOps k * X - X * G.jumpOps k)).trace.re) =
      (-(σ * (G.heisenbergDual X)ᴴ * X + σ * Xᴴ * G.heisenbergDual X)).trace.re := by
  rw [← Complex.re_sum]; simp_rw [Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← G.carreDuChamp_eq X, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, trace_mul_heisenbergDual_eq_zero hstat (Xᴴ * X), zero_sub,
    sub_eq_add_neg, ← neg_add, ← Matrix.trace_add, ← Matrix.trace_neg]

private lemma sqrt_smul_conj_mul {n : Type*} [Fintype n] {γ : ℝ} (hγ : 0 ≤ γ)
    (E M : Matrix n n ℂ) : (Real.sqrt γ • E)ᴴ * M * (Real.sqrt γ • E) = (γ : ℂ) • (Eᴴ * M * E) := by
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, Real.mul_self_sqrt hγ, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl

/-- Depolarizing GKSL generator on `Matrix n n ℂ` with rate `γ` (`L(ρ) = γ (Tr(ρ)/N · 1 - ρ)`). -/
noncomputable def depolarizingGenerator (n : Type*) [Fintype n] [DecidableEq n] (γ : ℝ) :
    GKSLLindbladGenerator n (n × n) where
  hamiltonian := 0; hamiltonian_isHermitian := Matrix.isHermitian_zero
  jumpOps p := Real.sqrt (γ / (Fintype.card n : ℝ)) • Matrix.single p.1 p.2 (1 : ℂ)

private lemma single_mul_matrix_mul_single {n : Type*} [Fintype n] [DecidableEq n]
    (a b i j : n) (M : Matrix n n ℂ) : (Matrix.single a b (1 : ℂ) * M *
      Matrix.single b a (1 : ℂ)) i j = if a = i ∧ a = j then M b b else 0 := by
  have hL (x : n) : (Matrix.single a b (1 : ℂ) * M) i x = if a = i then M b x else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (by simp)]
    by_cases hai : a = i <;> simp [hai]
  rw [Matrix.mul_apply]; simp_rw [hL]
  rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (by simp)]
  by_cases hai : a = i <;> by_cases haj : a = j <;> simp [Matrix.single_apply, hai, haj]

theorem depolarizingGenerator_toLinearMap {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {γ : ℝ} (hγ : 0 ≤ γ) (ρ : Matrix n n ℂ) : (depolarizingGenerator n γ).toLinearMap ρ =
      (γ : ℂ) • ((Fintype.card n : ℂ)⁻¹ • ρ.trace • (1 : Matrix n n ℂ) - ρ) := by
  have hterm (M : Matrix n n ℂ) (a b : n) : (Real.sqrt (γ / (Fintype.card n : ℝ)) •
      Matrix.single a b (1 : ℂ)) * M * (Real.sqrt (γ / (Fintype.card n : ℝ)) •
        Matrix.single a b (1 : ℂ))ᴴ = ((γ : ℂ) / (Fintype.card n : ℂ)) •
        (Matrix.single a b (1 : ℂ) * M * Matrix.single b a (1 : ℂ)) := by
    rw [Matrix.conjTranspose_smul, star_trivial, single_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.mul_self_sqrt
        (div_nonneg hγ (Nat.cast_nonneg _)), RCLike.real_smul_eq_coe_smul (K := ℂ)]; push_cast; rfl
  have hsum (M : Matrix n n ℂ) : (∑ p : n × n, Matrix.single p.1 p.2 (1 : ℂ) * M *
      Matrix.single p.2 p.1 (1 : ℂ)) = M.trace • (1 : Matrix n n ℂ) := by
    ext i j; simp only [Matrix.sum_apply, Fintype.sum_prod_type, single_mul_matrix_mul_single,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; rw [Finset.sum_eq_single i (fun _ _ h ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp)]
    by_cases hij : i = j <;> simp [hij, Matrix.trace, Matrix.diag_apply]
  have hJ : (∑ p : n × n, (depolarizingGenerator n γ).jumpOps p * ρ *
      ((depolarizingGenerator n γ).jumpOps p)ᴴ) =
      (γ : ℂ) • ((Fintype.card n : ℂ)⁻¹ • ρ.trace • (1 : Matrix n n ℂ)) := by
    simp_rw [depolarizingGenerator, hterm ρ, ← Finset.smul_sum, hsum ρ, div_eq_mul_inv, mul_smul]
  have hS : (∑ p : n × n, ((depolarizingGenerator n γ).jumpOps p)ᴴ *
      (depolarizingGenerator n γ).jumpOps p) = (γ : ℂ) • (1 : Matrix n n ℂ) := by
    have hswap : (∑ p : n × n, Matrix.single p.2 p.1 (1 : ℂ) * 1 *
        Matrix.single p.1 p.2 (1 : ℂ)) = (1 : Matrix n n ℂ).trace • (1 : Matrix n n ℂ) := by
      rw [← hsum 1]; simp_rw [Fintype.sum_prod_type]; exact Finset.sum_comm
    rw [show (∑ p : n × n, ((depolarizingGenerator n γ).jumpOps p)ᴴ *
        (depolarizingGenerator n γ).jumpOps p) = ((γ : ℂ) / (Fintype.card n : ℂ)) • ∑ p : n × n,
        Matrix.single p.2 p.1 (1 : ℂ) * 1 * Matrix.single p.1 p.2 (1 : ℂ) by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simpa only [depolarizingGenerator, Matrix.conjTranspose_smul, star_trivial,
        single_conjTranspose, Matrix.mul_one] using hterm 1 p.2 p.1,
      hswap, Matrix.trace_one, smul_smul, div_eq_mul_inv, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]
  rw [GKSLLindbladGenerator.toLinearMap_apply, QuantumInformation.lindbladOp_apply,
    QuantumInformation.lindbladian_apply]; change -Complex.I • (0 * ρ - ρ * 0) + _ = _
  rw [Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero, zero_add, hJ, hS]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_apply, smul_eq_mul]; ring

theorem depolarizingGenerator_heisenbergDual {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {γ : ℝ} (hγ : 0 ≤ γ) (A : Matrix n n ℂ) : (depolarizingGenerator n γ).heisenbergDual A =
      (γ : ℂ) • ((Fintype.card n : ℂ)⁻¹ • A.trace • (1 : Matrix n n ℂ) - A) := by
  let rhs : Module.End ℂ (Matrix n n ℂ) :=
    { toFun := fun B ↦ (γ : ℂ) • ((Fintype.card n : ℂ)⁻¹ • B.trace • 1 - B)
      map_add' := fun B₁ B₂ ↦ by ext i j; simp [Matrix.trace_add]; ring
      map_smul' := fun c B ↦ by ext i j; simp [Matrix.trace_smul, smul_eq_mul]; ring }
  have h : (depolarizingGenerator n γ).heisenbergDual = rhs := by
    rw [GKSLLindbladGenerator.heisenbergDual_def, heisenbergDual_eq_iff]; intro X Y
    rw [depolarizingGenerator_toLinearMap hγ X]; simp only [rhs, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, map_inv₀, Complex.conj_natCast, ← Matrix.trace_conjTranspose Y]; ring
  exact congrArg (fun F : Module.End ℂ (Matrix n n ℂ) ↦ F A) h

theorem isGNSReversible_depolarizingGenerator {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {γ : ℝ} (hγ : 0 ≤ γ) : IsGNSReversible (depolarizingGenerator n γ)
      ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) := by
  refine ⟨inv_card_smul_one_isDensityMatrix, fun A B ↦ ?_⟩
  rw [depolarizingGenerator_heisenbergDual hγ A, depolarizingGenerator_heisenbergDual hγ B]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.star_def, Complex.conj_ofReal, map_inv₀,
    Complex.conj_natCast, Matrix.trace_conjTranspose]; ring

theorem depolarizingGenerator_poincare_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {γ : ℝ} (hγ : 0 ≤ γ) (X : Matrix n n ℂ) :
    (2 * γ) * stateVariance ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) X =
      ∑ p, (((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) * ((depolarizingGenerator n γ).jumpOps p
        * X - X * (depolarizingGenerator n γ).jumpOps p)ᴴ *
        ((depolarizingGenerator n γ).jumpOps p * X -
          X * (depolarizingGenerator n γ).jumpOps p)).trace.re := by
  let σ : Matrix n n ℂ := (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)
  rw [dirichlet_form_eq_neg_re_trace _
    (isGNSReversible_depolarizingGenerator (n := n) hγ).toLinearMap_eq_zero X,
    depolarizingGenerator_heisenbergDual hγ X, stateVariance_def,
    show (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ) = σ from rfl, Matrix.trace_neg]
  have hc : ((2 * γ : ℝ) : ℂ) * (σ * (X - (σ * X).trace • 1)ᴴ * (X - (σ * X).trace • 1)).trace =
      -(σ * ((γ : ℂ) • ((Fintype.card n : ℂ)⁻¹ • X.trace • 1 - X))ᴴ * X +
        σ * Xᴴ * ((γ : ℂ) • ((Fintype.card n : ℂ)⁻¹ • X.trace • 1 - X))).trace := by
    rw [show (σ * X).trace = (Fintype.card n : ℂ)⁻¹ * X.trace by
      simp [σ, Matrix.trace_smul, Complex.real_smul]]
    simp only [σ, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Matrix.trace_conjTranspose, Matrix.trace_one,
      star_mul', Complex.star_def, Complex.conj_ofReal, map_inv₀, Complex.conj_natCast,
      Matrix.trace_mul_comm Xᴴ]; field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := n))]
    ring
  simpa only [Complex.re_ofReal_mul] using congrArg Complex.re hc

theorem depolarizingGenerator_varianceDecay {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {γ : ℝ} (hγ : 0 ≤ γ) (A : Matrix n n ℂ) {t : ℝ} (ht : 0 ≤ t) :
    stateVariance ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ))
        ((depolarizingGenerator n γ).heisenbergSemigroup t A) ≤
      Real.exp (-2 * γ * t) * stateVariance ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n ℂ)) A :=
  gksl_kadisonSchwarz_varianceDecay (depolarizingGenerator n γ)
    (isGNSReversible_depolarizingGenerator hγ).1
    (isGNSReversible_depolarizingGenerator hγ).toLinearMap_eq_zero
    (fun X ↦ (depolarizingGenerator_poincare_eq hγ X).le) A ht

/-- Qubit thermal-damping (amplitude-damping with excitation rate `γ₁` and relaxation rate `γ₂`)
GKSL generator on `Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def qubitThermalDampingGenerator (γ₁ γ₂ : ℝ) :
    GKSLLindbladGenerator (Fin 2) (Fin 2) where
  hamiltonian := 0; hamiltonian_isHermitian := Matrix.isHermitian_zero
  jumpOps k := if k = 0 then Real.sqrt γ₁ • Matrix.single 0 1 (1 : ℂ)
    else Real.sqrt γ₂ • Matrix.single 1 0 (1 : ℂ)

/-- Unique stationary Gibbs diagonal state `diag(γ₁ / (γ₁ + γ₂), γ₂ / (γ₁ + γ₂))` of the qubit
thermal-damping generator. -/
noncomputable def qubitThermalDampingStationary (γ₁ γ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((γ₁ / (γ₁ + γ₂) : ℝ) : ℂ), ((γ₂ / (γ₁ + γ₂) : ℝ) : ℂ)]

theorem isDensityMatrix_qubitThermalDampingStationary {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hsum : 0 < γ₁ + γ₂) :
    QuantumInformation.IsDensityMatrix (qubitThermalDampingStationary γ₁ γ₂) := by
  rw [QuantumInformation.isDensityMatrix_iff]; refine ⟨Matrix.PosSemidef.diagonal ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      exact RCLike.nonneg_iff.mpr
        ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.re_to_complex,
          Complex.ofReal_re]; positivity,
         by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.im_to_complex,
          Complex.ofReal_im]⟩
  · simp only [qubitThermalDampingStationary, Matrix.trace_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_add, ← add_div, div_self hsum.ne', Complex.ofReal_one]

theorem qubitThermalDampingGenerator_heisenbergDual {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (qubitThermalDampingGenerator γ₁ γ₂).heisenbergDual X = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (γ₂ : ℂ) * (X 1 1 - X 0 0) else
        (((-((γ₁ + γ₂) / 2)) : ℝ) : ℂ) * X 0 1)
      else (if j = 0 then (((-((γ₁ + γ₂) / 2)) : ℝ) : ℂ) * X 1 0 else
        (γ₁ : ℂ) * (X 0 0 - X 1 1)) := by
  have hsm1 (γ : ℝ) (hγ : 0 ≤ γ) (E : Matrix (Fin 2) (Fin 2) ℂ) : (Real.sqrt γ • E)ᴴ *
      (Real.sqrt γ • E) = (γ : ℂ) • (Eᴴ * E) := by
    simpa only [Matrix.mul_one] using sqrt_smul_conj_mul hγ E 1
  rw [GKSLLindbladGenerator.heisenbergDual_apply]; simp only [qubitThermalDampingGenerator,
    Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ite_true, ite_false, Matrix.zero_mul,
    Matrix.mul_zero, sub_zero, smul_zero, zero_add]
  rw [sqrt_smul_conj_mul hγ₁ _ X, sqrt_smul_conj_mul hγ₂ _ X, hsm1 γ₁ hγ₁ _, hsm1 γ₂ hγ₂ _]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single_apply] <;> ring

theorem isGNSReversible_qubitThermalDampingGenerator {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hsum : 0 < γ₁ + γ₂) :
    IsGNSReversible (qubitThermalDampingGenerator γ₁ γ₂)
      (qubitThermalDampingStationary γ₁ γ₂) := by
  refine ⟨isDensityMatrix_qubitThermalDampingStationary hγ₁ hγ₂ hsum, fun A B ↦ ?_⟩
  rw [qubitThermalDampingGenerator_heisenbergDual hγ₁ hγ₂ A,
    qubitThermalDampingGenerator_heisenbergDual hγ₁ hγ₂ B]
  simp only [qubitThermalDampingStationary, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, map_sub, map_mul, Complex.conj_ofReal]
  push_cast; field_simp [show (γ₁ : ℂ) + (γ₂ : ℂ) ≠ 0 by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hsum.ne']; ring

theorem qubitThermalDampingGenerator_stationary {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hsum : 0 < γ₁ + γ₂) :
    (qubitThermalDampingGenerator γ₁ γ₂).toLinearMap (qubitThermalDampingStationary γ₁ γ₂) = 0 :=
  (isGNSReversible_qubitThermalDampingGenerator hγ₁ hγ₂ hsum).toLinearMap_eq_zero

theorem qubitThermalDampingGenerator_poincare {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hsum : 0 < γ₁ + γ₂) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (2 * ((γ₁ + γ₂) / 2)) * stateVariance (qubitThermalDampingStationary γ₁ γ₂) X ≤
      ∑ k, (qubitThermalDampingStationary γ₁ γ₂ * ((qubitThermalDampingGenerator γ₁ γ₂).jumpOps k *
        X - X * (qubitThermalDampingGenerator γ₁ γ₂).jumpOps k)ᴴ *
        ((qubitThermalDampingGenerator γ₁ γ₂).jumpOps k * X -
          X * (qubitThermalDampingGenerator γ₁ γ₂).jumpOps k)).trace.re := by
  let G := qubitThermalDampingGenerator γ₁ γ₂; let σ := qubitThermalDampingStationary γ₁ γ₂
  let p₀ : ℝ := γ₁ / (γ₁ + γ₂); let p₁ : ℝ := γ₂ / (γ₁ + γ₂)
  have hσ_mul (M : Matrix (Fin 2) (Fin 2) ℂ) : (σ * M).trace = p₀ * M 0 0 + p₁ * M 1 1 := by
    simp [σ, qubitThermalDampingStationary, p₀, p₁, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  rw [dirichlet_form_eq_neg_re_trace G (qubitThermalDampingGenerator_stationary hγ₁ hγ₂ hsum) X,
    qubitThermalDampingGenerator_heisenbergDual hγ₁ hγ₂ X, ← sub_nonneg]
  set DX := Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (γ₂ : ℂ) * (X 1 1 - X 0 0)
    else (((-((γ₁ + γ₂) / 2)) : ℝ) : ℂ) * X 0 1) else (if j = 0 then
      (((-((γ₁ + γ₂) / 2)) : ℝ) : ℂ) * X 1 0 else (γ₁ : ℂ) * (X 0 0 - X 1 1))
  rw [show (-(σ * DXᴴ * X + σ * Xᴴ * DX)).trace.re - (2 * ((γ₁ + γ₂) / 2)) * stateVariance σ X =
      (γ₁ * γ₂ / (γ₁ + γ₂)) * ((X 0 0 - X 1 1).re ^ 2 + (X 0 0 - X 1 1).im ^ 2) by
    rw [stateVariance_def, Matrix.trace_neg, Matrix.trace_add]; simp_rw [Matrix.mul_assoc, hσ_mul]
    simp only [DX, p₀, p₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.reduceEq, ite_true, ite_false, smul_eq_mul, mul_one, mul_zero, sub_zero, Complex.star_def,
      map_sub, map_mul, Complex.conj_ofReal, Complex.neg_re, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im]
    field_simp [hsum.ne']; ring]; positivity

theorem qubitThermalDampingGenerator_varianceDecay {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hsum : 0 < γ₁ + γ₂) (A : Matrix (Fin 2) (Fin 2) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    stateVariance (qubitThermalDampingStationary γ₁ γ₂)
        ((qubitThermalDampingGenerator γ₁ γ₂).heisenbergSemigroup t A) ≤
      Real.exp (-2 * ((γ₁ + γ₂) / 2) * t) *
        stateVariance (qubitThermalDampingStationary γ₁ γ₂) A :=
  gksl_kadisonSchwarz_varianceDecay (qubitThermalDampingGenerator γ₁ γ₂)
    (isDensityMatrix_qubitThermalDampingStationary hγ₁ hγ₂ hsum)
    (qubitThermalDampingGenerator_stationary hγ₁ hγ₂ hsum)
    (qubitThermalDampingGenerator_poincare hγ₁ hγ₂ hsum) A ht

-- Positive separation witness: qubit thermal damping at `γ₁ = 1, γ₂ = 2` is GNS-reversible
-- with strictly positive observable variance on `E₀₁` decaying at rate `exp(-3 t)`.
example :
    let G := qubitThermalDampingGenerator 1 2; let σ := qubitThermalDampingStationary 1 2
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    QuantumInformation.IsDensityMatrix σ ∧ IsGNSReversible G σ ∧ 0 < stateVariance σ A ∧
      ∀ t : ℝ, 0 ≤ t →
        stateVariance σ (G.heisenbergSemigroup t A) ≤ Real.exp (-3 * t) * stateVariance σ A := by
  intro G σ A
  refine ⟨isDensityMatrix_qubitThermalDampingStationary (by norm_num) (by norm_num) (by norm_num),
    isGNSReversible_qubitThermalDampingGenerator (by norm_num) (by norm_num) (by norm_num),
    by simp [stateVariance, σ, qubitThermalDampingStationary, A, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two]; norm_num, fun t ht ↦ ?_⟩
  simpa [show (-2 * ((1 + 2 : ℝ) / 2)) = -3 by norm_num] using
    qubitThermalDampingGenerator_varianceDecay (γ₁ := 1) (γ₂ := 2) (by norm_num) (by norm_num)
      (by norm_num) A ht

/-- Negative separation witness: the negated GKSL generator `-(qubitThermalDampingGenerator 1 2)`
does not generate a CPTP semigroup for `t ≥ 0`. -/
theorem not_isQuantumChannel_neg_qubitThermalDampingGenerator : ¬ ∀ t : ℝ, 0 ≤ t →
    QuantumInformation.IsQuantumChannel
      (expSuperop t (-(qubitThermalDampingGenerator 1 2).toLinearMap)) := by
  intro h; let w : Fin 2 × Fin 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else 0
  have hval : (star w ⬝ᵥ (QuantumInformation.choiMatrix
      (-(qubitThermalDampingGenerator 1 2).toLinearMap) *ᵥ w)).re = -2 := by
    simp only [w, dotProduct, Matrix.mulVec, QuantumInformation.choiMatrix_apply,
      LinearMap.neg_apply, GKSLLindbladGenerator.toLinearMap_apply,
      QuantumInformation.lindbladOp_apply, QuantumInformation.lindbladian_apply,
      qubitThermalDampingGenerator, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero,
      zero_add, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    norm_num [Real.sqrt_one, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith [condCP_of_isQuantumChannel_semigroup h w (by simp [w])]

end PaperLib.InformationTheory.Quantum
