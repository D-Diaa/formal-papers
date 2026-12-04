module

public import PaperLib.RingTheory.IntegralOrder.RightOrder
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.Algebra.Central.Quaternion
public import TauCeti.Algebra.CentralSimple.Index

import Mathlib.Algebra.Algebra.TransferInstance
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import PaperLib.RingTheory.IntegralClosure.IntegralOrder.NormOneApproximation
import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.RingTheory.Semisimple.SimpleArtinian
import TauCeti.RingTheory.Semisimple.Trace.Form
import TauCeti.RingTheory.TensorProduct.CentralBaseChange

/-!
# Maximal Orders, the Eichler Condition, and Swan–Jacobinski Cancellation

Maximal orders over integrally closed Noetherian domains, matrix subalgebras over noncommutative
orders, the Eichler condition on central simple algebras over number fields, and Eichler and
Swan–Jacobinski principal-lattice, conjugacy, and higher-rank freeness theorems over `ℚ`.

## Main declarations

- `IntegralOrder.exists_isMaximalOrder`, `IntegralOrder.isIntegral_iff_exists_isMaximalOrder_mem`:
  existence of maximal orders and characterization of integral elements via maximal orders.
- `IntegralOrder.matrixOrderOver`, `IntegralOrder.isMaximalOrder_matrixOrderOver_iff`: entrywise
  matrix subalgebras `M_n(Λ)` and Morita preservation of maximality.
- `IntegralOrder.FailsEichlerCondition`, `IntegralOrder.SatisfiesEichlerCondition`,
  `IntegralOrder.satisfiesEichlerCondition_matrix_of_ge_two`: the Eichler condition and matrix
  stabilization.
- `IntegralOrder.eichler_leftLattice_principal_rat`,
  `IntegralOrder.eichler_maximalOrder_conjugacy_rat`,
  `IntegralOrder.swan_jacobinski_free_of_rank_ge_two_rat`: Eichler's principal left-lattice theorem
  over `ℚ`, maximal-order conjugacy, and Swan–Jacobinski freeness in rank `n ≥ 2`.

## References

- M. Eichler, *Über die Idealklassenzahl hyperkomplexer Systeme*, Math. Z. 43 (1938), 481–494.
- H. Jacobinski, *Genera and decompositions of lattices over orders*, Acta Math. 121 (1968), 1–29.
- I. Reiner, *Maximal Orders*, LMS Monographs 28, Oxford Univ. Press, 2003, §§8, 10, 21, 34, 35.
- R. G. Swan, *Projective modules over group rings and maximal orders*, Ann. of Math. 76 (1962).
-/

public section

open Module Submodule
open scoped Pointwise TensorProduct nonZeroDivisors _root_.Quaternion

namespace IntegralOrder

universe u v

attribute [local instance] Algebra.IsCentral.matrix
attribute [local instance low] TauCeti.CentralBaseChange.module

/-! ### 1. Integral elements and existence of maximal orders -/

section IntegralElements

variable {R F E : Type*} [CommRing R] [Field F] [Ring E]
  [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
  [FiniteDimensional F E]

/-- Over a Noetherian domain `R` with fraction field `F`, every finite-dimensional `F`-algebra `E`
contains an `R`-order over `F`, realized as the left order of an `F`-basis span. -/
theorem exists_isOrder [IsNoetherianRing R] :
    ∃ Λ : Subalgebra R E, TauCeti.IntegralOrder.IsOrder F Λ := by
  let b := Module.finBasis F E
  let L : Submodule R E := span R (Set.range b)
  have : L.IsFullLattice F :=
    { toIsLattice := IsLattice.of_fg F (fg_span (Set.finite_range b))
      span_eq_top := top_unique (b.span_eq.symm.trans_le (span_mono subset_span)) }
  exact ⟨L.leftOrder, L.leftOrder_isOrder⟩

/-- Over an integrally closed Noetherian domain `R` with fraction field `F`, every
finite-dimensional `F`-algebra `E` with nondegenerate regular trace form contains a maximal
`R`-order over `F`. -/
theorem exists_isMaximalOrder [IsIntegrallyClosed R] [IsNoetherianRing R]
    (hB : (Algebra.regularTraceForm F E).Nondegenerate) :
    ∃ Λ : Subalgebra R E, TauCeti.IntegralOrder.IsMaximalOrder F Λ := by
  obtain ⟨Λ₀, hΛ₀⟩ := exists_isOrder (R := R) (F := F) (E := E)
  obtain ⟨Λ, -, hΛ⟩ := hΛ₀.exists_le_isMaximalOrder hB
  exact ⟨Λ, hΛ⟩

/-- Characteristic-zero semisimple specialization of `exists_isMaximalOrder`. -/
theorem exists_isMaximalOrder_of_isSemisimpleRing [IsIntegrallyClosed R] [IsNoetherianRing R]
    [CharZero F] [IsSemisimpleRing E] :
    ∃ Λ : Subalgebra R E, TauCeti.IntegralOrder.IsMaximalOrder F Λ :=
  exists_isMaximalOrder TauCeti.nondegenerate_regularTraceForm

/-- **Reiner's integrality theorem**: over an integrally closed Noetherian domain `R` with fraction
field `F`, if `E` has nondegenerate regular trace form over `F`, then every element `x : E`
integral over `R` belongs to some maximal `R`-order in `E`. -/
theorem exists_isMaximalOrder_mem_of_isIntegral [IsIntegrallyClosed R] [IsNoetherianRing R]
    (hB : (Algebra.regularTraceForm F E).Nondegenerate) {x : E} (hx : IsIntegral R x) :
    ∃ Λ : Subalgebra R E, TauCeti.IntegralOrder.IsMaximalOrder F Λ ∧ x ∈ Λ := by
  obtain ⟨Λ₀, hΛ₀⟩ := exists_isOrder (R := R) (F := F) (E := E)
  let S : Subalgebra R E := Algebra.adjoin R ({x} : Set E)
  let M : Submodule R E := Subalgebra.toSubmodule S * Subalgebra.toSubmodule Λ₀
  have hΛ₀_le_M : Subalgebra.toSubmodule Λ₀ ≤ M := fun y hy ↦ by
    simpa only [one_mul] using mul_mem_mul ((Subalgebra.mem_toSubmodule S).2 S.one_mem) hy
  have : M.IsFullLattice F :=
    { toIsLattice :=
        IsLattice.of_fg F (hx.fg_adjoin_singleton.mul (Module.Finite.iff_fg.1 hΛ₀.finite))
      span_eq_top := top_unique (hΛ₀.span_eq_top.symm.trans_le (span_mono hΛ₀_le_M)) }
  have hS_le : S ≤ M.leftOrder := by
    rw [Submodule.le_leftOrder_iff, ← mul_assoc]
    exact mul_le.2 fun u hu y hy ↦ mul_mem_mul
      (mul_le.2 (fun a ha b hb ↦ (Subalgebra.mem_toSubmodule S).2 (S.mul_mem ha hb)) hu) hy
  obtain ⟨Λ, hle, hΛ⟩ := (M.leftOrder_isOrder (F := F)).exists_le_isMaximalOrder hB
  exact ⟨Λ, hΛ, hle (hS_le (Algebra.self_mem_adjoin_singleton R x))⟩

/-- Over an integrally closed Noetherian domain `R` with fraction field `F` and a
finite-dimensional `F`-algebra `E` with nondegenerate regular trace form, `x : E` is integral over
`R` if and only if `x` belongs to some maximal `R`-order in `E`. -/
theorem isIntegral_iff_exists_isMaximalOrder_mem [IsIntegrallyClosed R] [IsNoetherianRing R]
    (hB : (Algebra.regularTraceForm F E).Nondegenerate) {x : E} :
    IsIntegral R x ↔ ∃ Λ : Subalgebra R E, TauCeti.IntegralOrder.IsMaximalOrder F Λ ∧ x ∈ Λ :=
  ⟨exists_isMaximalOrder_mem_of_isIntegral hB, fun ⟨_, hΛ, hx⟩ ↦ hΛ.isOrder.isIntegral hx⟩

/-- Characteristic-zero semisimple specialization of `isIntegral_iff_exists_isMaximalOrder_mem`. -/
theorem isIntegral_iff_exists_isMaximalOrder_mem_of_isSemisimpleRing [IsIntegrallyClosed R]
    [IsNoetherianRing R] [CharZero F] [IsSemisimpleRing E] {x : E} :
    IsIntegral R x ↔ ∃ Λ : Subalgebra R E, TauCeti.IntegralOrder.IsMaximalOrder F Λ ∧ x ∈ Λ :=
  isIntegral_iff_exists_isMaximalOrder_mem TauCeti.nondegenerate_regularTraceForm

end IntegralElements

/-! ### 2. Matrix algebras over orders and Morita preservation of maximality -/

section MatrixOrderOver

variable {R E : Type*} [CommRing R] [Ring E] [Algebra R E]

/-- The `R`-subalgebra `M_n(Λ) ⊆ M_n(E)` of `n × n` matrices with all entries in `Λ`. -/
def matrixOrderOver (n : Type*) [Fintype n] [DecidableEq n] (Λ : Subalgebra R E) :
    Subalgebra R (Matrix n n E) where
  carrier := {M | ∀ i j, M i j ∈ Λ}
  mul_mem' {M N} hM hN i j := by
    rw [Matrix.mul_apply]; exact Λ.sum_mem fun k _ ↦ Λ.mul_mem (hM i k) (hN k j)
  add_mem' {M N} hM hN i j := Λ.add_mem (hM i j) (hN i j)
  algebraMap_mem' r i j := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
    split_ifs
    · rw [← Algebra.algebraMap_eq_smul_one]; exact Λ.algebraMap_mem r
    · rw [smul_zero]; exact Λ.zero_mem

/-- Underlying carrier set of `IntegralOrder.matrixOrderOver`. -/
theorem matrixOrderOver_def (n : Type*) [Fintype n] [DecidableEq n] (Λ : Subalgebra R E) :
    (matrixOrderOver n Λ : Set (Matrix n n E)) = {M | ∀ i j, M i j ∈ Λ} := by rfl

/-- Entrywise membership characterization for `IntegralOrder.matrixOrderOver`. -/
@[simp, grind =]
theorem mem_matrixOrderOver_iff {n : Type*} [Fintype n] [DecidableEq n] {Λ : Subalgebra R E}
    {M : Matrix n n E} : M ∈ matrixOrderOver n Λ ↔ ∀ i j, M i j ∈ Λ := Iff.rfl

/-- Elementary matrix membership in `IntegralOrder.matrixOrderOver`. -/
theorem single_mem_matrixOrderOver {n : Type*} [Fintype n] [DecidableEq n] {Λ : Subalgebra R E}
    (i j : n) {a : E} (ha : a ∈ Λ) : Matrix.single i j a ∈ matrixOrderOver n Λ := by
  intro p q; rw [Matrix.single, Matrix.of_apply]; split_ifs; exacts [ha, Λ.zero_mem]

/-- Canonical `R`-algebra isomorphism `Matrix n n Λ ≃ₐ[R] matrixOrderOver n Λ`. -/
def matrixOrderOverEquiv (n : Type*) [Fintype n] [DecidableEq n] (Λ : Subalgebra R E) :
    Matrix n n Λ ≃ₐ[R] matrixOrderOver n Λ where
  toFun M := ⟨Matrix.of fun i j ↦ (M i j : E), fun i j ↦ (M i j).2⟩
  invFun M := Matrix.of fun i j ↦ ⟨M.1 i j, M.2 i j⟩
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext i j; rfl
  map_mul' _ _ := by ext i j; simp [Matrix.mul_apply]
  map_add' _ _ := by ext i j; rfl
  commutes' _ := by
    ext i j; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]; split_ifs <;> simp

/-- Entrywise evaluation of `IntegralOrder.matrixOrderOverEquiv`. -/
@[simp]
theorem matrixOrderOverEquiv_apply {n : Type*} [Fintype n] [DecidableEq n] (Λ : Subalgebra R E)
    (M : Matrix n n Λ) (i j : n) :
    (matrixOrderOverEquiv n Λ M : Matrix n n E) i j = (M i j : E) := by rfl

/-- Entrywise evaluation of `(IntegralOrder.matrixOrderOverEquiv n Λ).symm`. -/
@[simp]
theorem matrixOrderOverEquiv_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (Λ : Subalgebra R E) (M : matrixOrderOver n Λ) (i j : n) :
    ((matrixOrderOverEquiv n Λ).symm M i j : E) = (M : Matrix n n E) i j := by rfl

/-- Over `E = F`, `matrixOrderOver n (⊥ : Subalgebra R F)` equals `matrixOrder R F n`. -/
@[simp]
theorem matrixOrderOver_bot {F : Type*} [CommRing F] [Algebra R F] (n : Type*) [Fintype n]
    [DecidableEq n] :
    matrixOrderOver n (⊥ : Subalgebra R F) = PaperLib.IntegralOrder.matrixOrder R F n := by
  ext M; simp [PaperLib.IntegralOrder.mem_matrixOrder_iff, Algebra.mem_bot]

end MatrixOrderOver

section MatrixOrderMaximal

private lemma single_diag_pow_apply_noncomm {n E : Type*} [Fintype n] [DecidableEq n] [Semiring E]
    (i : n) (c : E) (k : ℕ) : (Matrix.single i i c ^ k) i i = c ^ k := by
  rcases k with _ | k; · simp
  have hpow : ∀ m : ℕ, Matrix.single i i c ^ (m + 1) = Matrix.single i i (c ^ (m + 1)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Matrix.single_mul_single_same, ← pow_succ]
  simp [hpow k]

private lemma aeval_single_diag_apply_noncomm {R E n : Type*} [CommSemiring R] [Semiring E]
    [Algebra R E] [Fintype n] [DecidableEq n] (i : n) (c : E) (P : Polynomial R) :
    (Polynomial.aeval (Matrix.single i i c) P) i i = Polynomial.aeval c P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k r =>
    simp [Polynomial.aeval_monomial, single_diag_pow_apply_noncomm, Algebra.algebraMap_eq_smul_one]

private lemma single_mul_mul_single {n E : Type*} [Fintype n] [DecidableEq n] [Semiring E]
    (i₀ i j : n) (G : Matrix n n E) :
    Matrix.single i₀ i (1 : E) * G * Matrix.single j i₀ (1 : E) = Matrix.single i₀ i₀ (G i j) := by
  ext p q; rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases hp : i₀ = p; · subst hp; by_cases hq : i₀ = q <;> simp [Matrix.single, hq]
      · simp [Matrix.single, hp]
    · intro b _ hbi; simp [Matrix.single, Ne.symm hbi]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro b _ hbj; simp [Matrix.single, Ne.symm hbj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

variable {R F E : Type*} [CommRing R] [Field F] [Ring E]
  [Algebra R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

omit [Algebra R F] [IsScalarTower R F E] in
/-- If `Λ` is an `R`-order in `E` over `F`, then `matrixOrderOver n Λ` is an `R`-order in
`Matrix n n E` over `F` for every finite index type `n`. -/
theorem isOrder_matrixOrderOver (n : Type*) [Fintype n] [DecidableEq n] {Λ : Subalgebra R E}
    (hΛ : TauCeti.IntegralOrder.IsOrder F Λ) :
    TauCeti.IntegralOrder.IsOrder F (matrixOrderOver n Λ) := by
  have : Module.Finite R Λ := hΛ.finite
  have : Module.Finite R (Matrix n n Λ) :=
    Module.Finite.equiv (Matrix.ofLinearEquiv R : (n → n → Λ) ≃ₗ[R] Matrix n n Λ)
  refine TauCeti.IntegralOrder.isOrder_iff.2
    ⟨Module.Finite.equiv (matrixOrderOverEquiv n Λ).toLinearEquiv, eq_top_iff.2 fun M _ ↦ ?_⟩
  have hsum : M = ∑ p : n × n, Matrix.single p.1 p.2 (M p.1 p.2) := by
    ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]; · simp
    · rintro ⟨p, q⟩ _ hpq; simp [Matrix.single, show ¬(p = i ∧ q = j) from fun ⟨rfl, rfl⟩ ↦ hpq rfl]
    · intro hij; exact absurd (Finset.mem_univ (i, j)) hij
  rw [hsum]; refine sum_mem fun p _ ↦ ?_
  let f : E →ₗ[F] Matrix n n E :=
    { toFun x := Matrix.single p.1 p.2 x
      map_add' _ _ := Matrix.single_add _ _ _ _
      map_smul' _ _ := by ext i j; simp [Matrix.single] }
  exact (span_le (p := (span F (matrixOrderOver n Λ : Set (Matrix n n E))).comap f)).2
    (fun x hx ↦ subset_span (single_mem_matrixOrderOver p.1 p.2 hx)) (by simp [hΛ.span_eq_top])

/-- **Morita preservation of maximal orders**: if `Λ` is a maximal `R`-order in `E` (with
nondegenerate regular trace form over `F`), then `matrixOrderOver n Λ` is a maximal `R`-order in
`Matrix n n E`. -/
theorem isMaximalOrder_matrixOrderOver [IsFractionRing R F] [FiniteDimensional F E]
    [IsIntegrallyClosed R] [IsNoetherianRing R]
    (hB : (Algebra.regularTraceForm F E).Nondegenerate) (n : Type*) [Fintype n] [DecidableEq n]
    {Λ : Subalgebra R E} (hΛ : TauCeti.IntegralOrder.IsMaximalOrder F Λ) :
    TauCeti.IntegralOrder.IsMaximalOrder F (matrixOrderOver n Λ) := by
  refine TauCeti.IntegralOrder.isMaximalOrder_iff_maximal.2
    ⟨isOrder_matrixOrderOver n hΛ.isOrder, fun Γ hΓ hle G hG ↦ ?_⟩
  rcases isEmpty_or_nonempty n with hEmp | hNe
  · exact mem_matrixOrderOver_iff.2 fun i ↦ hEmp.elim i
  · obtain ⟨i₀⟩ := hNe
    have hsingle : ∀ (i j : n) {a : E}, a ∈ Λ → Matrix.single i j a ∈ Γ :=
      fun i j {a} ha ↦ hle (single_mem_matrixOrderOver i j ha)
    let Λ₁ : Subalgebra R E :=
      { carrier := {x : E | Matrix.single i₀ i₀ x ∈ Γ}
        mul_mem' {x y} hx hy := by
          change Matrix.single i₀ i₀ (x * y) ∈ Γ
          have hmul : Matrix.single i₀ i₀ x * Matrix.single i₀ i₀ y =
              Matrix.single i₀ i₀ (x * y) := by simp
          rw [← hmul]; exact Γ.mul_mem hx hy
        add_mem' {x y} hx hy := by
          change Matrix.single i₀ i₀ (x + y) ∈ Γ; rw [Matrix.single_add]; exact Γ.add_mem hx hy
        algebraMap_mem' r := by
          change Matrix.single i₀ i₀ (algebraMap R E r) ∈ Γ
          have hsm : Matrix.single i₀ i₀ (algebraMap R E r) = r • Matrix.single i₀ i₀ (1 : E) := by
            ext p q; simp [Matrix.single, Algebra.algebraMap_eq_smul_one]
          rw [hsm]; exact Subalgebra.smul_mem Γ (hsingle i₀ i₀ Λ.one_mem) r }
    have hΛ_le : Λ ≤ Λ₁ := fun a ha ↦ hsingle i₀ i₀ ha
    have hint : ∀ x ∈ Λ₁, IsIntegral R x := fun x hx ↦ by
      obtain ⟨P, hPm, hPX⟩ := hΓ.isIntegral hx
      refine ⟨P, hPm, ?_⟩
      rw [← Polynomial.aeval_def, ← aeval_single_diag_apply_noncomm i₀ x P,
        Polynomial.aeval_def, hPX]; rfl
    have hspan₁ : span F (Λ₁ : Set E) = ⊤ :=
      top_unique (hΛ.isOrder.span_eq_top.symm.trans_le (span_mono hΛ_le))
    have hΛ₁_eq : Λ₁ = Λ :=
      (hΛ.eq_of_le (TauCeti.IntegralOrder.isOrder_of_isIntegral hB hint hspan₁) hΛ_le).symm
    refine mem_matrixOrderOver_iff.2 fun i j ↦ hΛ₁_eq ▸ ?_
    change Matrix.single i₀ i₀ (G i j) ∈ Γ
    rw [← single_mul_mul_single i₀ i j G]
    exact Γ.mul_mem (Γ.mul_mem (hsingle i₀ i Λ.one_mem) hG) (hsingle j i₀ Λ.one_mem)

/-- When `n` is nonempty, `matrixOrderOver n Λ` is maximal in `Matrix n n E` iff `Λ` is maximal in
`E`. -/
theorem isMaximalOrder_matrixOrderOver_iff [IsFractionRing R F] [FiniteDimensional F E]
    [IsIntegrallyClosed R] [IsNoetherianRing R]
    (hB : (Algebra.regularTraceForm F E).Nondegenerate) (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] {Λ : Subalgebra R E} :
    TauCeti.IntegralOrder.IsMaximalOrder F (matrixOrderOver n Λ) ↔
      TauCeti.IntegralOrder.IsMaximalOrder F Λ := by
  refine ⟨fun hM ↦ ?_, isMaximalOrder_matrixOrderOver hB n⟩
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have : Module.Finite R (matrixOrderOver n Λ) := hM.isOrder.finite
  let proj : matrixOrderOver n Λ →ₗ[R] Λ :=
    { toFun M := ⟨M.1 i₀ i₀, M.2 i₀ i₀⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hfin : Module.Finite R Λ := Module.Finite.of_surjective proj fun x ↦
    ⟨⟨Matrix.single i₀ i₀ x.1, single_mem_matrixOrderOver i₀ i₀ x.2⟩,
      Subtype.ext (Matrix.single_apply_same i₀ i₀ x.1)⟩
  have hspan : span F (Λ : Set E) = ⊤ := eq_top_iff.2 fun x _ ↦ by
    let evalF : Matrix n n E →ₗ[F] E :=
      { toFun M := M i₀ i₀, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have hmem_x : evalF (Matrix.single i₀ i₀ x) ∈ span F (Λ : Set E) :=
      (span_le (p := (span F (Λ : Set E)).comap evalF)).2
        (fun M hM' ↦ subset_span (R := F) ((mem_matrixOrderOver_iff.1 hM') i₀ i₀))
        (by simp [hM.isOrder.span_eq_top])
    rwa [show evalF (Matrix.single i₀ i₀ x) = x from Matrix.single_apply_same i₀ i₀ x] at hmem_x
  refine TauCeti.IntegralOrder.isMaximalOrder_iff_maximal.2
    ⟨TauCeti.IntegralOrder.isOrder_iff.2 ⟨hfin, hspan⟩, fun Γ hΓ hle x hx ↦ ?_⟩
  have heqM := hM.eq_of_le (isOrder_matrixOrderOver n hΓ) (fun M hM' i j ↦ hle (hM' i j))
  have hmem : Matrix.single i₀ i₀ x ∈ matrixOrderOver n Λ :=
    heqM ▸ single_mem_matrixOrderOver i₀ i₀ hx
  simpa using (mem_matrixOrderOver_iff.1 hmem) i₀ i₀

end MatrixOrderMaximal

/-! ### 3. The Eichler condition on central simple algebras -/

section EichlerConditionDefs

/-- A central simple algebra `A` over a field `K` **fails the Eichler condition** (is a totally
definite quaternion algebra) if `deg K A = 2`, `index K A = 2`, `K` is totally real, and `A` fails
to split at `w.Completion` for every archimedean place `w : NumberField.InfinitePlace K`. -/
def FailsEichlerCondition (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] : Prop :=
  TauCeti.Algebra.deg K A = 2 ∧ TauCeti.Algebra.index K A = 2 ∧ NumberField.IsTotallyReal K ∧
    ∀ w : NumberField.InfinitePlace K, ¬ TauCeti.Algebra.IsSplittingField K A w.Completion

/-- Explicit unfolding of `IntegralOrder.FailsEichlerCondition`. -/
theorem failsEichlerCondition_def (K : Type*) [Field K] (A : Type*) [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    FailsEichlerCondition K A = (TauCeti.Algebra.deg K A = 2 ∧ TauCeti.Algebra.index K A = 2 ∧
      NumberField.IsTotallyReal K ∧ ∀ w : NumberField.InfinitePlace K,
        ¬ TauCeti.Algebra.IsSplittingField K A w.Completion) := by rfl

/-- A central simple `K`-algebra `A` **satisfies the Eichler condition** if
`¬ FailsEichlerCondition K A`. -/
def SatisfiesEichlerCondition (K : Type*) [Field K] (A : Type*) [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] : Prop :=
  ¬ FailsEichlerCondition K A

/-- Explicit unfolding of `IntegralOrder.SatisfiesEichlerCondition`. -/
theorem satisfiesEichlerCondition_def (K : Type*) [Field K] (A : Type*) [Ring A]
    [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    SatisfiesEichlerCondition K A = ¬ FailsEichlerCondition K A := by rfl

/-- Over a number field `K`, `FailsEichlerCondition K A` holds iff `deg K A = 2` and `A` is
ramified at every infinite place of `K`. -/
theorem failsEichlerCondition_iff_deg_and_not_isSplittingField (K : Type*) [Field K]
    [NumberField K] (A : Type*) [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    [FiniteDimensional K A] :
    FailsEichlerCondition K A ↔ TauCeti.Algebra.deg K A = 2 ∧
      ∀ w : NumberField.InfinitePlace K, ¬ TauCeti.Algebra.IsSplittingField K A w.Completion := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2.2⟩, fun ⟨hdeg, hram⟩ ↦ ⟨hdeg, ?_, ⟨fun w ↦ ?_⟩, hram⟩⟩
  · obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
    have hle := TauCeti.Algebra.index_le_deg K A; have hpos := TauCeti.Algebra.index_pos K A
    rw [hdeg] at hle
    have h1 : TauCeti.Algebra.index K A ≠ 1 := fun h1 ↦ hram w
      (TauCeti.Algebra.IsSplittingField.of_isScalarTower K A K
        ((TauCeti.Algebra.isSplittingField_self_iff_index_eq_one K A).2 h1) w.Completion)
    omega
  · by_contra hnr
    let φ := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (NumberField.InfinitePlace.not_isReal_iff_isComplex.1 hnr)
    have hcomp : φ.symm.toRingHom.comp φ.toRingHom = RingHom.id _ := by ext z; simp
    have : IsAlgClosed w.Completion := ⟨fun p ↦ by
      have hsp := (IsAlgClosed.splits (p.map φ.toRingHom)).map φ.symm.toRingHom
      rwa [Polynomial.map_map, hcomp, Polynomial.map_id] at hsp⟩
    exact hram w (TauCeti.Algebra.isSplittingField_of_isSepClosed K A w.Completion)

end EichlerConditionDefs

section EichlerConditionCriteria

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A]

/-- Equivalence `SatisfiesEichlerCondition K A ↔ ¬ FailsEichlerCondition K A`. -/
@[simp, grind =]
theorem satisfiesEichlerCondition_iff_not_fails :
    SatisfiesEichlerCondition K A ↔ ¬ FailsEichlerCondition K A := Iff.rfl

/-- Invariance of `FailsEichlerCondition` under `K`-algebra equivalence. -/
theorem failsEichlerCondition_congr {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (e : A ≃ₐ[K] B) :
    FailsEichlerCondition K A ↔ FailsEichlerCondition K B := by
  simp only [FailsEichlerCondition, TauCeti.Algebra.deg_eq_of_algEquiv e,
    TauCeti.Algebra.index_eq_of_algEquiv e]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun w ↦ not_congr (TauCeti.Algebra.isSplittingField_congr K A w.Completion e)

/-- Invariance of `SatisfiesEichlerCondition` under `K`-algebra equivalence. -/
theorem satisfiesEichlerCondition_congr {B : Type*} [Ring B] [Algebra K B] [Algebra.IsCentral K B]
    [IsSimpleRing B] [FiniteDimensional K B] (e : A ≃ₐ[K] B) :
    SatisfiesEichlerCondition K A ↔ SatisfiesEichlerCondition K B :=
  not_congr (failsEichlerCondition_congr e)

/-- Any central simple `K`-algebra of degree `≠ 2` satisfies the Eichler condition. -/
theorem satisfiesEichlerCondition_of_deg_ne_two (h : TauCeti.Algebra.deg K A ≠ 2) :
    SatisfiesEichlerCondition K A := fun hf ↦ h hf.1

/-- Any central simple `K`-algebra of degree `> 2` satisfies the Eichler condition. -/
theorem satisfiesEichlerCondition_of_deg_gt_two (h : 2 < TauCeti.Algebra.deg K A) :
    SatisfiesEichlerCondition K A := satisfiesEichlerCondition_of_deg_ne_two h.ne'

/-- Any central simple `K`-algebra of Schur index `≠ 2` satisfies the Eichler condition. -/
theorem satisfiesEichlerCondition_of_index_ne_two (h : TauCeti.Algebra.index K A ≠ 2) :
    SatisfiesEichlerCondition K A := fun hf ↦ h hf.2.1

/-- Splitting at `w.Completion` for an archimedean place `w` implies the Eichler condition. -/
theorem satisfiesEichlerCondition_of_isSplittingField_infinitePlace
    (w : NumberField.InfinitePlace K) (hw : TauCeti.Algebra.IsSplittingField K A w.Completion) :
    SatisfiesEichlerCondition K A := fun hf ↦ hf.2.2.2 w hw

/-- Over any field `K` that is not totally real, every central simple `K`-algebra satisfies the
Eichler condition. -/
theorem satisfiesEichlerCondition_of_not_isTotallyReal (h : ¬ NumberField.IsTotallyReal K) :
    SatisfiesEichlerCondition K A := fun hf ↦ h hf.2.2.1

/-- **Matrix stabilization**: for **every** central simple `K`-algebra `A` and every `n ≥ 2`,
`Matrix (Fin n) (Fin n) A` satisfies the Eichler condition. -/
theorem satisfiesEichlerCondition_matrix_of_ge_two {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    SatisfiesEichlerCondition K (Matrix (Fin n) (Fin n) A) := by
  have hpos := TauCeti.Algebra.deg_pos K A
  by_cases h1 : TauCeti.Algebra.deg K A = 1
  · refine satisfiesEichlerCondition_of_index_ne_two ?_
    have hle := TauCeti.Algebra.index_le_deg K A; have hipos := TauCeti.Algebra.index_pos K A
    rw [TauCeti.Algebra.index_matrix, show TauCeti.Algebra.index K A = 1 by omega]; decide
  · refine satisfiesEichlerCondition_of_deg_gt_two ?_
    have hge2 : 2 ≤ TauCeti.Algebra.deg K A := by omega
    rw [TauCeti.Algebra.deg_matrix]; nlinarith

end EichlerConditionCriteria

/-- Every field `K`, viewed as a central simple `K`-algebra (`deg K K = 1`), satisfies the Eichler
condition. -/
theorem satisfiesEichlerCondition_self (K : Type*) [Field K] :
    SatisfiesEichlerCondition K K := satisfiesEichlerCondition_of_deg_ne_two (by simp)

/-- Intended-domain negative witness: Hamilton's rational quaternion algebra `ℍ[ℚ]` fails the
Eichler condition. -/
theorem failsEichlerCondition_quaternion_rat : FailsEichlerCondition ℚ ℍ[ℚ] := by
  have hdeg : TauCeti.Algebra.deg ℚ ℍ[ℚ] = 2 :=
    TauCeti.Algebra.deg_eq_of_finrank_eq_sq (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)
  rw [failsEichlerCondition_iff_deg_and_not_isSplittingField]
  refine ⟨hdeg, fun w hws ↦ ?_⟩
  obtain ⟨m, ⟨e⟩⟩ := (TauCeti.Algebra.isSplittingField_iff ℚ ℍ[ℚ] w.Completion).1 hws
  have hm : m = 2 := by
    have hsq := TauCeti.Algebra.finrank_eq_sq_of_algEquiv_matrix ℚ ℍ[ℚ] w.Completion e
    rw [_root_.Quaternion.finrank_eq_four] at hsq; nlinarith
  subst hm
  let φ : w.Completion ≃+* ℝ :=
    NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (NumberField.IsTotallyReal.isReal w)
  let eBC := TauCeti.QuaternionAlgebra.baseChange ℚ w.Completion (-1 : ℚ) 0 (-1 : ℚ)
  let ψ : ℍ[w.Completion, algebraMap ℚ w.Completion (-1), algebraMap ℚ w.Completion 0,
      algebraMap ℚ w.Completion (-1)] →+* ℍ[ℝ] :=
    { toFun q := ⟨φ q.re, φ q.imI, φ q.imJ, φ q.imK⟩, map_zero' := by ext <;> simp
      map_one' := by ext <;> simp, map_add' _ _ := by ext <;> simp
      map_mul' _ _ := by ext <;> simp }
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ _root_.QuaternionAlgebra.ext
    (φ.injective (congrArg _root_.QuaternionAlgebra.re hxy))
    (φ.injective (congrArg _root_.QuaternionAlgebra.imI hxy))
    (φ.injective (congrArg _root_.QuaternionAlgebra.imJ hxy))
    (φ.injective (congrArg _root_.QuaternionAlgebra.imK hxy))
  let E01 : Matrix (Fin 2) (Fin 2) w.Completion := Matrix.single 0 1 1
  have hE01_ne : E01 ≠ 0 := fun h ↦ by
    have h01 : E01 0 1 = 0 := by rw [h]; rfl
    simp [E01, Matrix.single] at h01
  have hE01_sq : E01 * E01 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E01, Matrix.mul_apply, Matrix.single]
  have h0_chain : ψ (eBC (e.symm 0)) = 0 :=
    (congrArg (fun x ↦ ψ (eBC x)) (map_zero e.symm)).trans
      ((congrArg ψ (map_zero eBC)).trans (map_zero ψ))
  let z : ℍ[ℝ] := ψ (eBC (e.symm E01))
  have hz_ne : z ≠ 0 := fun hz ↦
    hE01_ne (e.symm.injective (eBC.injective (hψ_inj (hz.trans h0_chain.symm))))
  have hz_sq : z * z = 0 :=
    (by simp only [z, map_mul] : z * z = ψ (eBC (e.symm (E01 * E01)))).trans
      ((congrArg (fun M ↦ ψ (eBC (e.symm M))) hE01_sq).trans h0_chain)
  exact hz_ne (mul_self_eq_zero.1 hz_sq)

/-- Intended-domain non-split positive witness: `Matrix (Fin 2) (Fin 2) ℍ[ℚ]` (degree `4`, Schur
index `2`) satisfies the Eichler condition. -/
theorem satisfiesEichlerCondition_matrix_two_quaternion_rat :
    SatisfiesEichlerCondition ℚ (Matrix (Fin 2) (Fin 2) ℍ[ℚ]) :=
  satisfiesEichlerCondition_matrix_of_ge_two le_rfl

/-! ### 4. Multiplier laws, PID/`ℚ` base cases, and non-maximal sharpness under standard axioms -/

section BaseCasesAndSharpness

private lemma mem_map_mulRight_unit_iff {R E : Type*} [CommSemiring R] [Ring E] [Algebra R E]
    (M : Submodule R E) (u : Eˣ) (z : E) :
    z ∈ M.map (LinearMap.mulRight R (u : E)) ↔ z * (↑u⁻¹ : E) ∈ M := by
  refine ⟨?_, fun hz ↦ ⟨z * (↑u⁻¹ : E), hz, by simp [mul_assoc]⟩⟩
  rintro ⟨m, hm, rfl⟩; simpa [mul_assoc] using hm

/-- Right translation of an `R`-submodule `M ⊆ E` by `u : Eˣ` preserves its left order. -/
theorem leftOrder_map_mulRight_unit {R E : Type*} [CommSemiring R] [Ring E] [Algebra R E]
    (M : Submodule R E) (u : Eˣ) :
    (M.map (LinearMap.mulRight R (u : E))).leftOrder = M.leftOrder := by
  ext x; simp only [Submodule.mem_leftOrder_iff, mem_map_mulRight_unit_iff]
  exact ⟨fun h m hm ↦ by simpa [mul_assoc] using h (m * (u : E)) (by simpa [mul_assoc] using hm),
    fun h z hz ↦ by simpa [mul_assoc] using h (z * (↑u⁻¹ : E)) hz⟩

/-- For an `R`-subalgebra `Λ ⊆ E` and `u : Eˣ`, the right order of `Λ · u` is `u⁻¹ Λ u`. -/
theorem rightOrder_toSubmodule_map_mulRight_unit {R E : Type*} [CommSemiring R] [Ring E]
    [Algebra R E] (Λ : Subalgebra R E) (u : Eˣ) :
    ((Subalgebra.toSubmodule Λ).map (LinearMap.mulRight R (u : E))).rightOrder =
      Λ.map (PaperLib.Units.conjAlgEquiv R u⁻¹).toAlgHom := by
  ext x
  simp only [Submodule.mem_rightOrder_iff, mem_map_mulRight_unit_iff, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_map]
  refine ⟨fun h ↦ ⟨(u : E) * x * (↑u⁻¹ : E), by simpa [mul_assoc] using h (u : E) (by simp),
    by simp [mul_assoc]⟩, fun ⟨a, ha, hx⟩ z hz ↦ ?_⟩
  subst hx; simpa [PaperLib.Units.conjAlgEquiv_apply, mul_assoc] using Λ.mul_mem hz ha

/-- **Unconditional base case over principal ideal domains**: over a PID `R` with fraction field
`F`, every full `R`-lattice `I : Submodule R F` has the form `(R · 1_F) · u` for some `u : Fˣ`. -/
theorem leftLattice_principal_of_isPrincipalIdealRing_bot {R F : Type*} [CommRing R]
    [IsPrincipalIdealRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (I : Submodule R F) [I.IsFullLattice F] :
    ∃ u : Fˣ, I = (Subalgebra.toSubmodule (⊥ : Subalgebra R F)).map
      (LinearMap.mulRight R (u : F)) := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  have h1_span : ∀ v ∈ (I : Set F),
      v ∈ span F ((Subalgebra.toSubmodule (⊥ : Subalgebra R F) : Submodule R F) : Set F) := by
    intro v _; rw [Subalgebra.coe_toSubmodule,
      (TauCeti.IntegralOrder.isOrder_bot (R := R) (F := F)).span_eq_top]; trivial
  obtain ⟨d, hd, hdI⟩ := (IsLattice.fg (A := F) (M := I)).exists_smul_mem_of_le_span R⁰ h1_span
  have hdF : algebraMap R F d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  let J : Ideal R := (I.map (LinearMap.lsmul R F d)).comap (Algebra.linearMap R F)
  obtain ⟨a, haJ⟩ := IsPrincipalIdealRing.principal J
  have ha0 : a ≠ 0 := fun ha0 ↦ by
    have hI0 : I = ⊥ := eq_bot_iff.2 fun x hx ↦ by
      obtain ⟨r, hr⟩ := Algebra.mem_bot.1 ((Subalgebra.mem_toSubmodule _).1 (hdI x hx))
      have hrJ : r ∈ J := ⟨x, hx, hr.symm⟩
      rw [haJ, ha0, Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot.2 rfl] at hrJ
      have hmul : algebraMap R F d * x = 0 := by
        rw [← algebraMap_smul F d x, Algebra.smul_def] at hr
        simpa [(Submodule.mem_bot R).1 hrJ] using hr.symm
      exact (mul_eq_zero.1 hmul).resolve_left hdF
    have htop_le_bot : (⊤ : Submodule F F) ≤ ⊥ := by
      rw [← IsFullLattice.span_eq_top (A := F) (M := I), span_le]
      exact fun x hx ↦ (Submodule.mem_bot F).2 ((Submodule.mem_bot R).1 (hI0 ▸ hx))
    exact one_ne_zero ((Submodule.mem_bot F).1 (htop_le_bot trivial))
  have haF : algebraMap R F a ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha0)
  let u : Fˣ := Units.mk0 (algebraMap R F a * (algebraMap R F d)⁻¹)
    (mul_ne_zero haF (inv_ne_zero hdF))
  refine ⟨u, le_antisymm (fun x hx ↦ ?_) ?_⟩
  · obtain ⟨r, hr⟩ := Algebra.mem_bot.1 ((Subalgebra.mem_toSubmodule _).1 (hdI x hx))
    have hrJ : r ∈ J := ⟨x, hx, hr.symm⟩
    rw [haJ, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hrJ
    obtain ⟨c, rfl⟩ := hrJ
    refine ⟨algebraMap R F c, Algebra.mem_bot.2 ⟨c, rfl⟩, ?_⟩
    have hx_eq : algebraMap R F d * x = algebraMap R F c * algebraMap R F a := by
      simpa [← algebraMap_smul F d x, Algebra.smul_def, map_mul, mul_comm] using hr.symm
    calc LinearMap.mulRight R (u : F) (algebraMap R F c)
        = (algebraMap R F c * algebraMap R F a) * (algebraMap R F d)⁻¹ := by simp [u, mul_assoc]
      _ = x := by
        rw [← hx_eq, mul_comm (algebraMap R F d) x, mul_assoc, mul_inv_cancel₀ hdF, mul_one]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hy
    have hca : c * a ∈ J := by
      rw [haJ, Ideal.submodule_span_eq, Ideal.mem_span_singleton]; exact ⟨c, mul_comm c a⟩
    obtain ⟨x, hxI, hdx⟩ := hca
    have hmul : algebraMap R F d * x = algebraMap R F c * algebraMap R F a := by
      simpa [← algebraMap_smul F d x, Algebra.smul_def, map_mul] using hdx
    have hx_eq : x = LinearMap.mulRight R (u : F) (algebraMap R F c) := by
      calc x = (algebraMap R F d * x) * (algebraMap R F d)⁻¹ := by
              rw [mul_comm (algebraMap R F d) x, mul_assoc, mul_inv_cancel₀ hdF, mul_one]
        _ = LinearMap.mulRight R (u : F) (algebraMap R F c) := by rw [hmul]; simp [u, mul_assoc]
    exact hx_eq ▸ hxI

/-- **Unconditional `deg = 1` base case over `ℚ`**: every full `ℤ`-lattice `I : Submodule ℤ ℚ` is a
principal right translate `(⊥ : Subalgebra ℤ ℚ) · u` for some `u : ℚˣ`. -/
theorem leftLattice_principal_rat_self (I : Submodule ℤ ℚ) [I.IsFullLattice ℚ] :
    ∃ u : ℚˣ, I = (Subalgebra.toSubmodule (⊥ : Subalgebra ℤ ℚ)).map
      (LinearMap.mulRight ℤ (u : ℚ)) :=
  leftLattice_principal_of_isPrincipalIdealRing_bot I

/-- **Sharpness of `IsMaximalOrder` in `M_2(ℚ)`**: `Matrix (Fin 2) (Fin 2) ℚ` satisfies the
Eichler condition over `ℚ`, yet the non-maximal Eichler `ℤ`-order `O = B_0(2ℤ)` admits the full
left `O`-lattice `I = M_2(ℤ)` which is not of the form `O · u` for any unit `u`. -/
theorem exists_not_leftLattice_principal_matrix_two_rat :
    SatisfiesEichlerCondition ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      ∃ (O : Subalgebra ℤ (Matrix (Fin 2) (Fin 2) ℚ))
        (I : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ)),
        TauCeti.IntegralOrder.IsOrder ℚ O ∧ ¬ TauCeti.IntegralOrder.IsMaximalOrder ℚ O ∧
        I.IsFullLattice ℚ ∧ O ≤ I.leftOrder ∧
        ∀ u : (Matrix (Fin 2) (Fin 2) ℚ)ˣ,
          I ≠ (Subalgebra.toSubmodule O).map
            (LinearMap.mulRight ℤ (u : Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine ⟨satisfiesEichlerCondition_matrix_of_ge_two (K := ℚ) (A := ℚ) (n := 2) le_rfl, ?_⟩
  let O := PaperLib.IntegralOrder.eichlerUpperOrder ℤ ℚ (Ideal.span {(2 : ℤ)})
  let M₂ℤ := PaperLib.IntegralOrder.matrixOrder ℤ ℚ (Fin 2)
  obtain ⟨hEichO, hnotMaxO⟩ :=
    PaperLib.IntegralOrder.eichlerUpperOrder_int_two_isEichlerOrder_and_not_isMaximalOrder
  refine ⟨O, Subalgebra.toSubmodule M₂ℤ, hEichO.isOrder, hnotMaxO,
    TauCeti.IntegralOrder.isOrder_iff_isFullLattice.1
      (PaperLib.IntegralOrder.matrixOrder_isOrder ℤ ℚ (Fin 2)), ?_, fun u heq ↦ ?_⟩
  · rw [Subalgebra.leftOrder_toSubmodule]
    exact PaperLib.IntegralOrder.eichlerUpperOrder_le_matrixOrder ℤ ℚ _
  · have hleft := congrArg Submodule.leftOrder heq
    rw [Subalgebra.leftOrder_toSubmodule, leftOrder_map_mulRight_unit,
      Subalgebra.leftOrder_toSubmodule] at hleft
    exact (PaperLib.IntegralOrder.eichlerUpperOrder_span_singleton_lt_matrixOrder ℤ ℚ (π := 2)
      (fun h ↦ by rcases Int.isUnit_iff.1 h with h | h <;> omega)).ne hleft.symm

end BaseCasesAndSharpness

/-! ### 5. Eichler's principal lattice theorem and Morita cancellation corollaries over `ℚ` -/

section MoritaHelpers

private lemma exists_nsmul_eq_tmul_one {M : Type*} [AddCommGroup M] (x : ℚ ⊗[ℤ] M) :
    ∃ (k : ℕ) (_ : k ≠ 0) (m : M), (k : ℚ) • x = (1 : ℚ) ⊗ₜ[ℤ] m := by
  induction x using TensorProduct.inductionOn with
  | tmul q m =>
    refine ⟨q.den, q.den_nz, q.num • m, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, Rat.den_mul_eq_num, ← TensorProduct.smul_tmul]; simp
  | add x₁ x₂ ih₁ ih₂ =>
    obtain ⟨k₁, hk₁, m₁, hm₁⟩ := ih₁; obtain ⟨k₂, hk₂, m₂, hm₂⟩ := ih₂
    refine ⟨k₁ * k₂, mul_ne_zero hk₁ hk₂, (k₂ : ℤ) • m₁ + (k₁ : ℤ) • m₂, ?_⟩
    rw [Nat.cast_mul, smul_add, mul_smul (k₁ : ℚ) (k₂ : ℚ) x₂, hm₂, mul_comm (k₁ : ℚ) (k₂ : ℚ),
      mul_smul (k₂ : ℚ) (k₁ : ℚ) x₁, hm₁, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
      ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']; simp

private lemma injective_tmul_one_int {P : Type v} [AddCommGroup P] [Module.Finite ℤ P]
    [Module.IsTorsionFree ℤ P] : Function.Injective (fun p : P ↦ (1 : ℚ) ⊗ₜ[ℤ] p) := by
  have : Module.Free ℤ P := (Module.free_iff_isTorsionFree).2 inferInstance
  let b := Module.Free.chooseBasis ℤ P
  have hrepr : ∀ (p : P) (i), (b.baseChange ℚ).repr ((1 : ℚ) ⊗ₜ[ℤ] p) i = (b.repr p i : ℚ) := by
    intro p i
    let f₁ : P →ₗ[ℤ] ℚ := ((Finsupp.lapply (R := ℚ) i).restrictScalars ℤ).comp
      (((b.baseChange ℚ).repr.toLinearMap.restrictScalars ℤ).comp (TensorProduct.mk ℤ ℚ P 1))
    let f₂ : P →ₗ[ℤ] ℚ :=
      (Int.castAddHom ℚ).toIntLinearMap.comp ((Finsupp.lapply (R := ℤ) i) ∘ₗ b.repr.toLinearMap)
    have hfg : f₁ = f₂ := b.ext fun j ↦ by
      classical
      change (b.baseChange ℚ).repr ((1 : ℚ) ⊗ₜ[ℤ] b j) i = (b.repr (b j) i : ℚ)
      rw [← b.baseChange_apply ℚ j, Basis.repr_self, Basis.repr_self]
      simp only [Finsupp.single_apply]; split_ifs <;> simp
    exact DFunLike.congr_fun hfg p
  intro p₁ p₂ hp
  have hp' : (1 : ℚ) ⊗ₜ[ℤ] p₁ = (1 : ℚ) ⊗ₜ[ℤ] p₂ := hp
  exact b.repr.injective (Finsupp.ext fun i ↦
    Int.cast_inj.1 (by rw [← hrepr p₁ i, ← hrepr p₂ i, hp']))

private noncomputable def ratTensorOrderAlgHom {B : Type u} [Ring B] [Algebra ℚ B]
    (Δ : Subalgebra ℤ B) : (ℚ ⊗[ℤ] Δ) →ₐ[ℚ] B :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ B) Δ.val fun q d ↦ by
    simpa only [Algebra.ofId_apply, Subalgebra.coe_val] using
      Algebra.commute_algebraMap_left q (d : B)

private noncomputable def ratTensorOrderAlgEquiv {B : Type u} [Ring B] [Algebra ℚ B]
    {Δ : Subalgebra ℤ B} (hΔ : TauCeti.IntegralOrder.IsOrder ℚ Δ) : (ℚ ⊗[ℤ] Δ) ≃ₐ[ℚ] B := by
  let g := ratTensorOrderAlgHom Δ
  have hg_tmul : ∀ (q : ℚ) (d : Δ), g (q ⊗ₜ[ℤ] d) = q • (d : B) := fun q d ↦ by
    rw [show g = ratTensorOrderAlgHom Δ from rfl, ratTensorOrderAlgHom,
      Algebra.TensorProduct.lift_tmul]
    simp [Algebra.smul_def]
  refine AlgEquiv.ofBijective g ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
  · have hsub : g (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨k, hk, d, hd⟩ := exists_nsmul_eq_tmul_one (x - y)
    have hkd : (d : B) = 0 := by
      have hgd := congrArg g.toLinearMap hd
      rw [map_smul, show g.toLinearMap (x - y) = 0 from hsub, smul_zero] at hgd
      simpa [hg_tmul] using hgd.symm
    have hd0 : d = 0 := Subtype.ext hkd
    have hsmul0 : (k : ℚ) • (x - y) = 0 := by rw [hd, hd0, TensorProduct.tmul_zero]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hsmul0).resolve_left (Nat.cast_ne_zero.2 hk))
  · exact (span_le (p := LinearMap.range g.toLinearMap)).2
      (fun x hx ↦ ⟨(1 : ℚ) ⊗ₜ[ℤ] ⟨x, hx⟩, by change g ((1 : ℚ) ⊗ₜ[ℤ] ⟨x, hx⟩) = x; simp [hg_tmul]⟩)
      (by simp [hΔ.span_eq_top])

private lemma ratTensorOrderAlgEquiv_tmul_one {B : Type u} [Ring B] [Algebra ℚ B]
    {Δ : Subalgebra ℤ B} (hΔ : TauCeti.IntegralOrder.IsOrder ℚ Δ) (d : Δ) :
    ratTensorOrderAlgEquiv hΔ ((1 : ℚ) ⊗ₜ[ℤ] d) = (d : B) := by
  change ratTensorOrderAlgHom Δ ((1 : ℚ) ⊗ₜ[ℤ] d) = (d : B)
  rw [ratTensorOrderAlgHom, Algebra.TensorProduct.lift_tmul]; simp

end MoritaHelpers

private structure RatLoweredAlg (m : ℕ) : Type where
  coords : Fin m → ℚ

/-- **Eichler's Principal Left-Lattice Theorem over `ℚ`** (Eichler 1938, *Math. Z.* 43, 481–494;
Reiner 2003, *Maximal Orders*, Theorem 34.9 & Corollary 34.21): let `A` be a finite-dimensional
central simple `ℚ`-algebra satisfying `SatisfiesEichlerCondition ℚ A`, let `Λ` be a maximal
`ℤ`-order in `A`, and let `I : Submodule ℤ A` be a full `ℤ`-lattice in `A` preserved under left
multiplication by `Λ` (`Λ ≤ I.leftOrder`). Then `I` is a principal right translate `Λ · u` for
some unit `u : Aˣ`. -/
theorem eichler_leftLattice_principal_rat
    (A : Type u) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A]
    [IsSimpleRing A] [FiniteDimensional ℚ A]
    (hEich : SatisfiesEichlerCondition ℚ A)
    (Λ : Subalgebra ℤ A) (hΛ : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ)
    (I : Submodule ℤ A) [I.IsFullLattice ℚ] (hI : Λ ≤ I.leftOrder) :
    ∃ u : Aˣ, I = (Subalgebra.toSubmodule Λ).map (LinearMap.mulRight ℤ (u : A)) := by
  have hdeg_pos : 0 < TauCeti.Algebra.deg ℚ A := TauCeti.Algebra.deg_pos ℚ A
  by_cases hdeg1 : TauCeti.Algebra.deg ℚ A = 1
  · have hfin1 : Module.finrank ℚ A = 1 := by
      rw [← TauCeti.Algebra.deg_sq ℚ A, hdeg1, one_pow]
    have hinj : Function.Injective (Algebra.ofId ℚ A) := RingHom.injective (algebraMap ℚ A)
    have htop : LinearMap.range (Algebra.ofId ℚ A).toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj hinj).trans (by rw [Module.finrank_self, hfin1]))
    let e : ℚ ≃ₐ[ℚ] A := AlgEquiv.ofBijective (Algebra.ofId ℚ A)
      ⟨hinj, fun a ↦ by
        obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top : a ∈ _)
        exact ⟨y, hy⟩⟩
    let Λ' : Subalgebra ℤ ℚ := Λ.map (e.symm.restrictScalars ℤ).toAlgHom
    have hΛ'ord : TauCeti.IntegralOrder.IsOrder ℚ Λ' :=
      PaperLib.IntegralOrder.IsOrder.map_algEquiv hΛ.isOrder e.symm
    have hΛ'_eq : Λ' = ⊥ := eq_bot_iff.2 fun q hq ↦
      Algebra.mem_bot.2 (IsIntegrallyClosed.isIntegral_iff.1 (hΛ'ord.isIntegral hq))
    let I' : Submodule ℤ ℚ := I.map (e.symm.toLinearMap.restrictScalars ℤ)
    have hI'_fg : I'.FG := (Module.Finite.iff_fg.mp ‹I.IsFullLattice ℚ›.finite).map _
    have hI'_span : span ℚ (I' : Set ℚ) = ⊤ := eq_top_iff.2 fun q _ ↦ by
      have hq_mem : e.symm (e q) ∈ span ℚ (I' : Set ℚ) :=
        (span_le (p := (span ℚ (I' : Set ℚ)).comap e.symm.toLinearMap)).2
          (fun x hx ↦ subset_span ⟨x, hx, rfl⟩)
          (by simp [‹I.IsFullLattice ℚ›.span_eq_top])
      simpa using hq_mem
    have : I'.IsLattice ℚ := IsLattice.of_fg ℚ hI'_fg
    have : I'.IsFullLattice ℚ := ⟨hI'_span⟩
    obtain ⟨u', hu'⟩ := leftLattice_principal_rat_self I'
    refine ⟨Units.map e.toMonoidHom u', ?_⟩
    ext a
    simp only [Submodule.mem_map, LinearMap.mulRight_apply, Subalgebra.mem_toSubmodule,
      Units.coe_map]
    constructor
    · intro ha
      have ha' : e.symm a ∈ I' := ⟨a, ha, rfl⟩
      rw [hu'] at ha'
      rcases ha' with ⟨q, hq, hqa⟩
      have hq' : q ∈ Λ' := hΛ'_eq.symm ▸ hq
      rcases hq' with ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simpa [map_mul] using congrArg e hqa⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : e.symm x ∈ (⊥ : Subalgebra ℤ ℚ) := hΛ'_eq ▸ ⟨x, hx, rfl⟩
      have hprod : e.symm (x * e (u' : ℚ)) ∈ I' := by
        rw [hu']
        exact ⟨e.symm x, hx', by simp [map_mul]⟩
      rcases hprod with ⟨b, hb, hba⟩
      have hbe : b = x * e (u' : ℚ) := e.symm.injective hba
      change x * e (u' : ℚ) ∈ I
      rwa [← hbe]
  · have hn2 : 2 ≤ TauCeti.Algebra.deg ℚ A := by omega
    let b := Module.finBasis ℚ A
    let φ : RatLoweredAlg (Module.finrank ℚ A) ≃ A :=
      ⟨fun c ↦ b.equivFun.symm c.coords, fun a ↦ ⟨b.equivFun a⟩,
        fun ⟨c⟩ ↦ congrArg RatLoweredAlg.mk (b.equivFun.apply_symm_apply c), fun a ↦ by simp⟩
    let _ : Ring (RatLoweredAlg (Module.finrank ℚ A)) := φ.ring
    let _ : Algebra ℚ (RatLoweredAlg (Module.finrank ℚ A)) := φ.algebra ℚ
    let eAlg : RatLoweredAlg (Module.finrank ℚ A) ≃ₐ[ℚ] A := φ.algEquiv ℚ
    have : Algebra.IsCentral ℚ (RatLoweredAlg (Module.finrank ℚ A)) := by
      refine ⟨fun d hd ↦ ?_⟩
      have hdA : eAlg d ∈ Subalgebra.center ℚ A := by
        rw [Subalgebra.mem_center_iff]; intro a
        obtain ⟨y, rfl⟩ := eAlg.surjective a
        rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hd y]
      obtain ⟨c, hc⟩ := Algebra.IsCentral.out hdA
      exact ⟨c, eAlg.injective (by simpa using hc)⟩
    have : IsSimpleRing (RatLoweredAlg (Module.finrank ℚ A)) :=
      IsSimpleRing.of_ringEquiv eAlg.symm.toRingEquiv inferInstance
    have : FiniteDimensional ℚ (RatLoweredAlg (Module.finrank ℚ A)) :=
      Module.Finite.equiv eAlg.symm.toLinearEquiv
    have hnB : 2 ≤ TauCeti.Algebra.deg ℚ (RatLoweredAlg (Module.finrank ℚ A)) := by
      rw [TauCeti.Algebra.deg_eq_of_algEquiv eAlg]; exact hn2
    have hEB : TauCeti.Algebra.deg ℚ (RatLoweredAlg (Module.finrank ℚ A)) ≠ 2 ∨
        ∃ w₀ : NumberField.InfinitePlace ℚ,
          TauCeti.Algebra.IsSplittingField ℚ (RatLoweredAlg (Module.finrank ℚ A))
            w₀.Completion := by
      have hsat : SatisfiesEichlerCondition ℚ (RatLoweredAlg (Module.finrank ℚ A)) :=
        (satisfiesEichlerCondition_congr eAlg).2 hEich
      rw [satisfiesEichlerCondition_iff_not_fails,
        failsEichlerCondition_iff_deg_and_not_isSplittingField] at hsat
      by_cases h2 : TauCeti.Algebra.deg ℚ (RatLoweredAlg (Module.finrank ℚ A)) = 2
      · right; by_contra! hram; exact hsat ⟨h2, hram⟩
      · left; exact h2
    let ΛB : Subalgebra ℤ (RatLoweredAlg (Module.finrank ℚ A)) :=
      Λ.map (eAlg.symm.restrictScalars ℤ).toAlgHom
    have hΛB : TauCeti.IntegralOrder.IsMaximalOrder ℚ ΛB :=
      (PaperLib.IntegralOrder.isMaximalOrder_map_algEquiv_iff eAlg.symm).2 hΛ
    let IB : Submodule ℤ (RatLoweredAlg (Module.finrank ℚ A)) :=
      I.map (eAlg.symm.toLinearMap.restrictScalars ℤ)
    have hIB_fg : IB.FG := (Module.Finite.iff_fg.mp ‹I.IsFullLattice ℚ›.finite).map _
    have hIB_span : span ℚ (IB : Set (RatLoweredAlg (Module.finrank ℚ A))) = ⊤ :=
      eq_top_iff.2 fun y _ ↦ by
        have hy_mem : eAlg y ∈ span ℚ (I : Set A) := by
          simp [‹I.IsFullLattice ℚ›.span_eq_top]
        have hle : span ℚ (I : Set A) ≤
            (span ℚ (IB : Set (RatLoweredAlg (Module.finrank ℚ A)))).comap
              eAlg.symm.toLinearMap :=
          span_le.2 fun x hx ↦ subset_span ⟨x, hx, rfl⟩
        simpa using hle hy_mem
    have : IB.IsLattice ℚ := IsLattice.of_fg ℚ hIB_fg
    have : IB.IsFullLattice ℚ := ⟨hIB_span⟩
    have hIB_left : ΛB ≤ IB.leftOrder := by
      rintro y ⟨x, hx, rfl⟩
      rw [Submodule.mem_leftOrder_iff]
      rintro z ⟨i, hi, rfl⟩
      exact ⟨x * i, (Submodule.mem_leftOrder_iff.mp (hI hx)) i hi, by simp [map_mul]⟩
    obtain ⟨uB, huB⟩ := PaperLib.IntegralOrder.eichler_leftLattice_principal_rat_zero
      (RatLoweredAlg (Module.finrank ℚ A)) hnB hEB ΛB hΛB IB hIB_left
    refine ⟨Units.map eAlg.toMonoidHom uB, ?_⟩
    ext a
    simp only [Submodule.mem_map, LinearMap.mulRight_apply, Subalgebra.mem_toSubmodule,
      Units.coe_map]
    constructor
    · intro ha
      have haB : eAlg.symm a ∈ IB := ⟨a, ha, rfl⟩
      rw [huB] at haB
      rcases haB with ⟨y, ⟨x, hx, rfl⟩, hya⟩
      exact ⟨x, hx, by simpa [map_mul] using congrArg eAlg hya⟩
    · rintro ⟨x, hx, rfl⟩
      have hprod : eAlg.symm (x * eAlg (uB : RatLoweredAlg (Module.finrank ℚ A))) ∈ IB := by
        rw [huB]
        exact ⟨eAlg.symm x, ⟨x, hx, rfl⟩, by simp [map_mul]⟩
      rcases hprod with ⟨b, hb, hba⟩
      have hbe : b = x * eAlg (uB : RatLoweredAlg (Module.finrank ℚ A)) :=
        eAlg.symm.injective hba
      change x * eAlg (uB : RatLoweredAlg (Module.finrank ℚ A)) ∈ I
      rwa [← hbe]

/-- **Global conjugacy of maximal `ℤ`-orders under the Eichler condition** (Eichler 1938; Reiner
2003, *Maximal Orders*, Corollary 34.21): in any finite-dimensional central simple `ℚ`-algebra `A`
satisfying `SatisfiesEichlerCondition ℚ A`, any two maximal `ℤ`-orders `Λ₁, Λ₂` in `A` are
conjugate by a unit `u : Aˣ`. -/
theorem eichler_maximalOrder_conjugacy_rat
    (A : Type u) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A]
    [IsSimpleRing A] [FiniteDimensional ℚ A]
    (hEich : SatisfiesEichlerCondition ℚ A) (Λ₁ Λ₂ : Subalgebra ℤ A)
    (h₁ : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ₁)
    (h₂ : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ₂) :
    ∃ u : Aˣ,
      Λ₂ = Λ₁.map (((PaperLib.Units.conjAlgEquiv ℚ u).restrictScalars ℤ).toAlgHom) := by
  let I : Submodule ℤ A := Subalgebra.toSubmodule Λ₁ * Subalgebra.toSubmodule Λ₂
  have hΛ₁_le_I : Subalgebra.toSubmodule Λ₁ ≤ I := fun x hx ↦ by
    simpa only [mul_one] using mul_mem_mul hx ((Subalgebra.mem_toSubmodule Λ₂).2 Λ₂.one_mem)
  have : I.IsLattice ℚ := IsLattice.of_fg ℚ
    ((Module.Finite.iff_fg.1 h₁.isOrder.finite).mul (Module.Finite.iff_fg.1 h₂.isOrder.finite))
  have : I.IsFullLattice ℚ :=
    ⟨top_unique (h₁.isOrder.span_eq_top.symm.trans_le (span_mono hΛ₁_le_I))⟩
  have hI_left : Λ₁ ≤ I.leftOrder := by
    rw [Submodule.le_leftOrder_iff, ← mul_assoc]
    exact mul_le.2 fun x hx y hy ↦ mul_mem_mul
      (mul_le.2 (fun a ha b hb ↦ (Subalgebra.mem_toSubmodule Λ₁).2 (Λ₁.mul_mem ha hb)) hx) hy
  have hI_right : Λ₂ ≤ I.rightOrder := by
    rw [Submodule.le_rightOrder_iff, mul_assoc]
    exact mul_le.2 fun x hx y hy ↦ mul_mem_mul hx
      (mul_le.2 (fun a ha b hb ↦ (Subalgebra.mem_toSubmodule Λ₂).2 (Λ₂.mul_mem ha hb)) hy)
  obtain ⟨v, hv⟩ := eichler_leftLattice_principal_rat A hEich Λ₁ h₁ I hI_left
  have hright_eq : I.rightOrder =
      Λ₁.map (((PaperLib.Units.conjAlgEquiv ℚ v⁻¹).restrictScalars ℤ).toAlgHom) := by
    rw [hv, rightOrder_toSubmodule_map_mulRight_unit]
    ext x; simp [PaperLib.Units.conjAlgEquiv_apply]
  exact ⟨v⁻¹, h₂.eq_of_le
    (PaperLib.IntegralOrder.IsOrder.map_algEquiv h₁.isOrder (PaperLib.Units.conjAlgEquiv ℚ v⁻¹))
    (hright_eq ▸ hI_right)⟩

/-- **Swan–Jacobinski freeness for higher-rank lattices over `ℚ`** (Swan 1962; Jacobinski 1968,
*Acta Math.* 121, 1–29; Reiner 2003, *Maximal Orders*, Corollary 35.11(iv)): let `B` be **any**
finite-dimensional central simple `ℚ`-algebra (including definite quaternion division algebras
failing the Eichler condition), let `Δ` be a maximal `ℤ`-order in `B`, let `n ≥ 2`, and let `P` be
a finitely generated `ℤ`-torsion-free left `Δ`-module with
`Module.finrank ℚ (ℚ ⊗[ℤ] P) = n * Module.finrank ℚ B`. Then `P` is free of rank `n` over `Δ`
(`Nonempty (P ≃ₗ[Δ] (Fin n → Δ))`). -/
theorem swan_jacobinski_free_of_rank_ge_two_rat
    (B : Type u) [Ring B] [Algebra ℚ B] [Algebra.IsCentral ℚ B]
    [IsSimpleRing B] [FiniteDimensional ℚ B]
    (Δ : Subalgebra ℤ B) (hΔ : TauCeti.IntegralOrder.IsMaximalOrder ℚ Δ) {n : ℕ} (hn : 2 ≤ n)
    (P : Type v) [AddCommGroup P] [Module Δ P] [Module.Finite ℤ P] [Module.IsTorsionFree ℤ P]
    (hrank : Module.finrank ℚ (ℚ ⊗[ℤ] P) = n * Module.finrank ℚ B) :
    Nonempty (P ≃ₗ[Δ] (Fin n → Δ)) := by
  have : NeZero n := ⟨by omega⟩
  have : IsArtinianRing B := IsArtinianRing.of_finite ℚ B
  have : IsScalarTower ℤ Δ P := IsScalarTower.of_algebraMap_smul fun z p ↦
    Int.induction_on z (by simp)
      (fun i ih ↦ by rw [map_add, map_one, add_smul, one_smul, ih, add_smul, one_smul])
      (fun i ih ↦ by rw [map_sub, map_one, sub_smul, one_smul, ih, sub_smul, one_smul])
  let i₀ : Fin n := ⟨0, by omega⟩
  let eΔ : (ℚ ⊗[ℤ] Δ) ≃ₐ[ℚ] B := ratTensorOrderAlgEquiv hΔ.isOrder
  have : FiniteDimensional ℚ (ℚ ⊗[ℤ] Δ) := Module.Finite.equiv eΔ.symm.toLinearEquiv
  have : IsArtinianRing (ℚ ⊗[ℤ] Δ) := IsArtinianRing.of_finite ℚ (ℚ ⊗[ℤ] Δ)
  have : IsSimpleRing (ℚ ⊗[ℤ] Δ) := IsSimpleRing.of_ringEquiv eΔ.symm.toRingEquiv inferInstance
  have hrankR : Module.finrank ℚ (ℚ ⊗[ℤ] P) = Module.finrank ℚ (Fin n → (ℚ ⊗[ℤ] Δ)) := by
    rw [hrank, ← eΔ.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨eV⟩ : Nonempty ((ℚ ⊗[ℤ] P) ≃ₗ[ℚ ⊗[ℤ] Δ] (Fin n → (ℚ ⊗[ℤ] Δ))) :=
    IsSimpleRing.nonempty_linearEquiv_of_finrank_eq ℚ hrankR
  let eVQ : (ℚ ⊗[ℤ] P) ≃ₗ[ℚ] (Fin n → B) :=
    (eV.restrictScalars ℚ).trans (LinearEquiv.piCongrRight fun _ ↦ eΔ.toLinearEquiv)
  let ι : P →ₗ[ℤ] (Fin n → B) := (eVQ.toLinearMap.restrictScalars ℤ).comp (TensorProduct.mk ℤ ℚ P 1)
  have hι_inj : Function.Injective ι := eVQ.injective.comp injective_tmul_one_int
  have hι_smul : ∀ (d : Δ) (p : P), ι (d • p) = fun j ↦ (d : B) * ι p j := fun d p ↦ by
    ext j
    have hsm : (1 : ℚ) ⊗ₜ[ℤ] (d • p) = ((1 : ℚ) ⊗ₜ[ℤ] d) • ((1 : ℚ) ⊗ₜ[ℤ] p) := by simp
    change eΔ (eV ((1 : ℚ) ⊗ₜ[ℤ] (d • p)) j) = (d : B) * eΔ (eV ((1 : ℚ) ⊗ₜ[ℤ] p) j)
    rw [hsm, eV.map_smul, Pi.smul_apply, smul_eq_mul, map_mul, ratTensorOrderAlgEquiv_tmul_one]
  have hι_span : span ℚ (Set.range ι) = ⊤ := eq_top_iff.2 fun w _ ↦ by
    obtain ⟨k, hk, p, hp⟩ := exists_nsmul_eq_tmul_one (eVQ.symm w)
    have hkw : (k : ℚ) • w = ι p := by
      have h1 := congrArg eVQ hp; rwa [map_smul, eVQ.apply_symm_apply] at h1
    have hmem := smul_mem (span ℚ (Set.range ι)) (k : ℚ)⁻¹ (subset_span ⟨p, rfl⟩)
    rwa [← hkw, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk), one_smul] at hmem
  let S : Subalgebra ℤ (Matrix (Fin n) (Fin n) B) := matrixOrderOver (Fin n) Δ
  let Φ : (Fin n → P) →ₗ[ℤ] Matrix (Fin n) (Fin n) B :=
    { toFun v := Matrix.of fun i j ↦ ι (v i) j
      map_add' _ _ := by ext i j; simp, map_smul' _ _ := by ext i j; simp }
  have hΦ_inj : Function.Injective Φ := fun v₁ v₂ hv ↦ by
    ext i; exact hι_inj (funext fun j ↦ congrFun (congrFun hv i) j)
  let I : Submodule ℤ (Matrix (Fin n) (Fin n) B) := LinearMap.range Φ
  have hI_fg : I.FG := by
    rw [show I = LinearMap.range Φ from rfl, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := ℤ) (M := Fin n → P)).map Φ
  have hI_span : span ℚ (I : Set (Matrix (Fin n) (Fin n) B)) = ⊤ := eq_top_iff.2 fun Y _ ↦ by
    have hY_sum : Y = ∑ i : Fin n, Matrix.of (fun r c ↦ if r = i then Y i c else 0) := by
      ext r c; rw [Matrix.sum_apply, Finset.sum_eq_single r]; · simp
      · intro i _ hir; simp [Ne.symm hir]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hY_sum]; refine sum_mem fun i _ ↦ ?_
    let rowMap : (Fin n → B) →ₗ[ℚ] Matrix (Fin n) (Fin n) B :=
      { toFun w := Matrix.of fun r c ↦ if r = i then w c else 0
        map_add' _ _ := by ext r c; dsimp; split_ifs <;> simp
        map_smul' _ _ := by ext r c; dsimp; split_ifs <;> simp }
    exact (span_le (p := (span ℚ (I : Set (Matrix (Fin n) (Fin n) B))).comap rowMap)).2
      (by rintro _ ⟨p, rfl⟩; refine subset_span ⟨Pi.single i p, ?_⟩
          ext r c; by_cases hr : r = i; · subst hr; simp [Φ, rowMap]
          · simp [Φ, rowMap, hr])
      (by simp [hι_span] : Y i ∈ span ℚ (Set.range ι))
  have : I.IsFullLattice ℚ := { toIsLattice := IsLattice.of_fg ℚ hI_fg, span_eq_top := hI_span }
  have hS_left : S ≤ I.leftOrder := by
    intro X hX; rw [Submodule.mem_leftOrder_iff]; rintro _ ⟨v, rfl⟩
    exact ⟨fun i ↦ ∑ k : Fin n, (⟨X i k, hX i k⟩ : Δ) • v k,
      by ext i j; simp [Φ, Matrix.mul_apply, map_sum, hι_smul]⟩
  obtain ⟨u, hu⟩ := eichler_leftLattice_principal_rat (Matrix (Fin n) (Fin n) B)
    (satisfiesEichlerCondition_matrix_of_ge_two hn) S
    (isMaximalOrder_matrixOrderOver TauCeti.nondegenerate_regularTraceForm (Fin n) hΔ) I hS_left
  have hΦ_uinv : ∀ v : Fin n → P, Φ v * (↑u⁻¹ : Matrix (Fin n) (Fin n) B) ∈ S := fun v ↦
    (mem_map_mulRight_unit_iff (Subalgebra.toSubmodule S) u (Φ v)).1 (hu ▸ ⟨v, rfl⟩)
  let f : P →ₗ[Δ] (Fin n → Δ) :=
    { toFun p j := ⟨(Φ (Pi.single i₀ p) * (↑u⁻¹ : Matrix (Fin n) (Fin n) B)) i₀ j,
        hΦ_uinv (Pi.single i₀ p) i₀ j⟩
      map_add' p₁ p₂ := by
        ext j; change (Φ (Pi.single i₀ (p₁ + p₂)) * (↑u⁻¹ : Matrix (Fin n) (Fin n) B)) i₀ j = _ + _
        rw [Pi.single_add, map_add, add_mul, Matrix.add_apply]
      map_smul' d p := by
        ext j; change (Φ (Pi.single i₀ (d • p)) * (↑u⁻¹ : Matrix (Fin n) (Fin n) B)) i₀ j = _
        have hmul : Φ (Pi.single i₀ (d • p)) =
            Matrix.single i₀ i₀ (d : B) * Φ (Pi.single i₀ p) := by
          ext r c; rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
          · by_cases hr : r = i₀; · subst hr; simp [Φ, hι_smul]
            · simp [Φ, Matrix.single, Ne.symm hr, hr]
          · intro k _ hk; simp [Matrix.single, Ne.symm hk]
          · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
        rw [hmul, mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i₀]
        · simp
        · intro k _ hk; simp [Matrix.single, Ne.symm hk]
        · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀ }
  refine ⟨LinearEquiv.ofBijective f ⟨fun p₁ p₂ hfp ↦ ?_, fun w ↦ ?_⟩⟩
  · have hf0 : f (p₁ - p₂) = 0 := by rw [map_sub, hfp, sub_self]
    have hmat0 : Φ (Pi.single i₀ (p₁ - p₂)) * (↑u⁻¹ : Matrix (Fin n) (Fin n) B) = 0 := by
      ext r c; by_cases hr : r = i₀
      · subst hr; exact congrArg Subtype.val (congrFun hf0 c)
      · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [show Φ (Pi.single i₀ (p₁ - p₂)) r k = 0 by simp [Φ, hr], zero_mul]
    have hΦ0 : Φ (Pi.single i₀ (p₁ - p₂)) = 0 := by
      simpa [mul_assoc] using congrArg (· * (u : Matrix (Fin n) (Fin n) B)) hmat0
    simpa using sub_eq_zero.1 (congrFun (hΦ_inj (hΦ0.trans (map_zero Φ).symm)) i₀)
  · let M : Matrix (Fin n) (Fin n) B := Matrix.of fun r c ↦ if r = i₀ then (w c : B) else 0
    have hM_mem : M ∈ S := fun r c ↦ by
      change (if r = i₀ then (w c : B) else 0) ∈ Δ; split_ifs; exacts [(w c).2, Δ.zero_mem]
    obtain ⟨v, hv⟩ : M * (u : Matrix (Fin n) (Fin n) B) ∈ I := hu ▸ ⟨M, hM_mem, rfl⟩
    have hv_zero : ∀ r : Fin n, r ≠ i₀ → v r = 0 := fun r hr ↦ hι_inj (funext fun c ↦ by
      have hrc : Φ v r c = (M * (u : Matrix (Fin n) (Fin n) B)) r c := congrFun (congrFun hv r) c
      have hMu0 : (M * (u : Matrix (Fin n) (Fin n) B)) r c = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [M, hr]
      simpa [Φ] using hrc.trans hMu0)
    have hv_eq : v = Pi.single i₀ (v i₀) := by
      ext r; by_cases hr : r = i₀; · subst hr; simp
      · simp [hr, hv_zero r hr]
    refine ⟨v i₀, ?_⟩
    ext c
    have hMuinv : Φ (Pi.single i₀ (v i₀)) * (↑u⁻¹ : Matrix (Fin n) (Fin n) B) = M := by
      rw [← hv_eq, hv]; simp [mul_assoc]
    change (Φ (Pi.single i₀ (v i₀)) * (↑u⁻¹ : Matrix (Fin n) (Fin n) B)) i₀ c = (w c : B)
    rw [hMuinv]; simp [M]

end IntegralOrder
