module

public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.RingTheory.CyclicCohomology.Derivation
public import TauCeti.RingTheory.CyclicCohomology.Normalized.Basic

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Matrix.Basis

/-!
# Trailing Antisymmetrization and Higher Trace-Derivation Cocycles
For a commutative ring `R`, an associative `R`-algebra `A`, and an `R`-module `M`, this module
develops trailing antisymmetrization (`trailingPerm`, `trailingPermCochain`,
`trailingAntisymmetrize`) on Hochschild cochains — coboundary annihilation, cohomology descent
`hochschildCohomology.trailingAntisymmetrize`, and Connes `B` intertwining with `barContraction` —
along with higher noncommutative trace-derivation cochains and cyclic cocycles
(`orderedTraceDerivationCochain`, `traceDerivationTupleCochain`, `traceDerivationTupleCocycle`).

## Main declarations
* `DerivationTuple.trailingPerm`, `DerivationTuple.trailingPermCochain`,
  `DerivationTuple.IsTrailingAlternating`, `DerivationTuple.trailingAntisymmetrize`,
  `DerivationTuple.hochschildCohomology.trailingAntisymmetrize`.
* `DerivationTuple.orderedTraceDerivationCochain`, `DerivationTuple.traceDerivationTupleCochain`,
  `DerivationTuple.traceDerivationTupleCocycle`,
  `DerivationTuple.traceDerivationTupleCochain_compLinearMap`.
-/

public section
namespace DerivationTuple
open Equiv TauCeti
open scoped Nat

/-! ### Trailing permutations and antisymmetrization on cochains -/
section TrailingPerm
/-- Permutation of `Fin (n + 1)` fixing `0` and acting as `i.succ ↦ (σ i).succ` on trailing
indices. -/
def trailingPerm {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin (n + 1)) := Perm.decomposeFin.symm (0, σ)

/-- Definitional equation for `trailingPerm`. -/
theorem trailingPerm_def {n : ℕ} (σ : Perm (Fin n)) :
    trailingPerm σ = Perm.decomposeFin.symm (0, σ) := (rfl)

/-- `trailingPerm σ` fixes `0`. -/
@[simp, grind =] theorem trailingPerm_zero {n : ℕ} (σ : Perm (Fin n)) : trailingPerm σ 0 = 0 := by
  simp [trailingPerm_def]

/-- On `i.succ`, `trailingPerm σ` acts as `(σ i).succ`. -/
@[simp, grind =] theorem trailingPerm_succ {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    trailingPerm σ i.succ = (σ i).succ := by simp [trailingPerm_def]

/-- The identity permutation lifts to `1` under `trailingPerm`. -/
@[simp] theorem trailingPerm_one (n : ℕ) : trailingPerm (1 : Perm (Fin n)) = 1 := by
  ext i; cases i using Fin.cases <;> simp

/-- `trailingPerm` is a group homomorphism with respect to permutation multiplication. -/
theorem trailingPerm_mul {n : ℕ} (τ σ : Perm (Fin n)) :
    trailingPerm (τ * σ) = trailingPerm τ * trailingPerm σ := by
  ext i; cases i using Fin.cases <;> simp

/-- `trailingPerm` commutes with permutation inversion. -/
theorem trailingPerm_inv {n : ℕ} (σ : Perm (Fin n)) : trailingPerm σ⁻¹ = (trailingPerm σ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← trailingPerm_mul, inv_mul_cancel, trailingPerm_one])

/-- The inverse equivalence `(trailingPerm σ).symm` equals `trailingPerm σ.symm`. -/
@[simp] theorem trailingPerm_symm {n : ℕ} (σ : Perm (Fin n)) :
    (trailingPerm σ).symm = trailingPerm σ.symm := (trailingPerm_inv σ).symm

/-- `trailingPerm` preserves permutation signs. -/
@[simp] theorem sign_trailingPerm {n : ℕ} (σ : Perm (Fin n)) :
    Perm.sign (trailingPerm σ) = Perm.sign σ := by simp [trailingPerm_def]

/-- Precomposing `Fin.cons x b` with `trailingPerm σ` permutes only the tail `b` by `σ`. -/
@[simp] theorem cons_comp_trailingPerm {α : Type*} {n : ℕ} (x : α) (b : Fin n → α)
    (σ : Perm (Fin n)) :
    (Fin.cons x b : Fin (n + 1) → α) ∘ trailingPerm σ = Fin.cons x (b ∘ σ) := by
  funext i; cases i using Fin.cases <;> simp

private theorem sum_perm_sign_eq_zero_of_swap_right {M : Type*} [AddCommGroup M] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (F : Perm (Fin n) → M)
    (hF : ∀ σ : Perm (Fin n), F (σ * swap i j) = F σ) :
    ∑ σ : Perm (Fin n), Perm.sign σ • F σ = 0 := by
  refine Finset.sum_involution (fun σ _ ↦ σ * swap i j)
    (fun σ _ ↦ by
      rw [Perm.sign_mul, Perm.sign_swap hij, mul_neg_one, Units.neg_smul, hF σ, add_neg_cancel])
    (fun σ _ _ hmul ↦ hij ?_) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp [mul_assoc])
  have h2 := Perm.congr_fun (mul_left_cancel (hmul.trans (mul_one σ).symm)) i
  rw [swap_apply_left, Perm.one_apply] at h2; exact h2.symm

private theorem sum_perm_sign_eq_zero_of_swap_left {M : Type*} [AddCommGroup M] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (F : Perm (Fin n) → M)
    (hF : ∀ σ : Perm (Fin n), F (swap i j * σ) = F σ) :
    ∑ σ : Perm (Fin n), Perm.sign σ • F σ = 0 := by
  rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin n)))]
  simp only [Equiv.inv_apply, Perm.sign_inv]
  exact sum_perm_sign_eq_zero_of_swap_right hij (fun σ ↦ F σ⁻¹) fun σ ↦ by
    rw [mul_inv_rev, swap_inv, hF]
end TrailingPerm
section TrailingAntisymmetrize
variable (R A M : Type*) [Semiring R] [AddCommMonoid A] [Module R A]
  [AddCommGroup M] [Module R M] [SMulCommClass R R M]
/-- The `R`-linear endomorphism of `n`-cochains permuting the trailing `n` arguments by `σ`:
`(σ · φ)(a₀, a₁, …, aₙ) = φ(a₀, a_{σ(1)}, …, a_{σ(n)})`. -/
def trailingPermCochain {n : ℕ} (σ : Perm (Fin n)) :
    Module.End R (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) where
  toFun φ := φ.domDomCongr (trailingPerm σ)
  map_add' φ ψ := by ext a; simp
  map_smul' c φ := by ext a; simp

/-- Definitional equation for `trailingPermCochain`. -/
theorem trailingPermCochain_def {n : ℕ} (σ : Perm (Fin n))
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    trailingPermCochain R A M σ φ = φ.domDomCongr (trailingPerm σ) := (rfl)

/-- Evaluation formula for `trailingPermCochain` on an `(n + 1)`-tuple `a`. -/
@[simp, grind =] theorem trailingPermCochain_apply {n : ℕ} (σ : Perm (Fin n))
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) (a : Fin (n + 1) → A) :
    trailingPermCochain R A M σ φ a = φ (a ∘ trailingPerm σ) := (rfl)

/-- The identity permutation acts trivially under `trailingPermCochain`. -/
@[simp] theorem trailingPermCochain_one (n : ℕ) :
    trailingPermCochain R A M (1 : Perm (Fin n)) = 1 := by ext φ a; simp

/-- `trailingPermCochain` preserves permutation multiplication. -/
theorem trailingPermCochain_mul {n : ℕ} (τ σ : Perm (Fin n)) :
    trailingPermCochain R A M (τ * σ) =
      trailingPermCochain R A M τ * trailingPermCochain R A M σ := by
  ext φ a; simp [trailingPerm_mul, Function.comp_def]

variable {A M} in
/-- An `n`-cochain `φ` is trailing-alternating if permuting its trailing `n` slots by any
`σ ∈ Sₙ` scales `φ` by `sign(σ)`. -/
def IsTrailingAlternating {n : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) : Prop :=
  ∀ σ : Perm (Fin n), trailingPermCochain R A M σ φ = Perm.sign σ • φ

variable {R A M} in
/-- Characterization of `IsTrailingAlternating` via the `trailingPermCochain` action of
`Perm (Fin n)`. -/
theorem isTrailingAlternating_iff {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M} : IsTrailingAlternating R φ ↔
      ∀ σ : Perm (Fin n), trailingPermCochain R A M σ φ = Perm.sign σ • φ := Iff.rfl

/-- The trailing antisymmetrization operator `εₙ : Cⁿ(A; M) →ₗ[R] Cⁿ(A; M)` summing
`sign(σ) • (σ · φ)` over all permutations `σ` of the trailing `n` slots. -/
def trailingAntisymmetrize (n : ℕ) :
    Module.End R (MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :=
  ∑ σ : Perm (Fin n), Perm.sign σ • trailingPermCochain R A M σ

/-- Definitional equation for `trailingAntisymmetrize`. -/
theorem trailingAntisymmetrize_def (n : ℕ) : trailingAntisymmetrize R A M n =
    ∑ σ : Perm (Fin n), Perm.sign σ • trailingPermCochain R A M σ := (rfl)

/-- Evaluation formula for `trailingAntisymmetrize` as a signed sum over `Perm (Fin n)`. -/
@[simp, grind =] theorem trailingAntisymmetrize_apply (n : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) (a : Fin (n + 1) → A) :
    trailingAntisymmetrize R A M n φ a =
      ∑ σ : Perm (Fin n), Perm.sign σ • φ (a ∘ trailingPerm σ) := by
  simp [trailingAntisymmetrize_def, LinearMap.sum_apply]
variable {R A M}
/-- Applying a trailing permutation `τ` after `trailingAntisymmetrize` scales by `sign(τ)`. -/
theorem trailingPermCochain_trailingAntisymmetrize {n : ℕ} (τ : Perm (Fin n))
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    trailingPermCochain R A M τ (trailingAntisymmetrize R A M n φ) =
      Perm.sign τ • trailingAntisymmetrize R A M n φ := by
  ext a; simp only [trailingPermCochain_apply, trailingAntisymmetrize_apply, smul_apply]
  rw [← Equiv.sum_comp (Equiv.mulLeft τ) fun ρ ↦ Perm.sign ρ • φ (a ∘ trailingPerm ρ),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.coe_mulLeft, Perm.sign_mul, smul_smul, ← mul_assoc, Int.units_mul_self,
    one_mul, trailingPerm_mul, Perm.coe_mul, Function.comp_assoc]

/-- Applying `trailingAntisymmetrize` to a trailing-permuted cochain `τ · φ` scales by `sign(τ)`. -/
theorem trailingAntisymmetrize_trailingPermCochain {n : ℕ} (τ : Perm (Fin n))
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    trailingAntisymmetrize R A M n (trailingPermCochain R A M τ φ) =
      Perm.sign τ • trailingAntisymmetrize R A M n φ := by
  ext a; simp only [trailingAntisymmetrize_apply, trailingPermCochain_apply, smul_apply]
  rw [← Equiv.sum_comp (Equiv.mulRight τ) fun ρ ↦ Perm.sign ρ • φ (a ∘ trailingPerm ρ),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.coe_mulRight, Perm.sign_mul, mul_comm (Perm.sign σ) (Perm.sign τ), smul_smul,
    ← mul_assoc, Int.units_mul_self, one_mul, trailingPerm_mul, Perm.coe_mul, Function.comp_assoc]

/-- The trailing antisymmetrization of any cochain is trailing-alternating. -/
theorem isTrailingAlternating_trailingAntisymmetrize {n : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    IsTrailingAlternating R (trailingAntisymmetrize R A M n φ) :=
  fun τ ↦ trailingPermCochain_trailingAntisymmetrize τ φ

/-- On a trailing-alternating `n`-cochain `φ`, `trailingAntisymmetrize` acts as `n! • φ`. -/
theorem trailingAntisymmetrize_of_isTrailingAlternating {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M}
    (hφ : IsTrailingAlternating R φ) :
    trailingAntisymmetrize R A M n φ = n ! • φ := by
  rw [trailingAntisymmetrize_def, LinearMap.sum_apply]
  have hterm (σ : Perm (Fin n)) : (Perm.sign σ • trailingPermCochain R A M σ) φ = φ := by
    rw [LinearMap.smul_apply, hφ σ, smul_smul, Int.units_mul_self, one_smul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Iterating `trailingAntisymmetrize` scales by `n!`. -/
theorem trailingAntisymmetrize_trailingAntisymmetrize {n : ℕ}
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    trailingAntisymmetrize R A M n (trailingAntisymmetrize R A M n φ) =
      n ! • trailingAntisymmetrize R A M n φ :=
  trailingAntisymmetrize_of_isTrailingAlternating (isTrailingAlternating_trailingAntisymmetrize φ)

/-- Trailing antisymmetrization preserves normalized Hochschild cochains whenever `A` has a
distinguished unit element `1`. -/
theorem trailingAntisymmetrize_mem_normalizedHochschildCochains [One A] {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M}
    (hφ : φ ∈ normalizedHochschildCochains R A M n) :
    trailingAntisymmetrize R A M n φ ∈ normalizedHochschildCochains R A M n := by
  rw [mem_normalizedHochschildCochains_iff] at hφ ⊢
  intro a i hi ha; obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi; rw [trailingAntisymmetrize_apply]
  exact Finset.sum_eq_zero fun σ _ ↦ by
    rw [hφ (a ∘ trailingPerm σ) (σ.symm j).succ (Fin.succ_ne_zero _) (by simpa using ha), smul_zero]
end TrailingAntisymmetrize

/-! ### KHR coboundary vanishing and Connes `B` compatibility -/
section KHRCommutative
section Coboundary
variable (R A M : Type*) [Semiring R] [NonUnitalCommSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M] [SMulCommClass R R M]
private theorem interior_face_swap {B : Type*} [CommSemigroup B] {n : ℕ} (j : Fin n)
    (σ : Perm (Fin (n + 1))) (a : Fin (n + 2) → B) :
    Fin.contractNth j.succ.castSucc (· * ·) (a ∘ trailingPerm (σ * swap j.castSucc j.succ)) =
      Fin.contractNth j.succ.castSucc (· * ·) (a ∘ trailingPerm σ) := by
  have ha (τ : Perm (Fin (n + 1))) : a ∘ trailingPerm τ = Fin.cons (a 0) (Fin.tail a ∘ τ) := by
    conv_lhs => rw [← Fin.cons_self_tail a]; exact cons_comp_trailingPerm (a 0) (Fin.tail a) τ
  rw [ha, ha, ← Fin.succ_castSucc, Fin.contractNth_succ_cons, Fin.contractNth_succ_cons]
  congr 1; funext k; simp only [Fin.contractNth, Function.comp_apply, Fin.val_castSucc]
  split_ifs with hlt heq
  · have hk1 : k.castSucc ≠ j.castSucc := by simp [Fin.ext_iff]; omega
    have hk2 : k.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne hk1 hk2]
  · obtain rfl : k = j := Fin.ext heq; simp [Perm.mul_apply, mul_comm]
  · have hk1 : k.succ ≠ j.castSucc := by simp [Fin.ext_iff]; omega
    have hk2 : k.succ ≠ j.succ := by simp [Fin.ext_iff]; omega
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne hk1 hk2]

private theorem boundary_face_rotate {B : Type*} [CommSemigroup B] {n : ℕ}
    (σ : Perm (Fin (n + 1))) (a : Fin (n + 2) → B) :
    (Fin.cons ((a ∘ trailingPerm (σ * finRotate (n + 1))) (Fin.last (n + 1)) *
        (a ∘ trailingPerm (σ * finRotate (n + 1))) 0)
      fun k : Fin n ↦ (a ∘ trailingPerm (σ * finRotate (n + 1))) k.castSucc.succ) =
      Fin.contractNth 0 (· * ·) (a ∘ trailingPerm σ) := by
  have ha : a ∘ trailingPerm σ = Fin.cons (a 0) (Fin.tail a ∘ σ) := by
    conv_lhs => rw [← Fin.cons_self_tail a]; exact cons_comp_trailingPerm (a 0) (Fin.tail a) σ
  rw [ha, Fin.contractNth_zero_cons]; funext k; cases k using Fin.cases with
  | zero => simp only [Fin.cons_zero, Function.comp_apply, trailingPerm_zero, ← Fin.succ_last n,
      trailingPerm_succ, Perm.mul_apply, finRotate_last, Fin.tail, mul_comm]
  | succ k => simp only [Fin.cons_succ, Fin.tail, Function.comp_apply, trailingPerm_succ,
      Perm.mul_apply, Fin.finRotate_castSucc]

variable {R A M} in
/-- Over a commutative algebra `A`, `trailingAntisymmetrize` annihilates every Hochschild
coboundary `b ψ`. -/
@[simp] theorem trailingAntisymmetrize_hochschildCoboundary {n : ℕ}
    (ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    trailingAntisymmetrize R A M (n + 1) (hochschildCoboundary R A M n ψ) = 0 := by
  ext a; simp only [trailingAntisymmetrize_apply, hochschildCoboundary_apply_eq_sum_contractNth_add,
    zero_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Fin.sum_univ_succ]
  have hinterior (j : Fin n) : ∑ σ : Perm (Fin (n + 1)), Perm.sign σ • (-1 : ℤ) ^ (j.succ : ℕ) •
      ψ (Fin.contractNth j.succ.castSucc (· * ·) (a ∘ trailingPerm σ)) = 0 :=
    sum_perm_sign_eq_zero_of_swap_right (Fin.castSucc_lt_succ (i := j)).ne _ fun _ ↦ by
      rw [interior_face_swap]
  simp only [hinterior, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_smul,
    Fin.castSucc_zero]
  have hlast : ∑ τ : Perm (Fin (n + 1)), Perm.sign τ • (-1 : ℤ) ^ (n + 1) •
      ψ (Fin.cons ((a ∘ trailingPerm τ) (Fin.last (n + 1)) * (a ∘ trailingPerm τ) 0)
        fun k : Fin n ↦ (a ∘ trailingPerm τ) k.castSucc.succ) =
      -∑ σ : Perm (Fin (n + 1)), Perm.sign σ •
        ψ (Fin.contractNth 0 (· * ·) (a ∘ trailingPerm σ)) := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulRight (finRotate (n + 1)))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.coe_mulRight, boundary_face_rotate, Perm.sign_mul, sign_finRotate (n + 1),
      Nat.add_sub_cancel, Units.smul_def, smul_smul, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, mul_assoc]
    have hpow : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n + 1) = -1 := by
      rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, pow_one, one_mul]
    rw [hpow, mul_neg_one, neg_smul]
  rw [hlast, add_neg_cancel]

/-- Over a commutative algebra `A`, the composite `ε_{n+1} ∘ bₙ` vanishes as a linear map. -/
theorem trailingAntisymmetrize_comp_hochschildCoboundary (n : ℕ) :
    trailingAntisymmetrize R A M (n + 1) ∘ₗ hochschildCoboundary R A M n = 0 :=
  LinearMap.ext trailingAntisymmetrize_hochschildCoboundary
end Coboundary
section CohomologyDescent
variable (R A M : Type*) [CommRing R] [NonUnitalCommSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M] [Module R M]
namespace hochschildCohomology
/-- Over a commutative algebra `A`, `trailingAntisymmetrize` vanishes on Hochschild coboundaries
and therefore descends from Hochschild cocycles to Hochschild cohomology
`HHⁿ(A, Hom_R(A, M)) →ₗ[R] Cⁿ(A; M)`. -/
noncomputable def trailingAntisymmetrize (n : ℕ) :
    TauCeti.hochschildCohomology R A M n →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  TauCeti.hochschildCohomology.desc n
    (DerivationTuple.trailingAntisymmetrize R A M n ∘ₗ (hochschildCocycles R A M n).subtype)
    fun φ hφ ↦ by
      cases n with
      | zero => rw [hochschildCoboundaries_zero, Submodule.mem_bot] at hφ; simp [hφ]
      | succ m => obtain ⟨ψ, hψ⟩ := mem_hochschildCoboundaries_succ_iff.1 hφ; simp [← hψ]

/-- Evaluating `hochschildCohomology.trailingAntisymmetrize` on `mk R A M n φ` recovers
`DerivationTuple.trailingAntisymmetrize R A M n φ`. -/
@[simp] theorem trailingAntisymmetrize_mk {n : ℕ} (φ : hochschildCocycles R A M n) :
    trailingAntisymmetrize R A M n (TauCeti.hochschildCohomology.mk R A M n φ) =
      DerivationTuple.trailingAntisymmetrize R A M n φ :=
  TauCeti.hochschildCohomology.desc_mk _ _ _ φ
end hochschildCohomology
end CohomologyDescent
section ConnesB
private def connesBPerm {n : ℕ} : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) where
  toFun p := trailingPerm p.2 * (finRotate (n + 1) ^ (p.1 : ℕ)).symm
  invFun π := (π.symm 0, (Perm.decomposeFin (π * finRotate (n + 1) ^ (π.symm 0 : ℕ))).2)
  left_inv := by
    rintro ⟨k, σ⟩; dsimp only
    have hinv0 : (trailingPerm σ * (finRotate (n + 1) ^ (k : ℕ)).symm).symm 0 = k := by
      apply (trailingPerm σ * (finRotate (n + 1) ^ (k : ℕ)).symm).injective
      rw [Equiv.apply_symm_apply, Perm.mul_apply]
      have hk : (finRotate (n + 1) ^ (k : ℕ)).symm k = 0 :=
        (finRotate (n + 1) ^ (k : ℕ)).injective (by
          rw [Equiv.apply_symm_apply]; ext; simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt k.isLt])
      rw [hk, trailingPerm_zero]
    ext1
    · exact hinv0
    · dsimp only; rw [hinv0]
      have hmul : trailingPerm σ * (finRotate (n + 1) ^ (k : ℕ)).symm *
          finRotate (n + 1) ^ (k : ℕ) = trailingPerm σ := by ext x; simp [Perm.mul_apply]
      rw [hmul, trailingPerm_def, Equiv.apply_symm_apply]
  right_inv π := by
    dsimp only; set k := π.symm 0; set ρ : Perm (Fin (n + 1)) := π * finRotate (n + 1) ^ (k : ℕ)
    have hρ0 : ρ 0 = 0 := by
      have hk : (finRotate (n + 1) ^ (k : ℕ)) 0 = k := by
        ext; simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt k.isLt]
      rw [Perm.mul_apply, hk]; exact Equiv.apply_symm_apply π 0
    have hfst : (Perm.decomposeFin ρ).1 = 0 := by
      have := Perm.decomposeFin_symm_apply_zero (Perm.decomposeFin ρ).1 (Perm.decomposeFin ρ).2
      rwa [Prod.eta, Equiv.symm_apply_apply, hρ0, eq_comm] at this
    have hdec : trailingPerm (Perm.decomposeFin ρ).2 = ρ := by
      rw [trailingPerm_def, ← hfst, Prod.eta, Equiv.symm_apply_apply]
    rw [hdec]; ext x; simp [ρ, Perm.mul_apply]

private theorem sign_connesBPerm {n : ℕ} (k : Fin (n + 1)) (σ : Perm (Fin n)) :
    (Perm.sign (connesBPerm (k, σ)) : ℤ) = (-1 : ℤ) ^ (n * (k : ℕ)) * (Perm.sign σ : ℤ) := by
  have hsymm : ((finRotate (n + 1) ^ (k : ℕ)).symm : Perm (Fin (n + 1))) =
      (finRotate (n + 1) ^ (k : ℕ))⁻¹ := rfl
  rw [connesBPerm, Equiv.coe_fn_mk, hsymm, Perm.sign_mul, Perm.sign_inv, map_pow,
    sign_finRotate, Nat.add_sub_cancel, sign_trailingPerm, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_mul,
    mul_comm]

private theorem cons_comp_trailingPerm_connesBPerm {A : Type*} [One A] {n : ℕ}
    (a : Fin (n + 1) → A) (k : Fin (n + 1)) (σ : Perm (Fin n)) :
    Fin.cons 1 ((a ∘ trailingPerm σ) ∘ (finRotate (n + 1) ^ (k : ℕ)).symm) =
      Fin.cons 1 a ∘ trailingPerm (connesBPerm (k, σ)) := by
  funext i; cases i using Fin.cases <;> simp [connesBPerm, Perm.mul_apply]

/-- On normalized `(n + 1)`-cochains, `trailingAntisymmetrize` intertwines Connes' operator `B`
with unit insertion `barContraction`: `εₙ(B φ) = s(ε_{n+1} φ)`. -/
theorem trailingAntisymmetrize_connesB_of_mem_normalizedHochschildCochains
    {R A M : Type*} [Semiring R] [AddCommMonoid A] [One A] [Module R A]
    [AddCommGroup M] [Module R M] [SMulCommClass R R M] {n : ℕ}
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) M}
    (hφ : φ ∈ normalizedHochschildCochains R A M (n + 1)) :
    trailingAntisymmetrize R A M n (connesB R A M n φ) =
      barContraction R A M n (trailingAntisymmetrize R A M (n + 1) φ) := by
  ext a; rw [trailingAntisymmetrize_apply, barContraction_apply, trailingAntisymmetrize_apply]
  simp only [connesB_apply_of_mem_normalizedHochschildCochains hφ, Finset.smul_sum,
    ← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Fintype.sum_prod_type',
    ← Equiv.sum_comp connesBPerm fun π ↦ Perm.sign π • φ (Fin.cons 1 a ∘ trailingPerm π)]
  refine Finset.sum_congr rfl fun ⟨k, σ⟩ _ ↦ ?_
  dsimp only; rw [cons_comp_trailingPerm_connesBPerm a k σ, Units.smul_def, Units.smul_def,
    sign_connesBPerm k σ, smul_smul, mul_comm]
end ConnesB
end KHRCommutative

/-! ### Higher noncommutative trace-derivation tuple cochains and cocycles -/
section TupleProd
variable {A : Type*} [NonUnitalRing A]
private def tupleProd : ∀ {m : ℕ}, A → (Fin m → A) → A :=
  fun {m} x u ↦ Fin.foldl m (fun acc i ↦ acc * u i) x

private theorem tupleProd_succ {m : ℕ} (x : A) (u : Fin (m + 1) → A) :
    tupleProd x u = tupleProd (x * u 0) (Fin.tail u) := Fin.foldl_succ _ _

private theorem tupleProd_succ_last {m : ℕ} (x : A) (u : Fin (m + 1) → A) :
    tupleProd x u = tupleProd x (Fin.init u) * u (Fin.last m) := Fin.foldl_succ_last _ _

private theorem zero_tupleProd : ∀ {m : ℕ} (u : Fin m → A), tupleProd 0 u = 0
  | 0, _ => rfl | _ + 1, _ => by rw [tupleProd_succ, zero_mul, zero_tupleProd]

private theorem tupleProd_eq_zero_of_eq_zero {m : ℕ} (x : A) (u : Fin m → A) {i : Fin m}
    (hi : u i = 0) : tupleProd x u = 0 := by
  induction m generalizing x with
  | zero => exact Fin.elim0 i
  | succ m ih => cases i using Fin.cases with
    | zero => rw [tupleProd_succ, hi, mul_zero, zero_tupleProd]
    | succ i => rw [tupleProd_succ]; exact ih _ (Fin.tail u) hi

private theorem mul_tupleProd {m : ℕ} (w x : A) (u : Fin m → A) :
    w * tupleProd x u = tupleProd (w * x) u := by
  induction m generalizing x with
  | zero => rfl | succ m ih => rw [tupleProd_succ, tupleProd_succ, ih, mul_assoc]

private theorem tupleProd_add_left {m : ℕ} (x y : A) (u : Fin m → A) :
    tupleProd (x + y) u = tupleProd x u + tupleProd y u := by
  induction m generalizing x y with
  | zero => rfl | succ m ih => rw [tupleProd_succ, tupleProd_succ, tupleProd_succ, add_mul, ih]

private theorem tupleProd_update_add {m : ℕ} (x : A) (u : Fin m → A) (i : Fin m) (y z : A) :
    tupleProd x (Function.update u i (y + z)) =
      tupleProd x (Function.update u i y) + tupleProd x (Function.update u i z) := by
  induction m generalizing x with
  | zero => exact Fin.elim0 i
  | succ m ih => cases i using Fin.cases <;>
    simp [tupleProd_succ, Function.update_of_ne (Fin.succ_ne_zero _).symm, mul_add,
      tupleProd_add_left, ih]

private theorem tupleProd_smul_left {R : Type*} [Semiring R] [Module R A]
    [IsScalarTower R A A] {m : ℕ} (c : R) (x : A) (u : Fin m → A) :
    tupleProd (c • x) u = c • tupleProd x u := by
  induction m generalizing x with
  | zero => rfl | succ m ih => rw [tupleProd_succ, tupleProd_succ, smul_mul_assoc, ih]

private theorem tupleProd_update_smul {R : Type*} [Semiring R] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {m : ℕ}
    (x : A) (u : Fin m → A) (i : Fin m) (c : R) (y : A) :
    tupleProd x (Function.update u i (c • y)) = c • tupleProd x (Function.update u i y) := by
  induction m generalizing x with
  | zero => exact Fin.elim0 i
  | succ m ih => cases i using Fin.cases <;>
    simp [tupleProd_succ, Function.update_of_ne (Fin.succ_ne_zero _).symm, mul_smul_comm,
      tupleProd_smul_left, ih]

private theorem tupleProd_contractNth_castSucc {m : ℕ} (x : A) (w : Fin (m + 1) → A) (j : Fin m) :
    tupleProd x (Fin.contractNth j.castSucc (· * ·) w) = tupleProd x w := by
  induction m generalizing x with
  | zero => exact Fin.elim0 j
  | succ m ih => cases j using Fin.cases with
    | zero =>
      conv_rhs => rw [← Fin.cons_self_tail w, tupleProd_succ, tupleProd_succ]
      rw [← Fin.cons_self_tail w, Fin.castSucc_zero, Fin.contractNth_zero_cons, tupleProd_succ]
      simp [mul_assoc]
    | succ j =>
      conv_rhs => rw [← Fin.cons_self_tail w]
      rw [← Fin.cons_self_tail w, Fin.castSucc_succ, Fin.contractNth_succ_cons, tupleProd_succ,
        tupleProd_succ]
      exact ih (x * w 0) (Fin.tail w) j

private theorem leibniz_tupleProd {R : Type*} [CommRing R] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {m : ℕ}
    (D : derivationLieAlgebra R A) (x : A) (u : Fin m → A) :
    (D : Module.End R A) (tupleProd x u) = tupleProd ((D : Module.End R A) x) u +
      ∑ k : Fin m, tupleProd x (Function.update u k ((D : Module.End R A) (u k))) := by
  induction m generalizing x with
  | zero => simp [tupleProd]
  | succ m ih =>
    rw [tupleProd_succ, ih, derivationLieAlgebra.leibniz, tupleProd_add_left, Fin.sum_univ_succ]
    simp only [tupleProd_succ, Function.update_self, Fin.tail_update_zero,
      Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.tail_update_succ, Fin.tail]; abel

private theorem map_tupleProd {R B : Type*} [Semiring R] [Module R A]
    [NonUnitalRing B] [Module R B] (f : B →ₙₐ[R] A) {m : ℕ} (x : B) (u : Fin m → B) :
    f (tupleProd x u) = tupleProd (f x) (f ∘ u) := by
  induction m generalizing x with
  | zero => rfl | succ m ih => rw [tupleProd_succ, tupleProd_succ, ih, map_mul]; rfl
end TupleProd
private theorem foldl_mul_eq_ofFn {A : Type*} [Mul A] : ∀ {m : ℕ} (x : A) (v : Fin m → A),
    Fin.foldl m (fun acc k ↦ acc * v k) x = (List.ofFn v).foldl (· * ·) x
  | 0, _, _ => rfl
  | _ + 1, x, v => by
    rw [Fin.foldl_succ, List.ofFn_succ, List.foldl_cons]
    exact foldl_mul_eq_ofFn (x * v 0) fun k ↦ v k.succ

private theorem tupleProd_comp_perm {A : Type*} [NonUnitalCommRing A] {m : ℕ} (x : A)
    (u : Fin m → A) (σ : Perm (Fin m)) : tupleProd x (u ∘ σ) = tupleProd x u := by
  dsimp only [tupleProd]; rw [foldl_mul_eq_ofFn, foldl_mul_eq_ofFn]
  have hperm : List.Perm (List.ofFn (u ∘ σ)) (List.ofFn u) := by
    rw [← List.map_ofFn, show List.ofFn u = (List.ofFn id).map u by rw [List.map_ofFn]; rfl]
    refine List.Perm.map u ((List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr σ.injective)
      (List.nodup_ofFn.mpr Function.injective_id)).mpr fun i ↦ ?_)
    rw [List.mem_ofFn, List.mem_ofFn]
    exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ ⟨σ.symm i, σ.apply_symm_apply i⟩⟩
  exact hperm.foldl_eq' (fun a _ b _ z ↦ by rw [mul_assoc, mul_comm a b, ← mul_assoc]) x
section DerivationTuple
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
section NonUnital
variable {A : Type*} [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
private theorem map_update_deriv_succ {n : ℕ} (δ : Fin n → derivationLieAlgebra R A)
    (a : Fin (n + 1) → A) (j : Fin n) (z : A) :
    (fun k : Fin n ↦ (δ k : Module.End R A) (Function.update a j.succ z k.succ)) =
      Function.update (fun k : Fin n ↦ (δ k : Module.End R A) (a k.succ)) j
        ((δ j : Module.End R A) z) := by
  funext k; by_cases hkj : k = j
  · subst hkj; simp
  · simp [Function.update_of_ne (Fin.succ_inj.ne.mpr hkj), Function.update_of_ne hkj]

/-- The ordered multilinear trace-derivation `n`-cochain
`(a₀, a₁, …, aₙ) ↦ τ(a₀ δ₁(a₁) ⋯ δₙ(aₙ))` on a possibly nonunital associative `R`-algebra `A`. -/
def orderedTraceDerivationCochain {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  MultilinearMap.mk'
    (fun a ↦ τ (Fin.foldl n (fun acc i ↦ acc * (δ i : Module.End R A) (a i.succ)) (a 0)))
    (fun a i x y ↦ by
      change τ (tupleProd (Function.update a i (x + y) 0) _) =
        τ (tupleProd (Function.update a i x 0) _) + τ (tupleProd (Function.update a i y 0) _)
      cases i using Fin.cases with
      | zero => simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
          tupleProd_add_left, map_add]
      | succ j => simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm,
          map_update_deriv_succ, tupleProd_update_add, map_add])
    (fun a i c x ↦ by
      change τ (tupleProd (Function.update a i (c • x) 0) _) =
        c • τ (tupleProd (Function.update a i x 0) _)
      cases i using Fin.cases with
      | zero => simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
          tupleProd_smul_left, map_smul]
      | succ j => simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm,
          map_update_deriv_succ, tupleProd_update_smul, map_smul])

/-- Underlying function of `orderedTraceDerivationCochain`. -/
theorem orderedTraceDerivationCochain_def {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) :
    (orderedTraceDerivationCochain τ δ : (Fin (n + 1) → A) → M) =
      fun a ↦ τ (Fin.foldl n (fun acc i ↦ acc * (δ i : Module.End R A) (a i.succ)) (a 0)) := (rfl)

/-- Evaluation formula for `orderedTraceDerivationCochain` on an `(n + 1)`-tuple `a`. -/
@[simp, grind =] theorem orderedTraceDerivationCochain_apply {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) (a : Fin (n + 1) → A) :
    orderedTraceDerivationCochain τ δ a =
      τ (Fin.foldl n (fun acc i ↦ acc * (δ i : Module.End R A) (a i.succ)) (a 0)) := (rfl)

/-- The antisymmetrized multilinear trace-derivation `n`-cochain
`φ_{τ, δ}(a₀, a₁, …, aₙ) = ∑_{σ ∈ Sₙ} sign(σ) • τ(a₀ δ_{σ(1)}(a₁) ⋯ δ_{σ(n)}(aₙ))`. -/
def traceDerivationTupleCochain {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  ∑ σ : Perm (Fin n), Perm.sign σ • orderedTraceDerivationCochain τ (δ ∘ σ)

/-- Definitional equation for `traceDerivationTupleCochain`. -/
theorem traceDerivationTupleCochain_def {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) : traceDerivationTupleCochain τ δ =
      ∑ σ : Perm (Fin n), Perm.sign σ • orderedTraceDerivationCochain τ (δ ∘ σ) := (rfl)

/-- Evaluation formula for `traceDerivationTupleCochain` as a signed sum over `Perm (Fin n)`. -/
@[simp, grind =] theorem traceDerivationTupleCochain_apply {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) (a : Fin (n + 1) → A) :
    traceDerivationTupleCochain τ δ a = ∑ σ : Perm (Fin n), Perm.sign σ •
      τ (Fin.foldl n (fun acc i ↦ acc * (δ (σ i) : Module.End R A) (a i.succ)) (a 0)) := by
  simp [traceDerivationTupleCochain_def]

/-- Permuting the derivation tuple `δ` by `π ∈ Sₙ` scales `traceDerivationTupleCochain τ δ` by
`sign(π)`. -/
theorem traceDerivationTupleCochain_comp_perm {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) (π : Perm (Fin n)) :
    traceDerivationTupleCochain τ (δ ∘ π) = Perm.sign π • traceDerivationTupleCochain τ δ := by
  rw [traceDerivationTupleCochain_def, traceDerivationTupleCochain_def,
    ← Equiv.sum_comp (Equiv.mulLeft π) fun ρ ↦
      Perm.sign ρ • orderedTraceDerivationCochain τ (δ ∘ ρ), Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.coe_mulLeft, Perm.sign_mul, smul_smul, ← mul_assoc, Int.units_mul_self,
    one_mul, Perm.coe_mul, Function.comp_assoc]

/-- `traceDerivationTupleCochain τ δ` vanishes whenever two entries of `δ` at distinct indices
coincide (without any characteristic assumption on `R`). -/
theorem traceDerivationTupleCochain_eq_zero_of_eq {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) {i j : Fin n} (hij : i ≠ j) (hδ : δ i = δ j) :
    traceDerivationTupleCochain τ δ = 0 := by
  rw [traceDerivationTupleCochain_def]
  refine sum_perm_sign_eq_zero_of_swap_left hij _ fun σ ↦ ?_
  congr 1; funext k; simp only [Function.comp_apply, Perm.mul_apply]
  by_cases h1 : σ k = i
  · rw [h1, swap_apply_left, hδ]
  · by_cases h2 : σ k = j
    · rw [h2, swap_apply_right, hδ]
    · rw [swap_apply_of_ne_of_ne h1 h2]

/-- For any trace `τ`, the ordered trace-derivation cochain `orderedTraceDerivationCochain τ δ`
is a Hochschild cocycle. -/
theorem hochschildCoboundary_orderedTraceDerivationCochain {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    hochschildCoboundary R A M n (orderedTraceDerivationCochain τ δ) = 0 := by
  ext a; rw [hochschildCoboundary_apply_eq_sum_contractNth_add, zero_apply]
  let φ : (Fin (n + 1) → A) → M :=
    fun b ↦ τ (tupleProd (b 0) fun i ↦ (δ i : Module.End R A) (b i.succ))
  change ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • φ (Fin.contractNth j.castSucc (· * ·) a) +
    (-1 : ℤ) ^ (n + 1) • φ (Fin.cons (a (Fin.last (n + 1)) * a 0) fun k ↦ a k.castSucc.succ) = 0
  set w : Fin (n + 1) → Fin (n + 1) → A := fun k ↦ Fin.insertNth (α := fun _ ↦ A) k (a k.succ)
    fun i ↦ (δ i : Module.End R A) (a (k.succ.succAbove i.succ))
  set g : Fin (n + 1) → M := fun k ↦ (-1 : ℤ) ^ (k : ℕ) • τ (tupleProd (a 0) (w k)) with hg
  have hface0 : φ (Fin.contractNth 0 (· * ·) a) = g 0 := by
    simp only [φ, hg, w, Fin.val_zero, pow_zero, one_smul, Fin.insertNth_zero]
    rw [tupleProd_succ, Fin.cons_zero, Fin.tail_cons]
    exact congrArg τ (congrArg₂ tupleProd (by simp [Fin.contractNth])
      (funext fun i ↦ by simp [Fin.contractNth]))
  have hsnoc : w (Fin.last n) = Fin.snoc
      (fun i : Fin n ↦ (δ i : Module.End R A) (a i.castSucc.succ)) (a (Fin.last (n + 1))) := by
    funext i; induction i using Fin.lastCases with
    | last => simp [w]
    | cast i =>
      have h1 : i.castSucc = (Fin.last n).succAbove i := (congrFun Fin.succAbove_last i).symm
      rw [Fin.snoc_castSucc]; dsimp only [w]; rw [h1, Fin.insertNth_apply_succAbove, ← h1,
        Fin.succ_last, congrFun Fin.succAbove_last i.succ, Fin.succ_castSucc]
  have hfacelast : (-1 : ℤ) ^ (n + 1) •
      φ (Fin.cons (a (Fin.last (n + 1)) * a 0) fun k ↦ a k.castSucc.succ) = -g (Fin.last n) := by
    simp only [φ, hg, hsnoc, Fin.val_last, pow_succ (-1 : ℤ) n, mul_neg_one, neg_smul, neg_inj,
      Fin.cons_zero, Fin.cons_succ]
    congr 1; rw [← mul_tupleProd, hτ (a (Fin.last (n + 1))), tupleProd_succ_last, Fin.init_snoc,
      Fin.snoc_last]
  have hface_succ (j : Fin n) :
      (-1 : ℤ) ^ (j.succ : ℕ) • φ (Fin.contractNth j.succ.castSucc (· * ·) a) =
        g j.succ - g j.castSucc := by
    have h0 : Fin.contractNth j.succ.castSucc (· * ·) a 0 = a 0 := by simp [Fin.contractNth]
    let u₁ : Fin n → A := fun i ↦ (δ i : Module.End R A) (a (j.succ.succ.succAbove i.succ))
    have htail : (fun i : Fin n ↦ (δ i : Module.End R A)
        (Fin.contractNth j.succ.castSucc (· * ·) a i.succ)) =
      Function.update u₁ j ((δ j : Module.End R A) (a j.succ.castSucc * a j.succ.succ)) := by
      funext i; rcases lt_trichotomy i j with hij | rfl | hij
      · have hlt : (i.succ : ℕ) < (j.succ.castSucc : ℕ) := by simp; omega
        have hlt' : i.succ.castSucc < j.succ.succ := by
          rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [Function.update_of_ne hij.ne, Fin.contractNth_apply_of_lt _ _ _ _ hlt]
        dsimp only [u₁]; rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
      · rw [Function.update_self, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
      · have hgt : (j.succ.castSucc : ℕ) < (i.succ : ℕ) := by simp; omega
        have hle' : j.succ.succ ≤ i.succ.castSucc := by
          rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [Function.update_of_ne hij.ne', Fin.contractNth_apply_of_gt _ _ _ _ hgt]
        dsimp only [u₁]; rw [Fin.succAbove_of_le_castSucc _ _ hle']
    have hc1 : Fin.contractNth j.castSucc (· * ·) (w j.succ) =
        Function.update u₁ j ((δ j : Module.End R A) (a j.succ.castSucc) * a j.succ.succ) := by
      cases n with
      | zero => exact Fin.elim0 j
      | succ m =>
        rw [Fin.contractNth_castSucc_eq_update_removeNth_succ]
        simp only [w, Fin.removeNth_insertNth, Fin.insertNth_succ_apply_castSucc,
          Fin.insertNth_apply_same, Fin.succAbove_succ_self]; rfl
    have hc2 : Fin.contractNth j.castSucc (· * ·) (w j.castSucc) =
        Function.update u₁ j (a j.succ.castSucc * (δ j : Module.End R A) (a j.succ.succ)) := by
      cases n with
      | zero => exact Fin.elim0 j
      | succ m =>
        rw [Fin.contractNth_castSucc_eq_update_removeNth_succ]
        simp only [w, Fin.insertNth_apply_same, Fin.insertNth_castSucc_apply_succ,
          Fin.succ_castSucc]
        funext i; by_cases hij : i = j
        · subst hij; simp [Fin.succAbove_castSucc_self]
        · rw [Function.update_of_ne hij, Function.update_of_ne hij, Fin.removeNth_apply]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have h1 : i.castSucc < j.succ :=
              Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
            have h2 : i.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
            have h3 : i.succ.castSucc < j.succ.castSucc :=
              Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
            have h4 : i.succ.castSucc < j.succ.succ :=
              Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
            rw [Fin.succAbove_of_castSucc_lt _ _ h1, ← Fin.succAbove_of_castSucc_lt _ _ h2,
              Fin.insertNth_apply_succAbove]; dsimp only [u₁]
            rw [Fin.succAbove_of_castSucc_lt _ _ h3, Fin.succAbove_of_castSucc_lt _ _ h4]
          · have h1 : j.succ ≤ i.castSucc :=
              Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
            have h2 : j.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr hgt.le
            have h3 : j.succ.castSucc ≤ i.succ.castSucc :=
              Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
            have h4 : j.succ.succ ≤ i.succ.castSucc :=
              Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
            rw [Fin.succAbove_of_le_castSucc _ _ h1, ← Fin.succAbove_of_le_castSucc _ _ h2,
              Fin.insertNth_apply_succAbove]; dsimp only [u₁]
            rw [Fin.succAbove_of_le_castSucc _ _ h3, Fin.succAbove_of_le_castSucc _ _ h4]
    dsimp only [φ]
    rw [h0, htail, derivationLieAlgebra.leibniz, tupleProd_update_add, map_add, ← hc1, ← hc2,
      tupleProd_contractNth_castSucc, tupleProd_contractNth_castSucc]
    simp only [hg, Fin.val_succ, Fin.val_castSucc, pow_succ (-1 : ℤ) (j : ℕ), mul_neg_one,
      neg_smul, smul_add]; abel
  rw [Fin.sum_univ_succ, Fin.castSucc_zero, Fin.val_zero, pow_zero, one_smul, hface0,
    Finset.sum_congr rfl fun j _ ↦ hface_succ j, Finset.sum_sub_distrib, hfacelast]
  have hsum := Fin.sum_univ_succ g; rw [Fin.sum_univ_castSucc] at hsum
  linear_combination (norm := abel) -hsum

/-- For any trace `τ`, the antisymmetrized trace-derivation cochain
`traceDerivationTupleCochain τ δ` is a Hochschild cocycle. -/
theorem hochschildCoboundary_traceDerivationTupleCochain {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    hochschildCoboundary R A M n (traceDerivationTupleCochain τ δ) = 0 := by
  rw [traceDerivationTupleCochain_def, map_sum]
  exact Finset.sum_eq_zero fun σ _ ↦ by
    rw [Units.smul_def, map_zsmul, hochschildCoboundary_orderedTraceDerivationCochain τ (δ ∘ σ) hτ,
      smul_zero]

/-- When `τ` is a trace invariant under each derivation `δᵢ` (`τ ∘ δᵢ = 0`) and the derivations
`δᵢ` pairwise commute, `traceDerivationTupleCochain τ δ` is a cyclic `n`-cochain. -/
theorem traceDerivationTupleCochain_mem_cyclicCochains {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hδ : ∀ i x, τ ((δ i : Module.End R A) x) = 0)
    (hcomm : ∀ i j, Commute (δ i : Module.End R A) (δ j : Module.End R A)) :
    traceDerivationTupleCochain τ δ ∈ cyclicCochains R A M n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [mem_cyclicCochains_iff]; intro a; simp only [traceDerivationTupleCochain_apply]
    let u (σ : Perm (Fin (m + 1))) (b : Fin (m + 2) → A) : Fin (m + 1) → A :=
      fun i ↦ (δ (σ i) : Module.End R A) (b i.succ)
    change (∑ σ : Perm (Fin (m + 1)), Perm.sign σ •
        τ (tupleProd ((a ∘ (finRotate (m + 2)).symm) 0) (u σ (a ∘ (finRotate (m + 2)).symm)))) =
      (-1 : ℤ) ^ (m + 1) • ∑ σ : Perm (Fin (m + 1)), Perm.sign σ • τ (tupleProd (a 0) (u σ a))
    have hexp (σ : Perm (Fin (m + 1))) : τ (tupleProd (a 0) (u σ a)) +
        τ (tupleProd (a (Fin.last (m + 1)) * (δ (σ (Fin.last m)) : Module.End R A) (a 0))
          (Fin.init (u σ a))) +
        ∑ k : Fin m, τ (tupleProd (a (Fin.last (m + 1)) * a 0)
          (Function.update (Fin.init (u σ a)) k
            ((δ (σ (Fin.last m)) : Module.End R A) ((Fin.init (u σ a)) k)))) = 0 := by
      have h := hδ (σ (Fin.last m)) (tupleProd (a (Fin.last (m + 1)) * a 0) (Fin.init (u σ a)))
      rw [leibniz_tupleProd, derivationLieAlgebra.leibniz, tupleProd_add_left, map_add, map_add,
        map_sum] at h
      have hfirst : τ (tupleProd
          ((δ (σ (Fin.last m)) : Module.End R A) (a (Fin.last (m + 1))) * a 0)
          (Fin.init (u σ a))) = τ (tupleProd (a 0) (u σ a)) := by
        rw [← mul_tupleProd, hτ, tupleProd_succ_last]; rfl
      rwa [hfirst] at h
    have hsum0 : ∑ σ : Perm (Fin (m + 1)), Perm.sign σ • (τ (tupleProd (a 0) (u σ a)) +
        τ (tupleProd (a (Fin.last (m + 1)) * (δ (σ (Fin.last m)) : Module.End R A) (a 0))
          (Fin.init (u σ a))) +
        ∑ k : Fin m, τ (tupleProd (a (Fin.last (m + 1)) * a 0)
          (Function.update (Fin.init (u σ a)) k
            ((δ (σ (Fin.last m)) : Module.End R A) ((Fin.init (u σ a)) k))))) = 0 := by simp [hexp]
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum] at hsum0
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at hsum0
    have hkill (k : Fin m) : ∑ σ : Perm (Fin (m + 1)), Perm.sign σ •
        τ (tupleProd (a (Fin.last (m + 1)) * a 0) (Function.update (Fin.init (u σ a)) k
          ((δ (σ (Fin.last m)) : Module.End R A) ((Fin.init (u σ a)) k)))) = 0 := by
      refine sum_perm_sign_eq_zero_of_swap_right (Fin.castSucc_lt_last k).ne _ fun σ ↦ ?_
      congr 2; funext j; by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self, Fin.init, u, Perm.mul_apply, swap_apply_left,
          swap_apply_right]
        exact LinearMap.congr_fun (hcomm (σ j.castSucc) (σ (Fin.last m))).eq _
      · rw [Function.update_of_ne hjk, Function.update_of_ne hjk]
        simp only [Fin.init, u, Perm.mul_apply,
          swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hjk) (Fin.castSucc_lt_last j).ne]
    simp only [hkill, Finset.sum_const_zero, add_zero] at hsum0
    have hrot_sum : ∑ σ : Perm (Fin (m + 1)), Perm.sign σ •
        τ (tupleProd (a (Fin.last (m + 1)) * (δ (σ (Fin.last m)) : Module.End R A) (a 0))
           (Fin.init (u σ a))) =
      (-1 : ℤ) ^ m • ∑ ρ : Perm (Fin (m + 1)), Perm.sign ρ •
        τ (tupleProd ((a ∘ (finRotate (m + 2)).symm) 0)
          (u ρ (a ∘ (finRotate (m + 2)).symm))) := by
      rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulRight (finRotate (m + 1)))]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp only [Equiv.coe_mulRight, Perm.sign_mul, sign_finRotate (m + 1), Nat.add_sub_cancel]
      rw [Units.smul_def, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        mul_comm, mul_smul, ← Units.smul_def]
      congr 2; rw [tupleProd_succ]
      have hr0 : (a ∘ (finRotate (m + 2)).symm) 0 = a (Fin.last (m + 1)) := by
        rw [Function.comp_apply, Fin.finRotate_symm_zero]
      have hu0 : u ρ (a ∘ (finRotate (m + 2)).symm) 0 =
          (δ ((ρ * finRotate (m + 1)) (Fin.last m)) : Module.End R A) (a 0) := by
        simp only [u, Perm.mul_apply, finRotate_last, Function.comp_apply,
          Fin.finRotate_symm_succ, Fin.castSucc_zero]
      have hutail : Fin.tail (u ρ (a ∘ (finRotate (m + 2)).symm)) =
          Fin.init (u (ρ * finRotate (m + 1)) a) := by
        funext k; simp only [Fin.tail, Fin.init, u, Perm.mul_apply, Fin.finRotate_castSucc,
          Function.comp_apply, Fin.finRotate_symm_succ, Fin.succ_castSucc]
      rw [hr0, hu0, hutail]
    rw [hrot_sum] at hsum0
    have h2 := congrArg (fun z : M ↦ (-1 : ℤ) ^ m • z) (eq_neg_of_add_eq_zero_right hsum0)
    simp only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
      smul_neg] at h2
    rw [h2, pow_succ (-1 : ℤ) m, mul_neg_one, neg_smul]

/-- The bundled cyclic `n`-cocycle `φ_{τ, δ} ∈ Z_λⁿ(A; M)` associated to an invariant trace `τ`
and an `n`-tuple of pairwise commuting derivations `δ`. -/
def traceDerivationTupleCocycle {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hδ : ∀ i x, τ ((δ i : Module.End R A) x) = 0)
    (hcomm : ∀ i j, Commute (δ i : Module.End R A) (δ j : Module.End R A)) :
    cyclicCocycles R A M n :=
  ⟨⟨traceDerivationTupleCochain τ δ,
      traceDerivationTupleCochain_mem_cyclicCochains τ δ hτ hδ hcomm⟩,
    (mem_cyclicCocycles_iff R A M).2 (hochschildCoboundary_traceDerivationTupleCochain τ δ hτ)⟩

/-- The underlying multilinear cochain of `traceDerivationTupleCocycle` is
`traceDerivationTupleCochain`. -/
@[simp] theorem coe_traceDerivationTupleCocycle {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hδ : ∀ i x, τ ((δ i : Module.End R A) x) = 0)
    (hcomm : ∀ i j, Commute (δ i : Module.End R A) (δ j : Module.End R A)) :
    ((traceDerivationTupleCocycle τ δ hτ hδ hcomm : cyclicCochains R A M n) :
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) =
        traceDerivationTupleCochain τ δ := (rfl)

/-- In degree `0`, `traceDerivationTupleCochain τ δ` evaluates as `a₀ ↦ τ(a₀)`. -/
theorem traceDerivationTupleCochain_zero_apply (τ : A →ₗ[R] M)
    (δ : Fin 0 → derivationLieAlgebra R A) (a : Fin 1 → A) :
    traceDerivationTupleCochain τ δ a = τ (a 0) := by simp

/-- In degree `1`, `traceDerivationTupleCochain τ δ` recovers `traceDerivationCochain τ (δ 0)`. -/
theorem traceDerivationTupleCochain_one (τ : A →ₗ[R] M)
    (δ : Fin 1 → derivationLieAlgebra R A) :
    traceDerivationTupleCochain τ δ = traceDerivationCochain τ (δ 0) := by
  ext a; have huniv : (Finset.univ : Finset (Perm (Fin 1))) = {1} := by decide
  rw [traceDerivationTupleCochain_apply, huniv, Finset.sum_singleton, Perm.sign_one, one_smul,
    Fin.foldl_succ, Fin.foldl_zero, Perm.one_apply, Fin.succ_zero_eq_one,
    traceDerivationCochain_apply]

/-- In degree `2`, `traceDerivationTupleCochain τ δ` recovers
`traceDerivationPairCochain τ (δ 0) (δ 1)`. -/
theorem traceDerivationTupleCochain_two (τ : A →ₗ[R] M)
    (δ : Fin 2 → derivationLieAlgebra R A) :
    traceDerivationTupleCochain τ δ = traceDerivationPairCochain τ (δ 0) (δ 1) := by
  ext a
  rw [traceDerivationTupleCochain_apply, Perm.univ_fin_two, Finset.sum_pair (by decide),
    Perm.sign_one, one_smul, Perm.sign_swap (by decide), Units.neg_smul, one_smul,
    traceDerivationPairCochain_apply]
  simp only [Fin.foldl_succ, Fin.foldl_zero, Perm.one_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, swap_apply_left, swap_apply_right, mul_sub, map_sub, mul_assoc]; abel

/-- Pulling back `orderedTraceDerivationCochain τ δ` along a nonunital algebra homomorphism
`f : B →ₙₐ[R] A` intertwining `δ'` with `δ` yields `orderedTraceDerivationCochain (τ ∘ₗ f) δ'`. -/
theorem orderedTraceDerivationCochain_compLinearMap {B : Type*} [NonUnitalRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] {n : ℕ}
    (τ : A →ₗ[R] M) (f : B →ₙₐ[R] A)
    {δ : Fin n → derivationLieAlgebra R A} {δ' : Fin n → derivationLieAlgebra R B}
    (hf : ∀ i b, f ((δ' i : Module.End R B) b) = (δ i : Module.End R A) (f b)) :
    (orderedTraceDerivationCochain τ δ).compLinearMap (fun _ ↦ (f : B →ₗ[R] A)) =
      orderedTraceDerivationCochain (τ ∘ₗ (f : B →ₗ[R] A)) δ' := by
  ext b; rw [MultilinearMap.compLinearMap_apply, orderedTraceDerivationCochain_apply,
    orderedTraceDerivationCochain_apply, LinearMap.comp_apply]
  have hcoe : ((f : B →ₗ[R] A) : B → A) = f := rfl; simp only [hcoe]
  change τ (tupleProd (f (b 0)) fun i ↦ (δ i : Module.End R A) (f (b i.succ))) =
    τ (f (tupleProd (b 0) fun i ↦ (δ' i : Module.End R B) (b i.succ)))
  rw [map_tupleProd]; congr 2; funext i; exact (hf i (b i.succ)).symm

/-- Pulling back `traceDerivationTupleCochain τ δ` along a nonunital algebra homomorphism
`f : B →ₙₐ[R] A` intertwining `δ'` with `δ` yields `traceDerivationTupleCochain (τ ∘ₗ f) δ'`. -/
theorem traceDerivationTupleCochain_compLinearMap {B : Type*} [NonUnitalRing B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] {n : ℕ}
    (τ : A →ₗ[R] M) (f : B →ₙₐ[R] A)
    {δ : Fin n → derivationLieAlgebra R A} {δ' : Fin n → derivationLieAlgebra R B}
    (hf : ∀ i b, f ((δ' i : Module.End R B) b) = (δ i : Module.End R A) (f b)) :
    (traceDerivationTupleCochain τ δ).compLinearMap (fun _ ↦ (f : B →ₗ[R] A)) =
      traceDerivationTupleCochain (τ ∘ₗ (f : B →ₗ[R] A)) δ' := by
  ext b; simp only [MultilinearMap.compLinearMap_apply, traceDerivationTupleCochain_def,
    sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1; exact DFunLike.congr_fun (orderedTraceDerivationCochain_compLinearMap (M := M) τ f
    (δ := δ ∘ σ) (δ' := δ' ∘ σ) fun i x ↦ hf (σ i) x) b
end NonUnital
section Commutative
variable {A : Type*} [NonUnitalCommRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A]
/-- Over a commutative algebra `A`, `traceDerivationTupleCochain τ δ` coincides with the trailing
antisymmetrization `trailingAntisymmetrize R A M n (orderedTraceDerivationCochain τ δ)`. -/
theorem traceDerivationTupleCochain_eq_trailingAntisymmetrize {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) :
    traceDerivationTupleCochain τ δ =
      trailingAntisymmetrize R A M n (orderedTraceDerivationCochain τ δ) := by
  ext a; rw [traceDerivationTupleCochain_apply, trailingAntisymmetrize_apply,
    ← Equiv.sum_comp (Equiv.inv (Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.inv_apply, Perm.sign_inv, orderedTraceDerivationCochain_apply,
    Function.comp_apply]; rw [trailingPerm_zero]; congr 2
  exact (tupleProd_comp_perm (a 0)
    (fun i : Fin n ↦ (δ (σ⁻¹ i) : Module.End R A) (a i.succ)) σ).symm.trans (by
      change tupleProd (a 0) _ = tupleProd (a 0) _; congr 1; funext i; simp)
end Commutative
section Unital
variable {A : Type*} [Ring A] [Algebra R A]
/-- Over a unital algebra `A`, `orderedTraceDerivationCochain τ δ` is normalized. -/
theorem orderedTraceDerivationCochain_mem_normalizedHochschildCochains {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) :
    orderedTraceDerivationCochain τ δ ∈ normalizedHochschildCochains R A M n := by
  rw [mem_normalizedHochschildCochains_iff]; intro a i hi ha
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi; rw [orderedTraceDerivationCochain_apply]
  change τ (tupleProd (a 0) fun k ↦ (δ k : Module.End R A) (a k.succ)) = 0
  rw [tupleProd_eq_zero_of_eq_zero (i := j) _ _ (by simp [ha]), map_zero]

/-- Over a unital algebra `A`, `traceDerivationTupleCochain τ δ` is normalized. -/
theorem traceDerivationTupleCochain_mem_normalizedHochschildCochains {n : ℕ} (τ : A →ₗ[R] M)
    (δ : Fin n → derivationLieAlgebra R A) :
    traceDerivationTupleCochain τ δ ∈ normalizedHochschildCochains R A M n := by
  rw [traceDerivationTupleCochain_def]; refine Submodule.sum_mem _ fun σ _ ↦ ?_
  rw [Units.smul_def]
  exact zsmul_mem (orderedTraceDerivationCochain_mem_normalizedHochschildCochains τ (δ ∘ σ)) _
end Unital
end DerivationTuple

/-! ### Nontriviality examples -/
section Witnesses
private def trailingAltPosCochain :
    MultilinearMap (RingHom.id ℚ) (fun _ : Fin 3 ↦ (Fin 2 → ℚ)) ℚ :=
  MultilinearMap.mk' (fun a ↦ a 0 0 * (a 1 0 * a 2 1 - a 1 1 * a 2 0))
    (fun a i x y ↦ by fin_cases i <;> simp <;> ring)
    (fun a i c x ↦ by fin_cases i <;> simp <;> ring)

private def trailingAltNegCochain :
    MultilinearMap (RingHom.id ℚ) (fun _ : Fin 3 ↦ (Fin 2 → ℚ)) ℚ :=
  MultilinearMap.mk' (fun a ↦ a 0 0 * a 1 0 * a 2 0)
    (fun a i x y ↦ by fin_cases i <;> simp <;> ring)
    (fun a i c x ↦ by fin_cases i <;> simp <;> ring)

/-- There exists a nonzero trailing-alternating `2`-cochain on the commutative algebra
`Fin 2 → ℚ`. -/
theorem exists_isTrailingAlternating_ne_zero :
    ∃ φ : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 3 ↦ (Fin 2 → ℚ)) ℚ,
      φ ≠ 0 ∧ IsTrailingAlternating ℚ φ := by
  refine ⟨trailingAltPosCochain, fun h0 ↦ ?_, fun σ ↦ ?_⟩
  · have hev := DFunLike.congr_fun h0 ![![1, 0], ![1, 0], ![0, 1]]
    simp [trailingAltPosCochain] at hev
  · rcases Perm.eq_one_or_swap_fin_two σ with rfl | rfl
    · simp
    · ext a; rw [trailingPermCochain_apply, Perm.sign_swap (by decide), Units.neg_smul, one_smul,
        _root_.neg_apply]
      have h1 : trailingPerm (swap (0 : Fin 2) 1) 1 = 2 := rfl
      have h2 : trailingPerm (swap (0 : Fin 2) 1) 2 = 1 := rfl
      simp only [trailingAltPosCochain, MultilinearMap.mk'_apply, Function.comp_apply,
        trailingPerm_zero, h1, h2]; ring

/-- There exists a `2`-cochain on `Fin 2 → ℚ` that is not trailing-alternating. -/
theorem exists_not_isTrailingAlternating :
    ∃ φ : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 3 ↦ (Fin 2 → ℚ)) ℚ,
      ¬ IsTrailingAlternating ℚ φ := by
  refine ⟨trailingAltNegCochain, fun h ↦ ?_⟩
  have hswap := DFunLike.congr_fun (h (swap 0 1)) ![![1, 0], ![1, 0], ![1, 0]]
  rw [trailingPermCochain_apply, Perm.sign_swap (by decide), Units.neg_smul, one_smul,
    _root_.neg_apply] at hswap
  have h1 : trailingPerm (swap (0 : Fin 2) 1) 1 = 2 := rfl
  have h2 : trailingPerm (swap (0 : Fin 2) 1) 2 = 1 := rfl
  simp only [trailingAltNegCochain, MultilinearMap.mk'_apply, Function.comp_apply,
    trailingPerm_zero, h1, h2] at hswap; norm_num at hswap

private def eMat (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℚ := Matrix.single i j 1

private def witnessInnerDeriv : Fin 2 → derivationLieAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ) :=
  ![innerDerivation ℚ (eMat 0 0), innerDerivation ℚ (eMat 1 1)]

private theorem witnessInnerDeriv_comm : ∀ i j : Fin 2,
    Commute (witnessInnerDeriv i : Module.End ℚ (Matrix (Fin 3) (Fin 3) ℚ))
      (witnessInnerDeriv j : Module.End ℚ (Matrix (Fin 3) (Fin 3) ℚ)) := by
  have h01 : Commute (eMat 0 0) (eMat 1 1) := by simp [Commute, SemiconjBy, eMat]
  have had (x y : Matrix (Fin 3) (Fin 3) ℚ) (hxy : Commute x y) :
      Commute (innerDerivation ℚ x : Module.End ℚ (Matrix (Fin 3) (Fin 3) ℚ))
        (innerDerivation ℚ y) := LinearMap.ext fun z ↦ by
    simp only [_root_.mul_apply_eq_comp, coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
      mul_sub, sub_mul, ← mul_assoc, hxy.eq]
    rw [mul_assoc z y x, ← hxy.eq, ← mul_assoc z x y]; abel
  intro i j; fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact had _ _ h01
  · exact (had _ _ h01).symm
  · exact Commute.refl _

/-- Concrete nonvanishing witness: on the noncommutative algebra `M₃(ℚ)`, pairing the matrix trace
with two commuting diagonal inner derivations yields a nonzero cyclic `2`-cocycle via
`traceDerivationTupleCocycle`. -/
theorem exists_traceDerivationTupleCocycle_ne_zero :
    ∃ (τ : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] ℚ)
      (δ : Fin 2 → derivationLieAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ))
      (hτ : ∀ x y, τ (x * y) = τ (y * x))
      (hδ : ∀ i x, τ ((δ i : Module.End ℚ (Matrix (Fin 3) (Fin 3) ℚ)) x) = 0)
      (hcomm : ∀ i j, Commute (δ i : Module.End ℚ (Matrix (Fin 3) (Fin 3) ℚ))
        (δ j : Module.End ℚ (Matrix (Fin 3) (Fin 3) ℚ))),
      traceDerivationTupleCocycle τ δ hτ hδ hcomm ≠ 0 := by
  have hτ (x y : Matrix (Fin 3) (Fin 3) ℚ) :
      Matrix.traceLinearMap (Fin 3) ℚ ℚ (x * y) = Matrix.traceLinearMap (Fin 3) ℚ ℚ (y * x) :=
    Matrix.trace_mul_comm x y
  have hδ (i : Fin 2) (x : Matrix (Fin 3) (Fin 3) ℚ) : Matrix.traceLinearMap (Fin 3) ℚ ℚ
      ((witnessInnerDeriv i : Module.End ℚ (Matrix (Fin 3) (Fin 3) ℚ)) x) = 0 := by
    fin_cases i <;> exact map_innerDerivation_apply_eq_zero hτ _ x
  refine ⟨Matrix.traceLinearMap (Fin 3) ℚ ℚ, witnessInnerDeriv, hτ, hδ,
    witnessInnerDeriv_comm, fun h0 ↦ ?_⟩
  have hcoe := coe_traceDerivationTupleCocycle (Matrix.traceLinearMap (Fin 3) ℚ ℚ)
    witnessInnerDeriv hτ hδ witnessInnerDeriv_comm
  rw [h0, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero] at hcoe
  have hev := DFunLike.congr_fun hcoe.symm ![eMat 0 2, eMat 2 1, eMat 1 0]
  rw [zero_apply, traceDerivationTupleCochain_two] at hev
  have hval : traceDerivationPairCochain (Matrix.traceLinearMap (Fin 3) ℚ ℚ)
      (witnessInnerDeriv 0) (witnessInnerDeriv 1) ![eMat 0 2, eMat 2 1, eMat 1 0] = -1 := by
    simp only [traceDerivationPairCochain_apply, witnessInnerDeriv, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, eMat,
      Matrix.single_mul_single_eq_ite]
    simp [Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  rw [hval] at hev; norm_num at hev

/-- Concrete nonvanishing witness for `traceDerivationTupleCochain` in degree `2` on `M₃(ℚ)`. -/
theorem exists_traceDerivationTupleCochain_ne_zero :
    ∃ (τ : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] ℚ)
      (δ : Fin 2 → derivationLieAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ)),
      traceDerivationTupleCochain τ δ ≠ 0 := by
  obtain ⟨τ, δ, hτ, hδ, hcomm, hne⟩ := exists_traceDerivationTupleCocycle_ne_zero
  refine ⟨τ, δ, fun h0 ↦ hne (Subtype.ext (Subtype.ext ?_))⟩
  exact (coe_traceDerivationTupleCocycle τ δ hτ hδ hcomm).trans h0
end Witnesses
end DerivationTuple
