module

public import PaperLib.GroupTheory.ArithmeticHypergeometric.InvariantForm
public import PaperLib.LinearAlgebra.BilinearForm.Transvection
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.MvPolynomial.Basic

import PaperLib.LinearAlgebra.Matrix.CompanionInvariantSubspace
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Polynomial Primitivity, Scalar-Shift Conjugacy, and Zariski Density of Hypergeometric Groups

Polynomial primitivity, diagonal scalar-shift conjugation, matrix Zariski closure for bilinear
form-isometry groups, and **Beukers–Heckman Theorem 6.5** under standard Lean axioms: every
primitive symplectic
hypergeometric monodromy group over a characteristic-zero field is Zariski-dense in its ambient
symplectic group.

## Main declarations

- Primitivity: `Polynomial.IsPrimitivePair`, `Polynomial.exists_comp_X_pow_iff_coeff_eq_zero`,
  `Polynomial.isPrimitivePair_iff_exists_coeff_ne_zero`.
- Scalar shift: `Matrix.scalarShiftDiag`, `Matrix.scalarShiftDiag_neg_one_conj_neg_companionGL`,
  `Matrix.isFormArithmetic_hypergeometricGroup_comp_neg_X_iff`.
- Zariski closure: `Matrix.IsZariskiDenseIn`, `Matrix.zariskiClosure`,
  `Matrix.GeneralLinearGroup.formZariskiClosure`,
  `Matrix.exists_mem_eval_ne_zero_of_isZariskiDenseIn`.
- Symplectic transvections: `Matrix.formTransvection`, `Matrix.formTransvectionGL`,
  `Matrix.exists_formTransvectionGL_eq_leveltOne`,
  `Matrix.GeneralLinearGroup.formTransvectionGL_mem_formZariskiClosure_of_ne_zero`.
- Beukers–Heckman Theorem 6.5: `Matrix.commutator_formTransvectionGL_eq`,
  `Matrix.formZariskiClosure_hypergeometricGroup_eq_formIsometrySubgroup`,
  `Matrix.isZariskiDenseIn_formIsometrySubgroup_of_isPrimitivePair`,
  `Matrix.isZariskiDenseIn_formIsometrySubgroup_rat_of_int`.

## Source correspondence

- Beukers–Heckman (1989), *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Invent. Math. 95, Theorem 6.5 and Sections 5–6.
-/

public section


open PaperLib PaperLib.Matrix
open Polynomial Matrix
open scoped commutatorElement

/-! ### Polynomial primitivity -/

namespace Polynomial
section Semiring
variable {R : Type*} [Semiring R]
/-- `(f, g)` is primitive if `f` and `g` do not simultaneously factor through `X ^ k` (`k ≥ 2`). -/
def IsPrimitivePair (f g : R[X]) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ¬ (∃ f₁ g₁ : R[X], f = f₁.comp (X ^ k) ∧ g = g₁.comp (X ^ k))
/-- Definitional unfolding of `Polynomial.IsPrimitivePair`. -/
lemma isPrimitivePair_def (f g : R[X]) : IsPrimitivePair f g =
    ∀ k : ℕ, 2 ≤ k → ¬ (∃ f₁ g₁ : R[X], f = f₁.comp (X ^ k) ∧ g = g₁.comp (X ^ k)) := (rfl)
/-- Equivalence unfolding `Polynomial.IsPrimitivePair`. -/
@[simp, grind =] lemma isPrimitivePair_iff {f g : R[X]} : IsPrimitivePair f g ↔
    ∀ k : ℕ, 2 ≤ k → ¬ (∃ f₁ g₁ : R[X], f = f₁.comp (X ^ k) ∧ g = g₁.comp (X ^ k)) := (Iff.rfl)
/-- Symmetry of `Polynomial.IsPrimitivePair`. -/
theorem IsPrimitivePair.symm {f g : R[X]} (h : IsPrimitivePair f g) : IsPrimitivePair g f :=
  fun k hk ⟨g₁, f₁, hg, hf⟩ ↦ h k hk ⟨f₁, g₁, hf, hg⟩
/-- Swapping the pair preserves `Polynomial.IsPrimitivePair`. -/
theorem isPrimitivePair_comm {f g : R[X]} : IsPrimitivePair f g ↔ IsPrimitivePair g f :=
  ⟨IsPrimitivePair.symm, IsPrimitivePair.symm⟩
/-- Coefficient formula for `p.comp (X ^ k)` when `k ≥ 1`. -/
theorem coeff_comp_X_pow {k : ℕ} (hk : 1 ≤ k) (p : R[X]) (i : ℕ) :
    (p.comp (X ^ k)).coeff i = if k ∣ i then p.coeff (i / k) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [add_comp, coeff_add, ihp, ihq, coeff_add]; split_ifs <;> simp
  | monomial m a =>
    rw [monomial_comp, coeff_C_mul, ← pow_mul, coeff_X_pow, coeff_monomial_apply]
    by_cases hdiv : k ∣ i
    · obtain ⟨q, rfl⟩ := hdiv
      rw [ite_eq_left (dvd_mul_right k q), Nat.mul_div_cancel_left q (by omega)]
      by_cases hmq : m = q
      · subst hmq; simp
      · rw [ite_eq_right (fun h ↦ hmq (Nat.eq_of_mul_eq_mul_left (by omega) h.symm)),
          ite_eq_right hmq, mul_zero]
    · rw [ite_eq_right hdiv, ite_eq_right (fun h ↦ hdiv ⟨m, h⟩), mul_zero]
/-- For `k ≥ 1`, `p` factors as `p₁.comp (X ^ k)` iff every coefficient at `¬ k ∣ i` vanishes. -/
theorem exists_comp_X_pow_iff_coeff_eq_zero {k : ℕ} (hk : 1 ≤ k) (p : R[X]) :
    (∃ p₁ : R[X], p = p₁.comp (X ^ k)) ↔ ∀ i : ℕ, ¬ k ∣ i → p.coeff i = 0 := by
  refine ⟨fun ⟨p₁, hp⟩ i hi ↦ by rw [hp, coeff_comp_X_pow hk, ite_eq_right hi], fun h ↦ ?_⟩
  refine ⟨∑ m ∈ Finset.range (p.natDegree + 1), C (p.coeff (k * m)) * X ^ m, ?_⟩
  ext i; rw [coeff_comp_X_pow hk]; split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv; rw [Nat.mul_div_cancel_left q (by omega)]
    change p.coeff (k * q) =
      (Polynomial.lcoeff R q) (∑ m ∈ Finset.range (p.natDegree + 1), C (p.coeff (k * m)) * X ^ m)
    rw [map_sum]; simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
    by_cases hq : q < p.natDegree + 1
    · rw [Finset.sum_eq_single q (fun b _ hbq ↦ ite_eq_right hbq.symm)
        (fun hq' ↦ absurd (Finset.mem_range.mpr hq) hq'), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right (by have := Finset.mem_range.mp hb; omega)]
      exact coeff_eq_zero_of_natDegree_lt
        (by have := Nat.le_mul_of_pos_left q (show 0 < k by omega); omega)
  · exact h i hdiv
/-- Coefficient characterization of `Polynomial.IsPrimitivePair`. -/
theorem isPrimitivePair_iff_exists_coeff_ne_zero {f g : R[X]} : IsPrimitivePair f g ↔
    ∀ k : ℕ, 2 ≤ k → ∃ i : ℕ, ¬ k ∣ i ∧ (f.coeff i ≠ 0 ∨ g.coeff i ≠ 0) := by
  rw [isPrimitivePair_iff]; refine forall_congr' fun k ↦ imp_congr_right fun hk ↦ ?_
  have hk1 : 1 ≤ k := by omega
  have hiff : (∃ f₁ g₁ : R[X], f = f₁.comp (X ^ k) ∧ g = g₁.comp (X ^ k)) ↔
      (∃ f₁ : R[X], f = f₁.comp (X ^ k)) ∧ (∃ g₁ : R[X], g = g₁.comp (X ^ k)) :=
    ⟨fun ⟨f₁, g₁, hf, hg⟩ ↦ ⟨⟨f₁, hf⟩, ⟨g₁, hg⟩⟩, fun ⟨⟨f₁, hf⟩, ⟨g₁, hg⟩⟩ ↦ ⟨f₁, g₁, hf, hg⟩⟩
  rw [hiff, exists_comp_X_pow_iff_coeff_eq_zero hk1, exists_comp_X_pow_iff_coeff_eq_zero hk1]
  push Not
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, hfg⟩ hf ↦ ⟨i, hi, hfg.resolve_left (not_not.mpr (hf i hi))⟩⟩
  by_cases hf : ∀ i, ¬ k ∣ i → f.coeff i = 0
  · obtain ⟨i, hi, hgi⟩ := h hf; exact ⟨i, hi, Or.inr hgi⟩
  · push Not at hf; obtain ⟨i, hi, hfi⟩ := hf; exact ⟨i, hi, Or.inl hfi⟩
/-- Divisor-filtered coefficient criterion for `Polynomial.IsPrimitivePair`. -/
theorem isPrimitivePair_of_coeff_ne_zero {n : ℕ} {f g : R[X]} (hfn : f.coeff n ≠ 0)
    (h : ∀ k : ℕ, 2 ≤ k → k ∣ n → ∃ i : ℕ, ¬ k ∣ i ∧ (f.coeff i ≠ 0 ∨ g.coeff i ≠ 0)) :
    IsPrimitivePair f g := by
  rw [isPrimitivePair_iff_exists_coeff_ne_zero]; intro k hk
  exact if hkn : k ∣ n then h k hk hkn else ⟨n, hkn, Or.inl hfn⟩
/-- Monic degree specialization of `Polynomial.isPrimitivePair_of_coeff_ne_zero`. -/
theorem isPrimitivePair_of_monic_of_degree_eq [Nontrivial R] {d : ℕ} {f g : R[X]}
    (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (h : ∀ k : ℕ, 2 ≤ k → k ∣ d + 1 → ∃ i : ℕ, ¬ k ∣ i ∧ (f.coeff i ≠ 0 ∨ g.coeff i ≠ 0)) :
    IsPrimitivePair f g :=
  isPrimitivePair_of_coeff_ne_zero (n := d + 1) (by
    rw [← natDegree_eq_of_degree_eq_some hfdeg, coeff_natDegree, hf.leadingCoeff]
    exact one_ne_zero) h
/-- An injective ring homomorphism preserves and reflects `Polynomial.IsPrimitivePair`. -/
theorem isPrimitivePair_map_iff_of_injective {S : Type*} [Semiring S] {φ : R →+* S}
    (hφ : Function.Injective φ) {f g : R[X]} :
    IsPrimitivePair (f.map φ) (g.map φ) ↔ IsPrimitivePair f g := by
  rw [isPrimitivePair_iff_exists_coeff_ne_zero, isPrimitivePair_iff_exists_coeff_ne_zero]
  simp_rw [coeff_map, ← map_zero φ, hφ.ne_iff]
/-- Pushforward of `Polynomial.IsPrimitivePair` along an injective ring homomorphism. -/
theorem IsPrimitivePair.map_of_injective {S : Type*} [Semiring S] {φ : R →+* S}
    (hφ : Function.Injective φ) {f g : R[X]} (h : IsPrimitivePair f g) :
    IsPrimitivePair (f.map φ) (g.map φ) := (isPrimitivePair_map_iff_of_injective hφ).mpr h
end Semiring
section CommRing
variable {R : Type*} [CommRing R]
/-- Coefficient formula for `f.comp (C a * X)`. -/
theorem coeff_comp_C_mul_X (f : R[X]) (a : R) (i : ℕ) :
    (f.comp (C a * X)).coeff i = a ^ i * f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => rw [add_comp, coeff_add, ihp, ihq, coeff_add, mul_add]
  | monomial m b =>
    rw [monomial_comp, coeff_C_mul, mul_pow, ← map_pow, coeff_C_mul_X_pow, coeff_monomial]
    by_cases hmi : m = i
    · subst hmi; simp [mul_comm]
    · simp [Ne.symm hmi]
/-- Coefficient formula for `f.comp (-X)`. -/
@[simp] theorem coeff_comp_neg_X (f : R[X]) (i : ℕ) :
    (f.comp (-X)).coeff i = (-1) ^ i * f.coeff i := by
  rw [show (-X : R[X]) = C (-1 : R) * X by simp, coeff_comp_C_mul_X]
/-- Composing a monic polynomial of even degree `d + 1` with `-X` preserves monicity, degree, and
constant term. -/
theorem monic_comp_neg_X_of_even {d : ℕ} {f : R[X]} (hf : f.Monic)
    (hfdeg : f.degree = (d + 1 : ℕ)) (heven : Even (d + 1)) :
    (f.comp (-X)).Monic ∧ (f.comp (-X)).degree = (d + 1 : ℕ) ∧
      (f.comp (-X)).coeff 0 = f.coeff 0 := by
  have hdeg : (f.comp (-X)).degree = (d + 1 : ℕ) := (degree_comp_neg_X (p := f)).trans hfdeg
  refine ⟨?_, hdeg, by simp⟩
  rw [Monic, leadingCoeff, natDegree_eq_of_degree_eq_some hdeg, coeff_comp_neg_X,
    heven.neg_one_pow, one_mul, ← natDegree_eq_of_degree_eq_some hfdeg, coeff_natDegree,
    hf.leadingCoeff]
end CommRing
end Polynomial

/-! ### Scalar-shift diagonal conjugation -/

namespace Matrix
section CommRing
variable {R : Type*} [CommRing R]
/-- The diagonal unit matrix `diag(1, c, c ^ 2, ..., c ^ (n - 1))` in `GL (Fin n) R`. -/
def scalarShiftDiag (n : ℕ) (c : Rˣ) : GL (Fin n) R where
  val := diagonal fun i : Fin n ↦ (c : R) ^ i.1
  inv := diagonal fun i : Fin n ↦ (↑c⁻¹ : R) ^ i.1
  val_inv := by rw [diagonal_mul_diagonal]; convert diagonal_one; simp [← mul_pow]
  inv_val := by rw [diagonal_mul_diagonal]; convert diagonal_one; simp [← mul_pow]
/-- Definitional unfolding of `Matrix.scalarShiftDiag`. -/
lemma scalarShiftDiag_def (n : ℕ) (c : Rˣ) :
    (scalarShiftDiag n c : Matrix (Fin n) (Fin n) R) = diagonal fun i ↦ (c : R) ^ i.1 := (rfl)
/-- Coercion of `Matrix.scalarShiftDiag` to a matrix. -/
@[simp, grind =] lemma coe_scalarShiftDiag (n : ℕ) (c : Rˣ) :
    (scalarShiftDiag n c : Matrix (Fin n) (Fin n) R) = diagonal fun i ↦ (c : R) ^ i.1 := (rfl)
/-- Coercion of `(Matrix.scalarShiftDiag n c)⁻¹` to a matrix. -/
lemma coe_scalarShiftDiag_inv (n : ℕ) (c : Rˣ) :
    (↑(scalarShiftDiag n c)⁻¹ : Matrix (Fin n) (Fin n) R) =
      diagonal fun i ↦ (↑c⁻¹ : R) ^ i.1 := (rfl)
/-- `Matrix.scalarShiftDiag n (-1)` is an involution in `GL (Fin n) R`. -/
@[simp] theorem scalarShiftDiag_neg_one_inv (n : ℕ) :
    (scalarShiftDiag n (-1 : Rˣ))⁻¹ = scalarShiftDiag n (-1 : Rˣ) := by
  ext i j; simp only [coe_scalarShiftDiag_inv, coe_scalarShiftDiag, inv_neg, inv_one]
/-- Conjugating `-companion (d + 1) f` by `scalarShiftDiag (d + 1) (-1)` yields
`companion (d + 1) (f.comp (-X))` in even degree `d + 1`. -/
theorem scalarShiftDiag_neg_one_conj_neg_companion {d : ℕ} (heven : Even (d + 1)) (f : R[X]) :
    (scalarShiftDiag (d + 1) (-1 : Rˣ) : Matrix (Fin (d + 1)) (Fin (d + 1)) R) *
      (-companion (d + 1) f) *
      (↑(scalarShiftDiag (d + 1) (-1 : Rˣ))⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) R) =
      companion (d + 1) (f.comp (-X)) := by
  rw [scalarShiftDiag_neg_one_inv, coe_scalarShiftDiag]; ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.neg_apply, Units.val_neg, Units.val_one]
  refine Fin.lastCases ?_ (fun r ↦ ?_) j
  · rw [companion_last_apply, companion_last_apply, Fin.val_last, coeff_comp_neg_X]
    obtain ⟨m, hm⟩ := heven; rw [(show Odd d from ⟨m - 1, by omega⟩).neg_one_pow]; ring
  · rw [companion_castSucc_apply, companion_castSucc_apply, Fin.val_castSucc]; split_ifs with h
    · subst h; rw [Fin.val_succ, pow_succ]
      have hsq : ((-1 : R) ^ r.1) * ((-1 : R) ^ r.1) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      linear_combination hsq
    · simp
/-- `GL`-level conjugation of `(-1) * companionGL d f hf` by `scalarShiftDiag (d + 1) (-1)`. -/
theorem scalarShiftDiag_neg_one_conj_neg_companionGL {d : ℕ} (heven : Even (d + 1)) {f : R[X]}
    (hf : IsUnit (f.coeff 0)) :
    scalarShiftDiag (d + 1) (-1 : Rˣ) * ((-1 : GL (Fin (d + 1)) R) * companionGL d f hf) *
      (scalarShiftDiag (d + 1) (-1 : Rˣ))⁻¹ =
      companionGL d (f.comp (-X)) (by simpa using hf) := by
  ext1; simp only [Units.val_mul, Units.val_neg, Units.val_one, Matrix.neg_mul, Matrix.one_mul,
    coe_companionGL]; exact scalarShiftDiag_neg_one_conj_neg_companion heven f
/-- Over `ℤ`, relative form-arithmeticity is unchanged by adjoining `-1 : GL α ℤ`. -/
theorem isFormArithmetic_sup_closure_neg_one_iff {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℤ} {Γ : Subgroup (GL α ℤ)} :
    GeneralLinearGroup.IsFormArithmetic Q (Γ ⊔ Subgroup.closure {(-1 : GL α ℤ)}) ↔
      GeneralLinearGroup.IsFormArithmetic Q Γ := by
  set S := Γ ⊔ Subgroup.closure {(-1 : GL α ℤ)}
  have hneg_le : Subgroup.closure {(-1 : GL α ℤ)} ≤ GeneralLinearGroup.formIsometrySubgroup Q :=
    (Subgroup.closure_le _).mpr <| Set.singleton_subset_iff.mpr <| by
      rw [SetLike.mem_coe, GeneralLinearGroup.mem_formIsometrySubgroup_iff]; simp
  have hc : ∀ x : GL α ℤ, (-1 : GL α ℤ) * x = x * (-1) := fun x ↦ by ext1; simp
  let H : Subgroup (GL α ℤ) :=
    { carrier := {x | x ∈ Γ ∨ (-1 : GL α ℤ) * x ∈ Γ}, one_mem' := Or.inl (one_mem Γ)
      mul_mem' := by
        rintro x y (hx | hx) (hy | hy)
        · exact Or.inl (mul_mem hx hy)
        · exact Or.inr (by rw [← mul_assoc, hc x, mul_assoc]; exact mul_mem hx hy)
        · exact Or.inr (by rw [← mul_assoc]; exact mul_mem hx hy)
        · exact Or.inl ((show x * y = ((-1 : GL α ℤ) * x) * ((-1) * y) by ext1; simp) ▸
            mul_mem hx hy)
      inv_mem' := by
        rintro x (hx | hx); · exact Or.inl (inv_mem hx)
        exact Or.inr ((show (-1 : GL α ℤ) * x⁻¹ = ((-1) * x)⁻¹ by ext1; simp) ▸ inv_mem hx) }
  have hSH : S ≤ H := sup_le (fun _ hx ↦ Or.inl hx) <| (Subgroup.closure_le _).mpr <|
    Set.singleton_subset_iff.mpr (Or.inr (by simp [one_mem]))
  have hrel : Γ.relIndex S ≠ 0 := by
    have hneg_S : (-1 : GL α ℤ) ∈ S := Subgroup.mem_sup_right (Subgroup.subset_closure rfl)
    have : Finite (S ⧸ Γ.subgroupOf S) := Finite.of_surjective
      (fun b : Bool ↦ QuotientGroup.mk (s := Γ.subgroupOf S) (if b then ⟨-1, hneg_S⟩ else 1)) <| by
        rintro ⟨⟨g, hg⟩⟩; rcases hSH hg with h1 | h2
        · exact ⟨false, (QuotientGroup.eq (s := Γ.subgroupOf S)).mpr
            (by simpa [Subgroup.mem_subgroupOf] using h1)⟩
        · exact ⟨true, (QuotientGroup.eq (s := Γ.subgroupOf S)).mpr
            (by change (-1 : GL α ℤ)⁻¹ * g ∈ Γ; simpa using h2)⟩
    rw [Subgroup.relIndex, Subgroup.index]; exact Nat.card_pos.ne'
  have hcomm : Γ.Commensurable S :=
    ⟨⟨hrel⟩, ⟨by rw [Subgroup.relIndex_eq_one.mpr le_sup_left]; exact one_ne_zero⟩⟩
  rw [GeneralLinearGroup.isFormArithmetic_iff_commensurable,
    GeneralLinearGroup.isFormArithmetic_iff_commensurable]
  exact ⟨fun ⟨hle, hc⟩ ↦ ⟨le_sup_left.trans hle, hcomm.trans hc⟩,
    fun ⟨hle, hc⟩ ↦ ⟨sup_le hle hneg_le, hcomm.symm.trans hc⟩⟩
/-- Scalar-shift invariance of form-arithmeticity in even degree `d + 1`. -/
theorem isFormArithmetic_hypergeometricGroup_comp_neg_X_iff {d : ℕ} (heven : Even (d + 1))
    {f g : ℤ[X]} (hf : IsUnit (f.coeff 0)) (hg : IsUnit (g.coeff 0))
    {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} :
    GeneralLinearGroup.IsFormArithmetic
        ((scalarShiftDiag (d + 1) (-1 : ℤˣ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)ᵀ * Q *
          (scalarShiftDiag (d + 1) (-1 : ℤˣ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ))
        (hypergeometricGroup d (f.comp (-X)) (g.comp (-X))
          (by simpa using hf) (by simpa using hg)) ↔
      GeneralLinearGroup.IsFormArithmetic Q (hypergeometricGroup d f g hf hg) := by
  set D := scalarShiftDiag (d + 1) (-1 : ℤˣ); set Γ := hypergeometricGroup d f g hf hg
  set Γ' := hypergeometricGroup d (f.comp (-X)) (g.comp (-X))
    (by simpa using hf) (by simpa using hg)
  have hD_inv : D⁻¹ = D := scalarShiftDiag_neg_one_inv (d + 1)
  have hD_sq : D * D = 1 := by simpa [hD_inv] using inv_mul_cancel D
  have hconj_invol : ∀ x : GL (Fin (d + 1)) ℤ, MulAut.conj D (MulAut.conj D x) = x := fun x ↦ by
    simp only [MulAut.conj_apply, hD_inv, ← mul_assoc, hD_sq, one_mul]
    rw [mul_assoc, hD_sq, mul_one]
  have hconj_p : ∀ {p : ℤ[X]} (hp : IsUnit (p.coeff 0)),
      MulAut.conj D (companionGL d (p.comp (-X)) (by simpa using hp)) =
        (-1 : GL (Fin (d + 1)) ℤ) * companionGL d p hp ∧
      MulAut.conj D (companionGL d p hp) =
        (-1 : GL (Fin (d + 1)) ℤ) * companionGL d (p.comp (-X)) (by simpa using hp) := fun hp ↦ by
    have h1 := scalarShiftDiag_neg_one_conj_neg_companionGL heven hp
    refine ⟨by rw [← h1]; exact hconj_invol _, ?_⟩
    rw [← h1, MulAut.conj_apply]; ext1; simp [D, coe_scalarShiftDiag, hD_inv]
  have hsub : ∀ {A B : Subgroup (GL (Fin (d + 1)) ℤ)} {a₁ a₂ b₁ b₂ : GL (Fin (d + 1)) ℤ},
      A = Subgroup.closure {a₁, a₂} → b₁ ∈ B → b₂ ∈ B →
      MulAut.conj D a₁ = (-1 : GL (Fin (d + 1)) ℤ) * b₁ →
      MulAut.conj D a₂ = (-1 : GL (Fin (d + 1)) ℤ) * b₂ →
      A ⊔ Subgroup.closure {(-1 : GL (Fin (d + 1)) ℤ)} ≤
        (B ⊔ Subgroup.closure {(-1 : GL (Fin (d + 1)) ℤ)}).comap (MulAut.conj D).toMonoidHom := by
    intro A B a₁ a₂ b₁ b₂ hA hb₁ hb₂ hc₁ hc₂
    have hnegB : (-1 : GL (Fin (d + 1)) ℤ) ∈ B ⊔ Subgroup.closure {(-1 : GL (Fin (d + 1)) ℤ)} :=
      Subgroup.mem_sup_right (Subgroup.subset_closure rfl)
    refine sup_le ?_ ((Subgroup.closure_le _).mpr <| Set.singleton_subset_iff.mpr <| by
      rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      simpa using hnegB)
    rw [hA, Subgroup.closure_le]; rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hc₁]
      exact mul_mem hnegB (Subgroup.mem_sup_left hb₁)
    · rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hc₂]
      exact mul_mem hnegB (Subgroup.mem_sup_left hb₂)
  have hsup : Γ' ⊔ Subgroup.closure {(-1 : GL (Fin (d + 1)) ℤ)} =
      (Γ ⊔ Subgroup.closure {(-1 : GL (Fin (d + 1)) ℤ)}).comap (MulAut.conj D).toMonoidHom :=
    le_antisymm (hsub (hypergeometricGroup_def _ _ _ _ _)
        (companionGL_left_mem_hypergeometricGroup d f g hf hg)
        (companionGL_right_mem_hypergeometricGroup d f g hf hg) (hconj_p hf).1 (hconj_p hg).1)
      fun x hx ↦ by
        have hx' := hsub (hypergeometricGroup_def _ _ _ _ _)
          (companionGL_left_mem_hypergeometricGroup d (f.comp (-X)) (g.comp (-X)) _ _)
          (companionGL_right_mem_hypergeometricGroup d (f.comp (-X)) (g.comp (-X)) _ _)
          (hconj_p hf).2 (hconj_p hg).2 hx
        rwa [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hconj_invol] at hx'
  rw [← isFormArithmetic_sup_closure_neg_one_iff (Γ := Γ'),
    ← isFormArithmetic_sup_closure_neg_one_iff (Γ := Γ), hsup]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap_conj D⟩
  have h2 := h.comap_conj D
  have hDt : (D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)ᵀ = D := by simp [D, coe_scalarShiftDiag]
  have hD2 : (D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) * D = 1 := by
    rw [← Units.val_mul, hD_sq, Units.val_one]
  rwa [show (D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)ᵀ *
      ((D : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)ᵀ * Q * D) * D = Q by
      rw [hDt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hD2, Matrix.one_mul, Matrix.mul_assoc, hD2,
        Matrix.mul_one],
    show ((Γ ⊔ Subgroup.closure {(-1 : GL (Fin (d + 1)) ℤ)}).comap
        (MulAut.conj D).toMonoidHom).comap (MulAut.conj D).toMonoidHom =
        Γ ⊔ Subgroup.closure {(-1 : GL (Fin (d + 1)) ℤ)} by
      ext x; simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hconj_invol]] at h2
end CommRing

/-! ### Matrix Zariski closure and density -/

section ZariskiClosure
variable {n : ℕ} {K : Type*} [CommRing K]
/-- `S` is Zariski-dense in `X` if every `MvPolynomial` vanishing on `S` also vanishes on `X`. -/
def IsZariskiDenseIn (S X : Set (Matrix (Fin n) (Fin n) K)) : Prop :=
  ∀ P : MvPolynomial (Fin n × Fin n) K,
    (∀ M ∈ S, MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) P = 0) →
    ∀ M ∈ X, MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) P = 0
/-- Definitional unfolding of `Matrix.IsZariskiDenseIn`. -/
lemma isZariskiDenseIn_def (S X : Set (Matrix (Fin n) (Fin n) K)) : IsZariskiDenseIn S X =
    ∀ P : MvPolynomial (Fin n × Fin n) K,
      (∀ M ∈ S, MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) P = 0) →
      ∀ M ∈ X, MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) P = 0 := (rfl)
/-- Logical characterization of `Matrix.IsZariskiDenseIn`. -/
@[grind =] lemma isZariskiDenseIn_iff {S X : Set (Matrix (Fin n) (Fin n) K)} :
    IsZariskiDenseIn S X ↔ ∀ P : MvPolynomial (Fin n × Fin n) K,
      (∀ M ∈ S, MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) P = 0) →
      ∀ M ∈ X, MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) P = 0 := (Iff.rfl)
/-- The polynomial Zariski closure of a set of `n × n` matrices over `K`. -/
def zariskiClosure (S : Set (Matrix (Fin n) (Fin n) K)) : Set (Matrix (Fin n) (Fin n) K) :=
  {M | ∀ P : MvPolynomial (Fin n × Fin n) K,
    (∀ N ∈ S, MvPolynomial.eval (fun ij ↦ N ij.1 ij.2) P = 0) →
    MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) P = 0}
/-- Definitional unfolding of `Matrix.zariskiClosure`. -/
lemma zariskiClosure_def (S : Set (Matrix (Fin n) (Fin n) K)) : zariskiClosure S =
    {M | ∀ P : MvPolynomial (Fin n × Fin n) K,
      (∀ N ∈ S, MvPolynomial.eval (fun ij ↦ N ij.1 ij.2) P = 0) →
      MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) P = 0} := (rfl)
/-- Membership characterization of `Matrix.zariskiClosure`. -/
@[simp, grind =] lemma mem_zariskiClosure_iff {S : Set (Matrix (Fin n) (Fin n) K)}
    {M : Matrix (Fin n) (Fin n) K} : M ∈ zariskiClosure S ↔
      ∀ P : MvPolynomial (Fin n × Fin n) K,
        (∀ N ∈ S, MvPolynomial.eval (fun ij ↦ N ij.1 ij.2) P = 0) →
        MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) P = 0 := (Iff.rfl)
/-- `S` is Zariski-dense in `X` iff `X ⊆ zariskiClosure S`. -/
theorem isZariskiDenseIn_iff_subset_zariskiClosure {S X : Set (Matrix (Fin n) (Fin n) K)} :
    IsZariskiDenseIn S X ↔ X ⊆ zariskiClosure S :=
  ⟨fun h _ hM P hP ↦ h P hP _ hM, fun h P hP _ hM ↦ h hM P hP⟩
/-- Every set of matrices is contained in its Zariski closure. -/
theorem subset_zariskiClosure (S : Set (Matrix (Fin n) (Fin n) K)) : S ⊆ zariskiClosure S :=
  fun _ hM _ hP ↦ hP _ hM
/-- Monotonicity of `Matrix.zariskiClosure`. -/
theorem zariskiClosure_mono {S T : Set (Matrix (Fin n) (Fin n) K)} (h : S ⊆ T) :
    zariskiClosure S ⊆ zariskiClosure T := fun _ hM P hP ↦ hM P fun N hN ↦ hP N (h hN)
/-- Idempotence of `Matrix.zariskiClosure`. -/
@[simp] theorem zariskiClosure_idem (S : Set (Matrix (Fin n) (Fin n) K)) :
    zariskiClosure (zariskiClosure S) = zariskiClosure S :=
  Set.Subset.antisymm (fun _ hM P hP ↦ hM P fun _ hN ↦ hN P hP) (subset_zariskiClosure _)
/-- Polynomial nonvanishing extraction from Zariski density. -/
theorem exists_mem_eval_ne_zero_of_isZariskiDenseIn {S X : Set (Matrix (Fin n) (Fin n) K)}
    (hd : IsZariskiDenseIn S X) {P : MvPolynomial (Fin n × Fin n) K} {M : Matrix (Fin n) (Fin n) K}
    (hM : M ∈ X) (hPM : MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) P ≠ 0) :
    ∃ N ∈ S, MvPolynomial.eval (fun ij ↦ N ij.1 ij.2) P ≠ 0 := by
  by_contra h; push Not at h; exact hPM (hd P h M hM)
private lemma eval_aeval_mv {σ τ : Type*} (g : σ → MvPolynomial τ K) (x : τ → K)
    (P : MvPolynomial σ K) : MvPolynomial.eval x (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p i ih => rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]
/-- If `S` is closed under matrix multiplication, so is `zariskiClosure S`. -/
theorem mul_mem_zariskiClosure_of_mul_closed {S : Set (Matrix (Fin n) (Fin n) K)}
    (hmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) {A B : Matrix (Fin n) (Fin n) K}
    (hA : A ∈ zariskiClosure S) (hB : B ∈ zariskiClosure S) : A * B ∈ zariskiClosure S := by
  have hevL : ∀ (X M : Matrix (Fin n) (Fin n) K) (P : MvPolynomial (Fin n × Fin n) K),
      MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) (MvPolynomial.aeval
        (fun ij ↦ ∑ k : Fin n, MvPolynomial.C (X ij.1 k) * MvPolynomial.X (k, ij.2)) P) =
        MvPolynomial.eval (fun ij ↦ (X * M) ij.1 ij.2) P := fun X M P ↦ by
    rw [eval_aeval_mv]; congr 2; funext ij
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.mul_apply]
  have hevR : ∀ (M Y : Matrix (Fin n) (Fin n) K) (P : MvPolynomial (Fin n × Fin n) K),
      MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) (MvPolynomial.aeval
        (fun ij ↦ ∑ k : Fin n, MvPolynomial.X (ij.1, k) * MvPolynomial.C (Y k ij.2)) P) =
        MvPolynomial.eval (fun ij ↦ (M * Y) ij.1 ij.2) P := fun M Y P ↦ by
    rw [eval_aeval_mv]; congr 2; funext ij
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.mul_apply]
  have hstep1 : ∀ a ∈ S, a * B ∈ zariskiClosure S := fun a ha P hP ↦ by
    rw [← hevL]; exact hB _ fun b hb ↦ by rw [hevL]; exact hP (a * b) (hmul a ha b hb)
  intro P hP; rw [← hevR]
  exact hA _ fun a ha ↦ by rw [hevR]; exact hstep1 a ha P hP
namespace GeneralLinearGroup
/-- The Zariski closure of `Γ ≤ formIsometrySubgroup Q` inside `formIsometrySubgroup Q`. -/
def formZariskiClosure (Q : Matrix (Fin n) (Fin n) K) (hQ : IsUnit Q)
    (Γ : Subgroup (GL (Fin n) K)) (hΓ : Γ ≤ formIsometrySubgroup Q) : Subgroup (GL (Fin n) K) where
  carrier := {g | g ∈ formIsometrySubgroup Q ∧
    (g : Matrix (Fin n) (Fin n) K) ∈ zariskiClosure (Units.val '' (Γ : Set (GL (Fin n) K)))}
  one_mem' := ⟨one_mem _, subset_zariskiClosure _ ⟨1, one_mem Γ, rfl⟩⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [Units.val_mul]; refine mul_mem_zariskiClosure_of_mul_closed ?_ ha.2 hb.2
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact ⟨x * y, mul_mem hx hy, Units.val_mul x y⟩⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, by
    let Qinv : Matrix (Fin n) (Fin n) K := (↑hQ.unit⁻¹ : Matrix (Fin n) (Fin n) K)
    have hevI : ∀ (M : Matrix (Fin n) (Fin n) K) (P : MvPolynomial (Fin n × Fin n) K),
        MvPolynomial.eval (fun ij ↦ M ij.1 ij.2) (MvPolynomial.aeval (fun ij ↦ ∑ a : Fin n,
          ∑ b : Fin n, MvPolynomial.C (Qinv ij.1 a) * MvPolynomial.X (b, a) *
            MvPolynomial.C (Q b ij.2)) P) =
          MvPolynomial.eval (fun ij ↦ (Qinv * Mᵀ * Q) ij.1 ij.2) P := fun M P ↦ by
      rw [eval_aeval_mv]; congr 2; funext ij
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.mul_apply,
        transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have hinv_eq : ∀ h ∈ formIsometrySubgroup Q,
        (↑h⁻¹ : Matrix (Fin n) (Fin n) K) = Qinv * (h : Matrix (Fin n) (Fin n) K)ᵀ * Q :=
      fun h hh ↦ by
        calc (↑h⁻¹ : Matrix (Fin n) (Fin n) K) = (Qinv * Q) * (↑h⁻¹ : Matrix _ _ K) := by
              rw [show Qinv * Q = 1 from Units.inv_mul hQ.unit, Matrix.one_mul]
          _ = Qinv * (h : Matrix (Fin n) (Fin n) K)ᵀ * Q := by
              rw [Matrix.mul_assoc, ← transpose_mul_eq_mul_inv_of_mem_formIsometrySubgroup hh,
                Matrix.mul_assoc]
    intro P hP; rw [hinv_eq g hg.1, ← hevI]; refine hg.2 _ ?_
    rintro _ ⟨γ, hγ, rfl⟩; rw [hevI, ← hinv_eq γ (hΓ hγ)]; exact hP _ ⟨γ⁻¹, inv_mem hγ, rfl⟩⟩
section FormZariskiAPI
variable (Q : Matrix (Fin n) (Fin n) K) (hQ : IsUnit Q)
  (Γ : Subgroup (GL (Fin n) K)) (hΓ : Γ ≤ formIsometrySubgroup Q)
/-- Definitional carrier unfolding of `Matrix.GeneralLinearGroup.formZariskiClosure`. -/
lemma formZariskiClosure_def : (formZariskiClosure Q hQ Γ hΓ : Set (GL (Fin n) K)) =
    {g | g ∈ formIsometrySubgroup Q ∧
      (g : Matrix (Fin n) (Fin n) K) ∈ zariskiClosure (Units.val '' (Γ : Set (GL (Fin n) K)))} :=
  (rfl)
/-- Membership characterization for `Matrix.GeneralLinearGroup.formZariskiClosure`. -/
@[simp, grind =] lemma mem_formZariskiClosure_iff {Q : Matrix (Fin n) (Fin n) K} {hQ : IsUnit Q}
    {Γ : Subgroup (GL (Fin n) K)} {hΓ : Γ ≤ formIsometrySubgroup Q} {g : GL (Fin n) K} :
    g ∈ formZariskiClosure Q hQ Γ hΓ ↔ g ∈ formIsometrySubgroup Q ∧
      (g : Matrix (Fin n) (Fin n) K) ∈ zariskiClosure (Units.val '' (Γ : Set (GL (Fin n) K))) :=
  (Iff.rfl)
/-- `Γ` is contained in `formZariskiClosure Q hQ Γ hΓ`. -/
theorem le_formZariskiClosure : Γ ≤ formZariskiClosure Q hQ Γ hΓ :=
  fun g hg ↦ ⟨hΓ hg, subset_zariskiClosure _ ⟨g, hg, rfl⟩⟩
/-- `formZariskiClosure Q hQ Γ hΓ` is contained in `formIsometrySubgroup Q`. -/
theorem formZariskiClosure_le_formIsometrySubgroup :
    formZariskiClosure Q hQ Γ hΓ ≤ formIsometrySubgroup Q := fun _ hg ↦ hg.1
/-- `formZariskiClosure Q hQ Γ hΓ = formIsometrySubgroup Q` iff `Γ` is Zariski-dense. -/
theorem formZariskiClosure_eq_formIsometrySubgroup_iff_isZariskiDenseIn :
    formZariskiClosure Q hQ Γ hΓ = formIsometrySubgroup Q ↔
      IsZariskiDenseIn (Units.val '' (Γ : Set (GL (Fin n) K)))
        (Units.val '' (formIsometrySubgroup Q : Set (GL (Fin n) K))) := by
  rw [isZariskiDenseIn_iff_subset_zariskiClosure]
  refine ⟨fun heq ↦ by rintro _ ⟨g, hg, rfl⟩; exact (heq ▸ hg).2, fun hsub ↦
    le_antisymm (formZariskiClosure_le_formIsometrySubgroup Q hQ Γ hΓ)
      fun g hg ↦ ⟨hg, hsub ⟨g, hg, rfl⟩⟩⟩
end FormZariskiAPI
/-- Polynomial nonvanishing extraction on `formIsometrySubgroup Q`. -/
theorem exists_mem_eval_ne_zero_of_isZariskiDenseIn_formIsometrySubgroup
    {Q : Matrix (Fin n) (Fin n) K} {Γ : Subgroup (GL (Fin n) K)}
    (hd : IsZariskiDenseIn (Units.val '' (Γ : Set (GL (Fin n) K)))
      (Units.val '' (formIsometrySubgroup Q : Set (GL (Fin n) K))))
    {P : MvPolynomial (Fin n × Fin n) K} {g : GL (Fin n) K} (hg : g ∈ formIsometrySubgroup Q)
    (hPg : MvPolynomial.eval (fun ij ↦ (g : Matrix (Fin n) (Fin n) K) ij.1 ij.2) P ≠ 0) :
    ∃ γ ∈ Γ, MvPolynomial.eval (fun ij ↦ (γ : Matrix (Fin n) (Fin n) K) ij.1 ij.2) P ≠ 0 := by
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hPγ⟩ := exists_mem_eval_ne_zero_of_isZariskiDenseIn hd ⟨g, hg, rfl⟩ hPg
  exact ⟨γ, hγ, hPγ⟩
end GeneralLinearGroup
end ZariskiClosure

/-! ### Matrix symplectic transvections and one-parameter closure -/

section FormTransvection
variable {n : ℕ} {R : Type*} [CommRing R]
/-- Over a field with `2 ≠ 0`, a skew-symmetric matrix `Q` (`Qᵀ = -Q`) is alternating. -/
theorem isAlt_toBilin'_of_transpose_eq_neg {K : Type*} [Field K] [NeZero (2 : K)]
    {Q : Matrix (Fin n) (Fin n) K} (hQ : Qᵀ = -Q) : (Matrix.toBilin' Q).IsAlt := fun x ↦ by
  rw [Matrix.toBilin'_apply']
  have h1 : x ⬝ᵥ (Q *ᵥ x) = -(x ⬝ᵥ (Q *ᵥ x)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hQ, neg_mulVec,
      dotProduct_neg]
  exact (mul_eq_zero.mp (show (2 : K) * (x ⬝ᵥ (Q *ᵥ x)) = 0 by linear_combination h1)).resolve_left
    (NeZero.ne (2 : K))
/-- Every alternating matrix bilinear form has skew-symmetric Gram matrix `Qᵀ = -Q`. -/
theorem transpose_eq_neg_of_isAlt_toBilin'_zariski_density {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) : Qᵀ = -Q := by
  ext i j; have h := hQ.neg_eq (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.toBilin'_apply', mulVec_single_one, single_dotProduct] using h.symm
private lemma vecMulVec_mul_vecMulVec_eq_zero {a b c d : Fin n → R} (h : b ⬝ᵥ c = 0) :
    vecMulVec a b * vecMulVec c d = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
  have hsum : ∑ k : Fin n, vecMulVec a b i k * vecMulVec c d k j = a i * d j * (b ⬝ᵥ c) := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [vecMulVec_apply]; ring
  rw [hsum, h, mul_zero]
section BasicTransvection
variable (Q : Matrix (Fin n) (Fin n) R)
/-- The matrix symplectic transvection `1 + c • vecMulVec v (v ᵥ* Q)`. -/
def formTransvection (v : Fin n → R) (c : R) : Matrix (Fin n) (Fin n) R :=
  1 + c • vecMulVec v (v ᵥ* Q)
/-- Definitional unfolding of `Matrix.formTransvection`. -/
lemma formTransvection_def (v : Fin n → R) (c : R) :
    formTransvection Q v c = 1 + c • vecMulVec v (v ᵥ* Q) := (rfl)
/-- Action of `Matrix.formTransvection Q v c` on a column vector `x`. -/
@[simp] theorem formTransvection_mulVec (v : Fin n → R) (c : R) (x : Fin n → R) :
    formTransvection Q v c *ᵥ x = x + (c * (v ⬝ᵥ (Q *ᵥ x))) • v := by
  rw [formTransvection_def, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    ← dotProduct_mulVec]; ext i; simp [smul_eq_mul, mul_comm, mul_left_comm]
/-- At parameter `0`, `Matrix.formTransvection` is `1`. -/
@[simp] theorem formTransvection_zero_right (v : Fin n → R) : formTransvection Q v 0 = 1 := by
  simp [formTransvection_def]
/-- Along `0`, `Matrix.formTransvection` is `1`. -/
@[simp] theorem formTransvection_zero_left (c : R) : formTransvection Q 0 c = 1 := by
  simp [formTransvection_def]
/-- Rescaling `v` by `a` rescales the transvection parameter by `a ^ 2`. -/
theorem formTransvection_smul_left (a : R) (v : Fin n → R) (c : R) :
    formTransvection Q (a • v) c = formTransvection Q v (a ^ 2 * c) := by
  ext i j; simp only [formTransvection_def, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_vecMul, Pi.smul_apply, smul_eq_mul, sq]; ring
/-- Multiplying two transvections along `v` adds their parameters. -/
theorem formTransvection_mul {Q : Matrix (Fin n) (Fin n) R} (hQ : (Matrix.toBilin' Q).IsAlt)
    (v : Fin n → R) (c₁ c₂ : R) :
    formTransvection Q v c₁ * formTransvection Q v c₂ = formTransvection Q v (c₁ + c₂) := by
  have hsq : vecMulVec v (v ᵥ* Q) * vecMulVec v (v ᵥ* Q) = 0 := vecMulVec_mul_vecMulVec_eq_zero
    (by rw [← dotProduct_mulVec, ← Matrix.toBilin'_apply']; exact hQ v)
  simp only [formTransvection_def, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    smul_mul_assoc, mul_smul_comm, hsq, smul_zero, add_zero, add_assoc, ← add_smul]
variable (hQ : (Matrix.toBilin' Q).IsAlt)
/-- The matrix symplectic transvection unit in `GL (Fin n) R`. -/
def formTransvectionGL (v : Fin n → R) (c : R) : GL (Fin n) R where
  val := formTransvection Q v c
  inv := formTransvection Q v (-c)
  val_inv := by rw [formTransvection_mul hQ, add_neg_cancel, formTransvection_zero_right]
  inv_val := by rw [formTransvection_mul hQ, neg_add_cancel, formTransvection_zero_right]
/-- Definitional unfolding of `Matrix.formTransvectionGL`. -/
lemma formTransvectionGL_def (v : Fin n → R) (c : R) :
    (formTransvectionGL Q hQ v c : Matrix (Fin n) (Fin n) R) = formTransvection Q v c := (rfl)
/-- Coercion of `Matrix.formTransvectionGL` to a matrix. -/
@[simp, grind =] lemma coe_formTransvectionGL (v : Fin n → R) (c : R) :
    (formTransvectionGL Q hQ v c : Matrix (Fin n) (Fin n) R) = formTransvection Q v c := (rfl)
/-- Coercion of `(Matrix.formTransvectionGL)⁻¹` to a matrix. -/
lemma coe_formTransvectionGL_inv (v : Fin n → R) (c : R) :
    (↑(formTransvectionGL Q hQ v c)⁻¹ : Matrix (Fin n) (Fin n) R) = formTransvection Q v (-c) :=
  (rfl)
/-- At parameter `0`, `Matrix.formTransvectionGL` is `1`. -/
@[simp] theorem formTransvectionGL_zero_right (v : Fin n → R) :
    formTransvectionGL Q hQ v 0 = 1 := Units.ext (formTransvection_zero_right Q v)
/-- Along `0`, `Matrix.formTransvectionGL` is `1`. -/
@[simp] theorem formTransvectionGL_zero_left (c : R) :
    formTransvectionGL Q hQ 0 c = 1 := Units.ext (formTransvection_zero_left Q c)
/-- Rescaling `v` by `a` rescales the parameter by `a ^ 2`. -/
theorem formTransvectionGL_smul_left (a : R) (v : Fin n → R) (c : R) :
    formTransvectionGL Q hQ (a • v) c = formTransvectionGL Q hQ v (a ^ 2 * c) :=
  Units.ext (formTransvection_smul_left Q a v c)
/-- Multiplication of transvections along `v` adds parameters. -/
@[simp] theorem formTransvectionGL_mul (v : Fin n → R) (c₁ c₂ : R) :
    formTransvectionGL Q hQ v c₁ * formTransvectionGL Q hQ v c₂ =
      formTransvectionGL Q hQ v (c₁ + c₂) := Units.ext (formTransvection_mul hQ v c₁ c₂)
/-- Inversion of `Matrix.formTransvectionGL` negates the parameter. -/
@[simp] theorem formTransvectionGL_inv (v : Fin n → R) (c : R) :
    (formTransvectionGL Q hQ v c)⁻¹ = formTransvectionGL Q hQ v (-c) := Units.ext rfl
/-- Natural-number powers of `Matrix.formTransvectionGL`. -/
@[simp] theorem formTransvectionGL_pow (v : Fin n → R) (c : R) (k : ℕ) :
    formTransvectionGL Q hQ v c ^ k = formTransvectionGL Q hQ v ((k : R) * c) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, formTransvectionGL_mul, Nat.cast_succ, add_mul, one_mul]
/-- Every matrix symplectic transvection belongs to `formIsometrySubgroup Q`. -/
theorem formTransvectionGL_mem_formIsometrySubgroup (v : Fin n → R) (c : R) :
    formTransvectionGL Q hQ v c ∈ GeneralLinearGroup.formIsometrySubgroup Q := by
  rw [GeneralLinearGroup.mem_formIsometrySubgroup_iff, coe_formTransvectionGL, formTransvection_def]
  have hQv : Q *ᵥ v = -(v ᵥ* Q) := by
    rw [← neg_neg (Q *ᵥ v), ← neg_mulVec,
      ← transpose_eq_neg_of_isAlt_toBilin'_zariski_density hQ, mulVec_transpose]
  have hmid : vecMulVec (v ᵥ* Q) (v ᵥ* Q) * vecMulVec v (v ᵥ* Q) = 0 :=
    vecMulVec_mul_vecMulVec_eq_zero
      (by rw [← dotProduct_mulVec, ← Matrix.toBilin'_apply']; exact hQ v)
  rw [transpose_add, transpose_one, transpose_smul, transpose_vecMulVec]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    vecMulVec_mul, mul_vecMulVec, hQv, hmid, smul_zero, add_zero, neg_vecMulVec, smul_neg]; abel
end BasicTransvection
/-- Conjugating a symplectic transvection by `g ∈ formIsometrySubgroup Q`. -/
theorem conj_formTransvectionGL_of_mem_formIsometrySubgroup {Q : Matrix (Fin n) (Fin n) R}
    (hQ : (Matrix.toBilin' Q).IsAlt) {g : GL (Fin n) R}
    (hg : g ∈ GeneralLinearGroup.formIsometrySubgroup Q) (v : Fin n → R) (c : R) :
    g * formTransvectionGL Q hQ v c * g⁻¹ =
      formTransvectionGL Q hQ ((g : Matrix (Fin n) (Fin n) R) *ᵥ v) c := by
  ext1; simp only [Units.val_mul, coe_formTransvectionGL, formTransvection_def, mul_add, add_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Units.mul_inv, mul_vecMulVec, vecMulVec_mul]
  rw [vecMul_vecMul, ← GeneralLinearGroup.transpose_mul_eq_mul_inv_of_mem_formIsometrySubgroup hg,
    ← vecMul_vecMul, vecMul_transpose]
private lemma hypergeometricReflVec_ne_zero {K : Type*} [Field K] {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) :
    hypergeometricReflVec d f g hf0 ≠ 0 := fun hu0 ↦ by
  have hone : companionGL d f hf0 = companionGL d g hg0 := inv_mul_eq_one.mp <| Units.ext (by
    rw [← leveltOne_def, coe_leveltOne_eq_one_sub_vecMulVec, hu0, zero_vecMulVec, sub_zero,
      Units.val_one])
  have hfg : f = g := by
    rw [← charpoly_companion hf hfdeg, ← charpoly_companion hg hgdeg,
      show companion (d + 1) f = companion (d + 1) g by
        simpa only [Units.ext_iff, coe_companionGL] using hone]
  exact Nat.succ_ne_zero d (WithBot.coe_inj.mp
    (hfdeg.symm.trans (degree_eq_zero_of_isUnit (isCoprime_self.mp (hfg ▸ hcop)))))
/-- In the alternating invariant-form regime, `leveltOne` is a nontrivial symplectic transvection
along `hypergeometricReflVec`. -/
theorem exists_formTransvectionGL_eq_leveltOne {K : Type*} [Field K]
    {d : ℕ} {f g : K[X]} (hcop : IsCoprime f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0))
    {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    (hQ_alt : (Matrix.toBilin' Q).IsAlt) :
    ∃ c₀ : K, c₀ ≠ 0 ∧ leveltOne d f g hf0 hg0 =
      formTransvectionGL Q hQ_alt (hypergeometricReflVec d f g hf0) c₀ := by
  set u := hypergeometricReflVec d f g hf0; set ed : Fin (d + 1) → K := Pi.single (Fin.last d) 1
  have hskew := transpose_eq_neg_of_isAlt_toBilin'_zariski_density hQ_alt
  have hQ_unit := isUnit_of_hypergeometricGroup_le_formIsometrySubgroup
    hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ
  have hh1 := hQ (leveltOne_mem_hypergeometricGroup d f g hf0 hg0)
  rw [GeneralLinearGroup.mem_formIsometrySubgroup_iff, coe_leveltOne_eq_one_sub_vecMulVec] at hh1
  have hu_ne : u ≠ 0 := hypergeometricReflVec_ne_zero hcop hf hfdeg hg hgdeg hf0 hg0
  have hQu_ne : u ᵥ* Q ≠ 0 := fun h0' ↦ hu_ne <| mulVec_injective_iff_isUnit.mpr hQ_unit ((by
    have h1 : Qᵀ *ᵥ u = 0 := by rwa [mulVec_transpose]
    rwa [hskew, neg_mulVec, neg_eq_zero] at h1 : Q *ᵥ u = 0).trans (mulVec_zero Q).symm)
  have hQv_eq : Q *ᵥ u = -(u ᵥ* Q) := by
    rw [← neg_neg (Q *ᵥ u), ← neg_mulVec, ← hskew, mulVec_transpose]
  have hmid : vecMulVec ed u * Q * vecMulVec u ed = 0 := by
    rw [vecMulVec_mul]; exact vecMulVec_mul_vecMulVec_eq_zero
      (by rw [← dotProduct_mulVec, ← toBilin'_apply']; exact hQ_alt u)
  change (1 - vecMulVec u ed)ᵀ * Q * (1 - vecMulVec u ed) = Q at hh1
  rw [transpose_sub, transpose_one, transpose_vecMulVec] at hh1
  have hbal : vecMulVec (u ᵥ* Q) ed = vecMulVec ed (u ᵥ* Q) := by
    have hexp : (1 - vecMulVec ed u) * Q * (1 - vecMulVec u ed) =
        Q - vecMulVec ed (u ᵥ* Q) + vecMulVec (u ᵥ* Q) ed := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
      rw [hmid, vecMulVec_mul, mul_vecMulVec, hQv_eq, neg_vecMulVec]; abel
    rw [hexp] at hh1; ext i j
    have hij := congrFun (congrFun hh1 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij; linear_combination hij
  set a : K := (u ᵥ* Q) (Fin.last d)
  have huQ_eq : u ᵥ* Q = a • ed := by
    ext k; refine Fin.lastCases (by simp [a, ed]) (fun i ↦ ?_) k
    simpa [ed, vecMulVec_apply, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne,
      Pi.single_eq_same] using congrFun (congrFun hbal i.castSucc) (Fin.last d)
  have ha_ne : a ≠ 0 := fun ha0 ↦ hQu_ne (by rw [huQ_eq, ha0, zero_smul])
  refine ⟨-a⁻¹, neg_ne_zero.mpr (inv_ne_zero ha_ne), Units.ext ?_⟩
  rw [coe_leveltOne_eq_one_sub_vecMulVec, coe_formTransvectionGL, formTransvection_def, huQ_eq,
    vecMulVec_smul, smul_smul, neg_mul, inv_mul_cancel₀ ha_ne, neg_one_smul, sub_eq_add_neg]
/-- One-parameter Zariski closure over a field of characteristic zero. -/
theorem GeneralLinearGroup.formTransvectionGL_mem_formZariskiClosure_of_ne_zero
    {K : Type*} [Field K] [CharZero K]
    {Q : Matrix (Fin n) (Fin n) K} (hQ_unit : IsUnit Q) (hQ_alt : (Matrix.toBilin' Q).IsAlt)
    {Γ : Subgroup (GL (Fin n) K)} (hΓ : Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    {v : Fin n → K} {c₀ : K} (hc₀ : c₀ ≠ 0)
    (hmem : formTransvectionGL Q hQ_alt v c₀ ∈
      GeneralLinearGroup.formZariskiClosure Q hQ_unit Γ hΓ) (t : K) :
    formTransvectionGL Q hQ_alt v t ∈ GeneralLinearGroup.formZariskiClosure Q hQ_unit Γ hΓ := by
  refine ⟨formTransvectionGL_mem_formIsometrySubgroup Q hQ_alt v t, fun P hP ↦ ?_⟩
  let φ : Fin n × Fin n → K[X] := fun ij ↦
    C ((1 : Matrix (Fin n) (Fin n) K) ij.1 ij.2) + C (vecMulVec v (v ᵥ* Q) ij.1 ij.2) * Polynomial.X
  have hev : ∀ (R : MvPolynomial (Fin n × Fin n) K) (s : K),
      (MvPolynomial.aeval φ R).eval s =
        MvPolynomial.eval (fun ij ↦ formTransvection Q v s ij.1 ij.2) R := fun R s ↦ by
    induction R using MvPolynomial.induction_on with
    | C a => simp | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X p₁ ij ih =>
      rw [map_mul, MvPolynomial.aeval_X, eval_mul, ih, map_mul, MvPolynomial.eval_X]
      simp only [φ, eval_add, eval_mul, eval_C, eval_X, formTransvection_def, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hq_zero : MvPolynomial.aeval φ P = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
    (Set.infinite_range_of_injective fun (a b : ℕ) hab ↦
      Nat.cast_injective (mul_right_cancel₀ hc₀ hab)).mono <| by
      rintro _ ⟨k, rfl⟩; rw [Set.mem_ofPred_eq, IsRoot, hev]
      exact (show formTransvectionGL Q hQ_alt v ((k : K) * c₀) ∈
        GeneralLinearGroup.formZariskiClosure Q hQ_unit Γ hΓ by
          rw [← formTransvectionGL_pow]; exact pow_mem hmem k).2 P hP
  rw [coe_formTransvectionGL, ← hev P t]
  exact (congrArg (Polynomial.eval t) hq_zero).trans eval_zero
/-- One-parameter Zariski closure when the nontrivial transvection lies in `Γ`. -/
theorem GeneralLinearGroup.formTransvectionGL_mem_formZariskiClosure_of_mem
    {K : Type*} [Field K] [CharZero K]
    {Q : Matrix (Fin n) (Fin n) K} (hQ_unit : IsUnit Q) (hQ_alt : (Matrix.toBilin' Q).IsAlt)
    {Γ : Subgroup (GL (Fin n) K)} (hΓ : Γ ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    {v : Fin n → K} {c₀ : K} (hc₀ : c₀ ≠ 0)
    (hmem : formTransvectionGL Q hQ_alt v c₀ ∈ Γ) (t : K) :
    formTransvectionGL Q hQ_alt v t ∈ GeneralLinearGroup.formZariskiClosure Q hQ_unit Γ hΓ :=
  formTransvectionGL_mem_formZariskiClosure_of_ne_zero hQ_unit hQ_alt hΓ hc₀
    (le_formZariskiClosure Q hQ_unit Γ hΓ hmem) t
end FormTransvection

/-! ### Four-element transvection commutator identity -/

section CommutatorIdentity
variable {K : Type*} [Field K] {n : ℕ}
/-- **Four-element transvection commutator identity**: for alternating `Q` and `x, y, z` with
`x ⬝ᵥ Q *ᵥ y = 0`, `x ⬝ᵥ Q *ᵥ z = c`, `y ⬝ᵥ Q *ᵥ z = -c`, the commutator of `τ_x(s) * τ_y(-s)` and
`τ_z(1) * τ_x(t) * τ_y(-t) * τ_z(-1)` equals `τ_{x + y}(-2 * c ^ 2 * s * t)`. -/
theorem commutator_formTransvectionGL_eq {Q : Matrix (Fin n) (Fin n) K}
    (hQ : (Matrix.toBilin' Q).IsAlt) {x y z : Fin n → K} {c : K}
    (hxy : x ⬝ᵥ (Q *ᵥ y) = 0) (hxz : x ⬝ᵥ (Q *ᵥ z) = c) (hyz : y ⬝ᵥ (Q *ᵥ z) = -c) (s t : K) :
    ⁅formTransvectionGL Q hQ x s * formTransvectionGL Q hQ y (-s),
      formTransvectionGL Q hQ z 1 * formTransvectionGL Q hQ x t *
        formTransvectionGL Q hQ y (-t) * formTransvectionGL Q hQ z (-1)⁆ =
      formTransvectionGL Q hQ (x + y) (-2 * c ^ 2 * s * t) := by
  have hQ_alt : ∀ u, u ⬝ᵥ (Q *ᵥ u) = 0 := fun u ↦ by rw [← toBilin'_apply']; exact hQ u
  have hQ_neg : ∀ u w, u ⬝ᵥ (Q *ᵥ w) = -(w ⬝ᵥ (Q *ᵥ u)) := fun u w ↦ by
    rw [← toBilin'_apply', ← toBilin'_apply', hQ.neg_eq]
  have hyx : y ⬝ᵥ (Q *ᵥ x) = 0 := by rw [hQ_neg, hxy, neg_zero]
  have hzx : z ⬝ᵥ (Q *ᵥ x) = -c := by rw [hQ_neg, hxz]
  have hzy : z ⬝ᵥ (Q *ᵥ y) = c := by rw [hQ_neg, hyz, neg_neg]
  set τ := formTransvectionGL Q hQ; set g₁ := τ x s * τ y (-s)
  set g₂ := τ z 1 * τ x t * τ y (-t) * τ z (-1)
  have hg₁_mem := mul_mem (formTransvectionGL_mem_formIsometrySubgroup Q hQ x s)
    (formTransvectionGL_mem_formIsometrySubgroup Q hQ y (-s))
  have hz_mem := formTransvectionGL_mem_formIsometrySubgroup Q hQ z 1
  set x' := x - c • z; set y' := y + c • z; set v := x + y; set α := s * c ^ 2
  have hg₂_eq : g₂ = τ x' t * τ y' (-t) := by
    rw [show g₂ = (τ z 1 * τ x t * (τ z 1)⁻¹) * (τ z 1 * τ y (-t) * (τ z 1)⁻¹) by
        rw [show g₂ = τ z 1 * τ x t * τ y (-t) * (τ z 1)⁻¹ by rw [formTransvectionGL_inv]]; group,
      conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hz_mem,
      conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hz_mem,
      show (τ z 1 : Matrix _ _ K) *ᵥ x = x' by
        rw [coe_formTransvectionGL, formTransvection_mulVec, hzx, one_mul, neg_smul,
          ← sub_eq_add_neg],
      show (τ z 1 : Matrix _ _ K) *ᵥ y = y' by
        rw [coe_formTransvectionGL, formTransvection_mulVec, hzy, one_mul]]
  have hg₁_mv : ∀ w, (g₁ : Matrix _ _ K) *ᵥ w =
      w + (s * (x ⬝ᵥ (Q *ᵥ w))) • x - (s * (y ⬝ᵥ (Q *ᵥ w))) • y := fun w ↦ by
    rw [show (g₁ : Matrix _ _ K) = formTransvection Q x s * formTransvection Q y (-s) from rfl,
      ← mulVec_mulVec, formTransvection_mulVec, formTransvection_mulVec, mulVec_add, mulVec_smul,
      dotProduct_add, dotProduct_smul, hxy, smul_zero, add_zero, neg_mul, neg_smul,
      sub_eq_add_neg, add_right_comm]
  have hconj : g₁ * g₂ * g₁⁻¹ = τ (x' - α • v) t * τ (y' + α • v) (-t) := by
    rw [hg₂_eq, show g₁ * (τ x' t * τ y' (-t)) * g₁⁻¹ =
      (g₁ * τ x' t * g₁⁻¹) * (g₁ * τ y' (-t) * g₁⁻¹) by group,
      conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hg₁_mem,
      conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ hg₁_mem,
      show (g₁ : Matrix _ _ K) *ᵥ x' = x' - α • v by
        rw [hg₁_mv]; ext i; simp only [x', mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
          hQ_alt, hxz, hyx, hyz, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, v]
        ring,
      show (g₁ : Matrix _ _ K) *ᵥ y' = y' + α • v by
        rw [hg₁_mv]; ext i; simp only [y', mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
          hQ_alt, hxy, hxz, hyz, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α, v]
        ring]
  have hxy'_o : x' ⬝ᵥ (Q *ᵥ y') = 0 := by
    simp only [x', y', mulVec_add, mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_smul, hxy, hxz, hzy, hQ_alt, smul_eq_mul, mul_zero, sub_zero]; ring
  have hyx'_o : y' ⬝ᵥ (Q *ᵥ x') = 0 := by rw [hQ_neg, hxy'_o, neg_zero]
  have hsum_v : x' + y' = v := by ext i; simp [x', y', v]
  have hv_x' : v ⬝ᵥ (Q *ᵥ x') = 0 := by rw [← hsum_v, add_dotProduct, hQ_alt, hyx'_o, add_zero]
  have hv_y' : v ⬝ᵥ (Q *ᵥ y') = 0 := by rw [← hsum_v, add_dotProduct, hxy'_o, hQ_alt, add_zero]
  have hx'_v : x' ⬝ᵥ (Q *ᵥ v) = 0 := by rw [hQ_neg, hv_x', neg_zero]
  rw [show ⁅g₁, g₂⁆ = τ (x' - α • v) t * τ (y' + α • v) (-t) * τ y' t * τ x' (-t) by
    change g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = _
    rw [hconj, hg₂_eq, _root_.mul_inv_rev, formTransvectionGL_inv, formTransvectionGL_inv,
      neg_neg]; group; rfl]
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  suffices hmv : ∀ w, ((τ (x' - α • v) t * τ (y' + α • v) (-t) * τ y' t * τ x' (-t) :
      GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ w =
      (τ v (-2 * c ^ 2 * s * t) : Matrix (Fin n) (Fin n) K) *ᵥ w by
    have hij := congrFun (hmv (Pi.single j 1)) i; rwa [mulVec_single_one, mulVec_single_one] at hij
  intro w; simp only [τ, Units.val_mul, coe_formTransvectionGL, ← mulVec_mulVec]
  set a := x' ⬝ᵥ (Q *ᵥ w); set b := y' ⬝ᵥ (Q *ᵥ w); set u₁ := w + (-t * a) • x' + (t * b) • y'
  have h2 : formTransvection Q y' t *ᵥ (formTransvection Q x' (-t) *ᵥ w) = u₁ := by
    rw [formTransvection_mulVec, formTransvection_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, hyx'_o, smul_zero, add_zero]
  have h3 : formTransvection Q (y' + α • v) (-t) *ᵥ u₁ =
      u₁ + (-t * (b + α * (v ⬝ᵥ (Q *ᵥ w)))) • (y' + α • v) := by
    rw [formTransvection_mulVec, show (y' + α • v) ⬝ᵥ (Q *ᵥ u₁) = b + α * (v ⬝ᵥ (Q *ᵥ w)) by
      simp only [u₁, mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
        dotProduct_smul, hyx'_o, hQ_alt, hv_x', hv_y', smul_eq_mul, mul_zero, add_zero, b]]
  rw [h2, h3, formTransvection_mulVec, formTransvection_mulVec,
    show (x' - α • v) ⬝ᵥ (Q *ᵥ (u₁ + (-t * (b + α * (v ⬝ᵥ (Q *ᵥ w)))) • (y' + α • v))) =
      a - α * (v ⬝ᵥ (Q *ᵥ w)) by
      simp only [u₁, mulVec_add, mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_add,
        dotProduct_smul, hQ_alt, hxy'_o, hx'_v, hv_x', hv_y', smul_eq_mul, mul_zero, a]; ring]
  have hr : v ⬝ᵥ (Q *ᵥ w) = a + b := by rw [← hsum_v, add_dotProduct]
  ext k; have hvk : v k = x' k + y' k := by rw [← hsum_v, Pi.add_apply]
  simp only [u₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α, hr, hvk]; ring
end CommutatorIdentity

/-! ### Cyclic-block characteristic polynomial via root-of-unity conjugation -/

private lemma charpoly_of_cyclic_submodules {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k' : ℕ}
    (W : Fin (k' + 1) → Submodule K V) (hind : iSupIndep W) (hsup : ⨆ j, W j = ⊤)
    (T : V ≃ₗ[K] V) (hT_cs : ∀ r : Fin k', (W r.castSucc).map T.toLinearMap = W r.succ)
    (hT_last : (W (Fin.last k')).map T.toLinearMap = W 0) :
    ∃ p₁ : K[X], T.toLinearMap.charpoly = p₁.comp (X ^ (k' + 1)) := by
  let b₀ := Module.finBasis K (W 0); let m := Module.finrank K (W 0)
  have hpow_map : ∀ r : Fin (k' + 1), (W 0).map ((T ^ r.1 : V ≃ₗ[K] V) : V →ₗ[K] V) = W r := by
    intro ⟨r, hr⟩; induction r with
    | zero => simp
    | succ s ih =>
      rw [show (T ^ (s + 1) : V ≃ₗ[K] V).toLinearMap =
        T.toLinearMap.comp (T ^ s : V ≃ₗ[K] V).toLinearMap by rw [pow_succ']; rfl,
        Submodule.map_comp, ih (by omega)]; exact hT_cs ⟨s, by omega⟩
  let v : Fin (k' + 1) × Fin m → V := fun p ↦ ((T ^ p.1.1 : V ≃ₗ[K] V) : V →ₗ[K] V) (b₀ p.2).1
  have hv_mem : ∀ r i, v (r, i) ∈ W r := fun r i ↦ hpow_map r ▸ Submodule.mem_map_of_mem (b₀ i).2
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]; intro c hc p
    have hz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero W).mp hind Finset.univ
      (fun r ↦ ∑ i : Fin m, c (r, i) • v (r, i))
      (fun r _ ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hv_mem r i))
      (by rwa [Fintype.sum_prod_type] at hc) p.1 (Finset.mem_univ p.1)
    have hz0 : ∑ i : Fin m, c (p.1, i) • (b₀ i).1 = 0 := (T ^ p.1.1).injective <| by
      rw [map_zero, map_sum]; dsimp only [v] at hz
      simpa only [map_smul, LinearEquiv.coe_coe] using hz
    exact Fintype.linearIndependent_iff.mp b₀.linearIndependent (fun i ↦ c (p.1, i))
      (Subtype.ext (by simpa only [Submodule.coe_sum, Submodule.coe_smul,
        ZeroMemClass.coe_zero] using hz0)) p.2
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [← hsup, iSup_le_iff]; intro r x hx; rw [← hpow_map r] at hx; rcases hx with ⟨y, hy, rfl⟩
    rw [show y = ∑ i : Fin m, b₀.repr ⟨y, hy⟩ i • (b₀ i).1 by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (b₀.sum_repr ⟨y, hy⟩).symm, map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, i), rfl⟩)
  let b := Module.Basis.mk hli hspan; let M := LinearMap.toMatrix b b T.toLinearMap
  have hM_cs : ∀ a i (r : Fin k') j, a ≠ r.succ → M (a, i) (r.castSucc, j) = 0 := by
    intro a i r j ha; dsimp only [M]; rw [LinearMap.toMatrix_apply,
      show T.toLinearMap (b (r.castSucc, j)) = b (r.succ, j) by
        simp only [b, Module.Basis.mk_apply, v, Fin.val_castSucc, Fin.val_succ]
        change T ((T ^ r.1) (b₀ j).1) = (T ^ (r.1 + 1)) (b₀ j).1; rw [pow_succ']; rfl,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne (fun h ↦ ha (Prod.mk.inj h).1)]
  have hM_last : ∀ a i j, a ≠ 0 → M (a, i) (Fin.last k', j) = 0 := fun a i j ha ↦ by
    have hmem : T.toLinearMap (b (Fin.last k', j)) ∈ W 0 := hT_last ▸ Submodule.mem_map_of_mem (by
      simpa only [b, Module.Basis.mk_apply] using hv_mem (Fin.last k') j)
    dsimp only [M]; rw [LinearMap.toMatrix_apply,
      show T.toLinearMap (b (Fin.last k', j)) = ∑ i', b₀.repr ⟨_, hmem⟩ i' • b (0, i') by
        simp_rw [show ∀ i', b (0, i') = (b₀ i').1 from fun i' ↦ by
          simp only [b, Module.Basis.mk_apply, v, Fin.val_zero, pow_zero]; rfl]
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (b₀.sum_repr ⟨_, hmem⟩).symm, map_sum]
    change (Finsupp.applyAddHom (a, i)) (∑ x : Fin m, b.repr _) = 0
    rw [map_sum]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
    change b.repr (b₀.repr ⟨_, hmem⟩ i' • b (0, i')) (a, i) = 0
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (fun h ↦ ha (Prod.mk.inj h).1), smul_zero]
  let L := AlgebraicClosure K; let φ : K →+* L := algebraMap K L
  have hcharL : CharZero L := charZero_of_injective_algebraMap φ.injective
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (k' + 1) L) (by
    rw [Polynomial.degree_cyclotomic]
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.succ_pos k')).ne')
  have hζ : IsPrimitiveRoot ζ (k' + 1) :=
    (@Polynomial.isRoot_cyclotomic_iff_charZero (k' + 1) L _ _ hcharL ζ
      (Nat.succ_pos k')).mp hζ_root
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (Nat.succ_ne_zero k'); let ML := M.map φ
  let D : Matrix (Fin (k' + 1) × Fin m) _ L := diagonal fun p ↦ ζ ^ p.1.1
  let Dinv : Matrix (Fin (k' + 1) × Fin m) _ L := diagonal fun p ↦ ζ⁻¹ ^ p.1.1
  have hDinvD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal]; convert diagonal_one; rw [← mul_pow, inv_mul_cancel₀ hζ_ne, one_pow]
  have hconj : D * ML * Dinv = ζ • ML := by
    ext ⟨a, i⟩ ⟨c, j⟩; rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    refine Fin.lastCases ?_ (fun r ↦ ?_) c
    · by_cases ha : a = 0
      · subst ha; have hpow : ζ⁻¹ ^ k' = ζ := by
          rw [inv_pow, inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hζ.pow_eq_one])]
        simp [Fin.val_last, hpow, mul_comm]
      · simp [ML, hM_last a i j ha]
    · by_cases ha : a = r.succ
      · subst ha; rw [Fin.val_succ, Fin.val_castSucc, pow_succ]
        have h1 : ζ ^ r.1 * ζ⁻¹ ^ r.1 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow]
        linear_combination (ζ * ML (r.succ, i) (r.castSucc, j)) * h1
      · simp [ML, hM_cs a i r j ha]
  have hchar_smul : (ζ • ML).charpoly = ML.charpoly.comp (C ζ⁻¹ * X) := by
    have hcm : charmatrix (ζ • ML) =
        C ζ • (charmatrix ML).map (Polynomial.compRingHom (C ζ⁻¹ * X)) := by
      ext p q : 2; simp only [charmatrix_apply, Matrix.smul_apply, Matrix.map_apply,
        diagonal_apply, smul_eq_mul, Polynomial.coe_compRingHom]
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc,
          ← map_mul, mul_inv_cancel₀ hζ_ne, map_one, one_mul]
      · simp [hpq, ← map_mul]
    rw [charpoly, hcm, det_smul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_mul,
      ← map_pow, hζ.pow_eq_one, map_one, one_pow, one_mul, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, Polynomial.coe_compRingHom, ← charpoly]
  have hpoly_eq : ML.charpoly = ML.charpoly.comp (C ζ⁻¹ * X) := by
    rw [← hchar_smul, ← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDinvD, Matrix.one_mul]
  rw [← LinearMap.charpoly_toMatrix T.toLinearMap b,
    Polynomial.exists_comp_X_pow_iff_coeff_eq_zero (Nat.succ_pos k')]
  intro i hi; have hcoeffL : ML.charpoly.coeff i = 0 := by
    have heq := congrArg (fun p : L[X] ↦ p.coeff i) hpoly_eq
    rw [Polynomial.coeff_comp_C_mul_X] at heq; by_contra hnz
    have h1 : ζ⁻¹ ^ i = 1 := mul_right_cancel₀ hnz (by rw [one_mul]; exact heq.symm)
    exact hi ((hζ.pow_eq_one_iff_dvd i).mp (by rw [inv_pow] at h1; exact inv_eq_one.mp h1))
  rw [Matrix.charpoly_map, Polynomial.coeff_map] at hcoeffL
  exact φ.injective (hcoeffL.trans (map_zero φ).symm)

/-! ### Beukers–Heckman Theorem 6.5 -/

section BeukersHeckmanHelpers
variable {K : Type*} [Field K] {n : ℕ}
private def glToLinearEquiv (n : ℕ) : GL (Fin n) K ≃* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K))
private lemma glToLinearEquiv_apply (g : GL (Fin n) K) (x : Fin n → K) :
    glToLinearEquiv n g x = (g : Matrix (Fin n) (Fin n) K) *ᵥ x := rfl
private lemma mem_formIsometrySubgroup_iff_glToLinearEquiv {Q : Matrix (Fin n) (Fin n) K}
    {g : GL (Fin n) K} : g ∈ GeneralLinearGroup.formIsometrySubgroup Q ↔
      glToLinearEquiv n g ∈ (Matrix.toBilin' Q).isometryGroup := by
  rw [GeneralLinearGroup.mem_formIsometrySubgroup_iff, LinearMap.BilinForm.mem_isometryGroup_iff]
  have hmul : ∀ x y : Fin n → K, ((g : Matrix _ _ K) *ᵥ x) ⬝ᵥ (Q *ᵥ ((g : Matrix _ _ K) *ᵥ y)) =
      x ⬝ᵥ (((g : Matrix _ _ K)ᵀ * Q * (g : Matrix _ _ K)) *ᵥ y) := fun x y ↦ by
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]
  refine ⟨fun h x y ↦ by simp only [glToLinearEquiv_apply, toBilin'_apply', hmul, h],
    fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  have hij := h (Pi.single i 1) (Pi.single j 1)
  rw [glToLinearEquiv_apply, glToLinearEquiv_apply, toBilin'_apply', toBilin'_apply', hmul] at hij
  simpa [mulVec_single_one, single_dotProduct] using hij
private lemma glToLinearEquiv_formTransvectionGL {Q : Matrix (Fin n) (Fin n) K}
    (hQ : (Matrix.toBilin' Q).IsAlt) (v : Fin n → K) (c : K) :
    glToLinearEquiv n (formTransvectionGL Q hQ v c) = hQ.symplecticTransvection v c := by
  ext x; rw [glToLinearEquiv_apply, coe_formTransvectionGL, formTransvection_mulVec,
    LinearMap.BilinForm.symplecticTransvection_apply, Matrix.toBilin'_apply']
private def transvectionCone (Q : Matrix (Fin n) (Fin n) K) (hQ_alt : (Matrix.toBilin' Q).IsAlt)
    (G : Subgroup (GL (Fin n) K)) : Set (Fin n → K) :=
  {w | ∀ t : K, formTransvectionGL Q hQ_alt w t ∈ G}
private abbrev NonZeroCone (Q : Matrix (Fin n) (Fin n) K) (hQ_alt : (Matrix.toBilin' Q).IsAlt)
    (G : Subgroup (GL (Fin n) K)) := {w : Fin n → K // w ∈ transvectionCone Q hQ_alt G ∧ w ≠ 0}

section ConeOps
variable {Q : Matrix (Fin n) (Fin n) K} {hQ_alt : (Matrix.toBilin' Q).IsAlt}
  {G : Subgroup (GL (Fin n) K)}
private def coneAdj (x y : NonZeroCone Q hQ_alt G) : Prop := x.1 ⬝ᵥ (Q *ᵥ y.1) ≠ 0
private lemma coneAdj_symm {x y : NonZeroCone Q hQ_alt G} (h : coneAdj x y) : coneAdj y x := by
  dsimp only [coneAdj]; rw [← toBilin'_apply', ← hQ_alt.neg_eq, toBilin'_apply']
  exact neg_ne_zero.mpr h
private lemma transvectionCone_act (hGQ : G ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    {γ : GL (Fin n) K} (hγ : γ ∈ G) {w : Fin n → K} (hw : w ∈ transvectionCone Q hQ_alt G) :
    (γ : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ transvectionCone Q hQ_alt G := fun t ↦ by
  rw [← conj_formTransvectionGL_of_mem_formIsometrySubgroup hQ_alt (hGQ hγ)]
  exact mul_mem (mul_mem hγ (hw t)) (inv_mem hγ)
private lemma transvectionCone_dist1 (hGQ : G ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    {x y : Fin n → K} (hx : x ∈ transvectionCone Q hQ_alt G) (hy : y ∈ transvectionCone Q hQ_alt G)
    (hxy : x ⬝ᵥ (Q *ᵥ y) ≠ 0) : x + y ∈ transvectionCone Q hQ_alt G := by
  have heq : (formTransvectionGL Q hQ_alt x (x ⬝ᵥ (Q *ᵥ y))⁻¹ : Matrix _ _ K) *ᵥ y = x + y := by
    rw [coe_formTransvectionGL, formTransvection_mulVec, inv_mul_cancel₀ hxy, one_smul, add_comm]
  exact heq ▸ transvectionCone_act hGQ (hx _) hy
private lemma transvectionCone_dist2 [CharZero K]
    (hGQ : G ≤ GeneralLinearGroup.formIsometrySubgroup Q) {x y z : Fin n → K}
    (hx : x ∈ transvectionCone Q hQ_alt G) (hy : y ∈ transvectionCone Q hQ_alt G)
    (hz : z ∈ transvectionCone Q hQ_alt G) (hxy : x ⬝ᵥ (Q *ᵥ y) = 0)
    (hxz : x ⬝ᵥ (Q *ᵥ z) ≠ 0) (hyz : y ⬝ᵥ (Q *ᵥ z) ≠ 0) :
    x + y ∈ transvectionCone Q hQ_alt G := by
  have hQ_neg : ∀ u w, u ⬝ᵥ (Q *ᵥ w) = -(w ⬝ᵥ (Q *ᵥ u)) := fun u w ↦ by
    rw [← toBilin'_apply', ← toBilin'_apply', hQ_alt.neg_eq]
  have hQ_diag : ∀ u, u ⬝ᵥ (Q *ᵥ u) = 0 := fun u ↦ by rw [← toBilin'_apply']; exact hQ_alt u
  by_cases hsum : x ⬝ᵥ (Q *ᵥ z) + y ⬝ᵥ (Q *ᵥ z) ≠ 0
  · have hxz_y : (x + z) ⬝ᵥ (Q *ᵥ y) ≠ 0 := by
      rw [add_dotProduct, hxy, zero_add, hQ_neg z y]; exact neg_ne_zero.mpr hyz
    have hz_xyz : z ⬝ᵥ (Q *ᵥ (x + z + y)) = -(x ⬝ᵥ (Q *ᵥ z) + y ⬝ᵥ (Q *ᵥ z)) := by
      simp only [mulVec_add, dotProduct_add, hQ_diag, add_zero]; rw [hQ_neg z x, hQ_neg z y]; ring
    have hact : (formTransvectionGL Q hQ_alt z (x ⬝ᵥ (Q *ᵥ z) + y ⬝ᵥ (Q *ᵥ z))⁻¹ :
        Matrix _ _ K) *ᵥ (x + z + y) = x + y := by
      rw [coe_formTransvectionGL, formTransvection_mulVec, hz_xyz, mul_neg,
        inv_mul_cancel₀ hsum, neg_one_smul]; abel
    exact hact ▸ transvectionCone_act hGQ (hz _)
      (transvectionCone_dist1 hGQ (transvectionCone_dist1 hGQ hx hz hxz) hy hxz_y)
  · push Not at hsum; intro r
    have h2c : (-2 : K) * (x ⬝ᵥ (Q *ᵥ z)) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hxz)
    set t₀ := ((-2 : K) * (x ⬝ᵥ (Q *ᵥ z)) ^ 2)⁻¹ * r
    have hcomm := commutator_formTransvectionGL_eq hQ_alt hxy rfl
      (eq_neg_of_add_eq_zero_right hsum) 1 t₀
    rw [show -2 * (x ⬝ᵥ (Q *ᵥ z)) ^ 2 * 1 * t₀ = r by
      dsimp only [t₀]; rw [mul_one, ← mul_assoc, mul_inv_cancel₀ h2c, one_mul]] at hcomm
    rw [← hcomm, commutatorElement_def]
    have hg₁ := mul_mem (hx 1) (hy (-1))
    have hg₂ := mul_mem (mul_mem (mul_mem (hz 1) (hx t₀)) (hy (-t₀))) (hz (-1))
    exact mul_mem (mul_mem (mul_mem hg₁ hg₂) (inv_mem hg₁)) (inv_mem hg₂)
private lemma transvectionCone_eqvGen_diam2 (hGQ : G ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    {x y : NonZeroCone Q hQ_alt G} (h : Relation.EqvGen coneAdj x y) :
    x = y ∨ coneAdj x y ∨ ∃ z : NonZeroCone Q hQ_alt G, coneAdj x z ∧ coneAdj z y := by
  have hrev : ∀ {u v : NonZeroCone Q hQ_alt G},
      Relation.ReflTransGen coneAdj u v → Relation.ReflTransGen coneAdj v u := fun huv ↦ by
    induction huv with | refl => exact .refl | tail _ hbc ih => exact .head (coneAdj_symm hbc) ih
  have h' : Relation.ReflTransGen coneAdj x y := by
    induction h with
    | rel _ _ hab => exact .single hab | refl _ => exact .refl
    | symm _ _ _ ih => exact hrev ih | trans _ _ _ _ _ iha ihb => exact iha.trans ihb
  clear h; induction h' using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head a b hab _ ih =>
    rcases ih with rfl | hby | ⟨z, hbz, hzy⟩
    · exact Or.inr (Or.inl hab)
    · exact Or.inr (Or.inr ⟨b, hab, hby⟩)
    · by_cases haz : coneAdj a z; · exact Or.inr (Or.inr ⟨z, haz, hzy⟩)
      by_cases hby' : coneAdj b y; · exact Or.inr (Or.inr ⟨b, hab, hby'⟩)
      dsimp only [coneAdj] at haz hby'; push Not at haz hby'
      have hbz_ne : b.1 + z.1 ≠ 0 := fun h0 ↦ hbz (by
        rw [eq_neg_of_add_eq_zero_right h0, mulVec_neg, dotProduct_neg, ← toBilin'_apply',
          hQ_alt b.1, neg_zero])
      refine Or.inr (Or.inr ⟨⟨b.1 + z.1, transvectionCone_dist1 hGQ b.2.1 z.2.1 hbz, hbz_ne⟩,
        by change a.1 ⬝ᵥ (Q *ᵥ (b.1 + z.1)) ≠ 0; rwa [mulVec_add, dotProduct_add, haz, add_zero],
        by change (b.1 + z.1) ⬝ᵥ (Q *ᵥ y.1) ≠ 0; rwa [add_dotProduct, hby', zero_add]⟩)
private def coneSetoid (Q : Matrix (Fin n) (Fin n) K) (hQ_alt : (Matrix.toBilin' Q).IsAlt)
    (G : Subgroup (GL (Fin n) K)) : Setoid (NonZeroCone Q hQ_alt G) :=
  Relation.EqvGen.setoid coneAdj
private abbrev ConeClasses (Q : Matrix (Fin n) (Fin n) K) (hQ_alt : (Matrix.toBilin' Q).IsAlt)
    (G : Subgroup (GL (Fin n) K)) := Quotient (coneSetoid Q hQ_alt G)
private def coneSubmodule [CharZero K] (hGQ : G ≤ GeneralLinearGroup.formIsometrySubgroup Q)
    (hnb : ∀ x : NonZeroCone Q hQ_alt G, ∃ z : NonZeroCone Q hQ_alt G, coneAdj x z)
    (c : ConeClasses Q hQ_alt G) : Submodule K (Fin n → K) where
  carrier := {y | y = 0 ∨ ∃ hy : y ∈ transvectionCone Q hQ_alt G ∧ y ≠ 0,
    Quotient.mk (coneSetoid Q hQ_alt G) ⟨y, hy⟩ = c}
  zero_mem' := Or.inl rfl
  smul_mem' a y hy := by
    by_cases ha : a = 0; · subst ha; simp
    rcases hy with rfl | ⟨hy, hmk⟩; · simp
    have hsm : a • y ∈ transvectionCone Q hQ_alt G := fun t ↦ by
      rw [formTransvectionGL_smul_left]; exact hy.1 (a ^ 2 * t)
    refine Or.inr ⟨⟨hsm, smul_ne_zero ha hy.2⟩, ?_⟩
    rw [← hmk]; obtain ⟨z, hxz⟩ := hnb ⟨y, hy⟩
    have haz : coneAdj ⟨a • y, hsm, smul_ne_zero ha hy.2⟩ z := by
      change (a • y) ⬝ᵥ (Q *ᵥ z.1) ≠ 0; rw [smul_dotProduct, smul_eq_mul]; exact mul_ne_zero ha hxz
    exact Quotient.sound (.trans _ z _ (.rel _ _ haz) (.rel _ _ (coneAdj_symm hxz)))
  add_mem' {x y} hx hy := by
    classical
    by_cases hxy0 : x + y = 0; · exact Or.inl hxy0
    rcases hx with rfl | ⟨hx, hmkx⟩; · rwa [zero_add]
    rcases hy with rfl | ⟨hy, hmky⟩; · rw [add_zero]; exact Or.inr ⟨hx, hmkx⟩
    have hxy_S : x + y ∈ transvectionCone Q hQ_alt G := by
      rcases transvectionCone_eqvGen_diam2 hGQ (Quotient.exact (hmkx.trans hmky.symm))
        with heq | hadj | ⟨z, hxz, hzy⟩
      · have hxy' : x = y := congrArg Subtype.val heq; subst hxy'; rw [← two_smul K x]
        exact fun t ↦ by rw [formTransvectionGL_smul_left]; exact hx.1 (2 ^ 2 * t)
      · exact transvectionCone_dist1 hGQ hx.1 hy.1 hadj
      · exact if hxy_o : x ⬝ᵥ (Q *ᵥ y) = 0 then
          transvectionCone_dist2 hGQ hx.1 hy.1 z.2.1 hxy_o hxz (coneAdj_symm hzy)
        else transvectionCone_dist1 hGQ hx.1 hy.1 hxy_o
    refine Or.inr ⟨⟨hxy_S, hxy0⟩, ?_⟩; obtain ⟨w, hw⟩ := hnb ⟨x + y, hxy_S, hxy0⟩
    have hsplit : x ⬝ᵥ (Q *ᵥ w.1) ≠ 0 ∨ y ⬝ᵥ (Q *ᵥ w.1) ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hw (by
        change (x + y) ⬝ᵥ (Q *ᵥ w.1) = 0; rw [add_dotProduct, hboth.1, hboth.2, add_zero])
    rcases hsplit with hxw | hyw
    · rw [← hmkx]; exact Quotient.sound (.trans _ w _ (.rel _ _ hw) (.rel _ _ (coneAdj_symm hxw)))
    · rw [← hmky]; exact Quotient.sound (.trans _ w _ (.rel _ _ hw) (.rel _ _ (coneAdj_symm hyw)))
private def coneActS₀ (hGQ : G ≤ GeneralLinearGroup.formIsometrySubgroup Q) (γ : G)
    (x : NonZeroCone Q hQ_alt G) : NonZeroCone Q hQ_alt G :=
  ⟨(γ.1 : Matrix (Fin n) (Fin n) K) *ᵥ x.1, transvectionCone_act hGQ γ.2 x.2.1, fun h0 ↦ x.2.2 <| by
    have h1 := congrArg ((↑γ.1⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ ·) h0
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] using h1⟩
private def coneActCls (hGQ : G ≤ GeneralLinearGroup.formIsometrySubgroup Q) (γ : G) :
    ConeClasses Q hQ_alt G → ConeClasses Q hQ_alt G :=
  Quotient.lift (fun x ↦ Quotient.mk (coneSetoid Q hQ_alt G) (coneActS₀ hGQ γ x)) fun _ _ h ↦
    Quotient.sound <| by
      induction h with
      | rel a b hab =>
        refine .rel _ _ ?_
        have hiso := LinearMap.BilinForm.mem_isometryGroup_iff.mp
          (mem_formIsometrySubgroup_iff_glToLinearEquiv.mp (hGQ γ.2)) a.1 b.1
        rw [glToLinearEquiv_apply, glToLinearEquiv_apply, toBilin'_apply', toBilin'_apply'] at hiso
        change ((γ.1 : Matrix (Fin n) (Fin n) K) *ᵥ a.1) ⬝ᵥ
          (Q *ᵥ ((γ.1 : Matrix (Fin n) (Fin n) K) *ᵥ b.1)) ≠ 0
        rwa [hiso]
      | refl _ => exact .refl _ | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ iha ihb => exact .trans _ _ _ iha ihb
private def conePerm (hQ_alt : (Matrix.toBilin' Q).IsAlt)
    (hGQ : G ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    G →* Equiv.Perm (ConeClasses Q hQ_alt G) :=
  have hone : ∀ c, coneActCls hGQ 1 c = c := fun c ↦ Quotient.inductionOn c fun x ↦
    congrArg (Quotient.mk _) (Subtype.ext <| one_mulVec x.1)
  have hmul : ∀ γ₁ γ₂ c, coneActCls hGQ (γ₁ * γ₂) c = coneActCls hGQ γ₁ (coneActCls hGQ γ₂ c) :=
    fun γ₁ γ₂ c ↦ Quotient.inductionOn c fun x ↦ congrArg (Quotient.mk _) (Subtype.ext <|
      (mulVec_mulVec x.1 (γ₁.1 : Matrix (Fin n) (Fin n) K) (γ₂.1 : Matrix (Fin n) (Fin n) K)).symm)
  { toFun := fun γ ↦
      ⟨coneActCls hGQ γ, coneActCls hGQ γ⁻¹, fun c ↦ by rw [← hmul, inv_mul_cancel, hone],
        fun c ↦ by rw [← hmul, mul_inv_cancel, hone]⟩
    map_one' := Equiv.ext hone, map_mul' := fun γ₁ γ₂ ↦ Equiv.ext (hmul γ₁ γ₂) }
end ConeOps
end BeukersHeckmanHelpers
section BeukersHeckmanZariskiDensity
variable {K : Type*} [Field K] [CharZero K]
private lemma card_coneClasses_eq_one_of_cyclic {d : ℕ} {f g : K[X]}
    (hprim : Polynomial.IsPrimitivePair f g) (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    {hf0 : IsUnit (f.coeff 0)} {hg0 : IsUnit (g.coeff 0)}
    {Classes : Type*} [Fintype Classes] (W : Classes → Submodule K (Fin (d + 1) → K))
    (hW_ind : iSupIndep W) (hW_sup : ⨆ c, W c = ⊤) (σ : Equiv.Perm Classes) (c₀ : Classes)
    (htrans : ∀ c, ∃ m : ℕ, (σ ^ m) c₀ = c)
    (hmapA : ∀ c, (W c).map (companion (d + 1) f).mulVecLin = W (σ c))
    (hmapB : ∀ c, (W c).map (companion (d + 1) g).mulVecLin = W (σ c)) :
    Fintype.card Classes = 1 := by
  classical
  by_contra hne1
  have hpos : 0 < Fintype.card Classes := Fintype.card_pos_iff.mpr ⟨c₀⟩
  have hex : ∃ m : ℕ, 0 < m ∧ (σ ^ m) c₀ = c₀ :=
    ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  let k := Nat.find hex; have hk : 0 < k ∧ (σ ^ k) c₀ = c₀ := Nat.find_spec hex
  have hbij : Function.Bijective (fun j : Fin k ↦ (σ ^ j.1) c₀) := by
    refine ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
    · dsimp only at hij; by_contra hne
      have hdiff : ∀ {a b : Fin k}, a.1 < b.1 → (σ ^ a.1) c₀ = (σ ^ b.1) c₀ → False :=
        fun {a b} hlt heq ↦ Nat.find_min hex (show b.1 - a.1 < k by omega)
          ⟨by omega, (σ ^ a.1).injective <| by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]⟩
      exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim (fun h ↦ hdiff h hij)
        (fun h ↦ hdiff h hij.symm)
    · have hmul : ∀ q : ℕ, (σ ^ (k * q)) c₀ = c₀ := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hk.2, ih]
      obtain ⟨m, rfl⟩ := htrans c; refine ⟨⟨m % k, Nat.mod_lt m hk.1⟩, ?_⟩
      conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  let eCls : Fin k ≃ Classes := Equiv.ofBijective _ hbij
  have hk_eq : k = Fintype.card Classes := by simpa using Fintype.card_congr eCls
  obtain ⟨k', hk'_eq⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
  let eFin : Fin (k' + 1) ≃ Classes := (finCongr hk'_eq.symm).trans eCls
  let Wfin : Fin (k' + 1) → Submodule K (Fin (d + 1) → K) := fun j ↦ W (eFin j)
  have hshift : ∀ (T : GL (Fin (d + 1)) K),
      (∀ c, (W c).map (T : Matrix _ _ K).mulVecLin = W (σ c)) →
      (∀ r : Fin k', (Wfin r.castSucc).map (glToLinearEquiv (d + 1) T).toLinearMap = Wfin r.succ) ∧
      (Wfin (Fin.last k')).map (glToLinearEquiv (d + 1) T).toLinearMap = Wfin 0 := fun T hT ↦
    ⟨fun r ↦ by
      change (W (eFin r.castSucc)).map (T : Matrix _ _ K).mulVecLin = W (eFin r.succ)
      rw [hT]; congr 1; change σ ((σ ^ r.1) c₀) = (σ ^ (r.1 + 1)) c₀
      rw [pow_succ', Equiv.Perm.mul_apply], by
      change (W (eFin (Fin.last k'))).map (T : Matrix _ _ K).mulVecLin = W (eFin 0)
      rw [hT]; congr 1; change σ ((σ ^ k') c₀) = (σ ^ 0) c₀
      rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hk'_eq, hk.2, pow_zero, Equiv.Perm.one_apply]⟩
  have hsup' : ⨆ j, Wfin j = ⊤ := by rw [← hW_sup]; exact eFin.iSup_comp
  obtain ⟨f₁, hf₁⟩ := charpoly_of_cyclic_submodules Wfin (hW_ind.comp eFin.injective) hsup'
    (glToLinearEquiv (d + 1) (companionGL d f hf0)) (hshift _ hmapA).1 (hshift _ hmapA).2
  obtain ⟨g₁, hg₁⟩ := charpoly_of_cyclic_submodules Wfin (hW_ind.comp eFin.injective) hsup'
    (glToLinearEquiv (d + 1) (companionGL d g hg0)) (hshift _ hmapB).1 (hshift _ hmapB).2
  exact hprim (k' + 1) (by omega) ⟨f₁, g₁,
    ((charpoly_mulVecLin (companion (d + 1) f)).trans (charpoly_companion hf hfdeg)) ▸ hf₁,
    ((charpoly_mulVecLin (companion (d + 1) g)).trans (charpoly_companion hg hgdeg)) ▸ hg₁⟩
/-- **Beukers–Heckman Theorem 6.5 (Subgroup Form)**: over any field `K` of characteristic zero,
`formZariskiClosure` of a primitive coprime symplectic hypergeometric group equals
`formIsometrySubgroup Q`. -/
theorem formZariskiClosure_hypergeometricGroup_eq_formIsometrySubgroup {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hprim : Polynomial.IsPrimitivePair f g)
    (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = g.coeff 0)
    {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    GeneralLinearGroup.formZariskiClosure Q
        (isUnit_of_hypergeometricGroup_le_formIsometrySubgroup hcop hf hfdeg hg hgdeg hf0 hg0
          hQ_ne hQ) (hypergeometricGroup d f g hf0 hg0) hQ =
      GeneralLinearGroup.formIsometrySubgroup Q := by
  classical
  set Γ := hypergeometricGroup d f g hf0 hg0
  have hQ_unit := isUnit_of_hypergeometricGroup_le_formIsometrySubgroup
    hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ
  have hQ_skew := transpose_eq_neg_of_hypergeometricGroup_le_formIsometrySubgroup
    hcop hf hfdeg hg hgdeg hf0 hg0 h0 hQ_ne hQ
  have hQ_alt : (Matrix.toBilin' Q).IsAlt := isAlt_toBilin'_of_transpose_eq_neg hQ_skew
  have hB_nd : (Matrix.toBilin' Q).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
      ((isUnit_iff_isUnit_det Q).mp hQ_unit).ne_zero
  have hΩ_nd : ∀ x : Fin (d + 1) → K, (∀ y, x ⬝ᵥ (Q *ᵥ y) = 0) → x = 0 := fun x hx ↦
    mulVec_injective_iff_isUnit.mpr hQ_unit ((by
      have h1 : Qᵀ *ᵥ x = 0 := by
        rw [mulVec_transpose]; exact funext fun j ↦ by
          rw [← dotProduct_single_one (x ᵥ* Q) j, ← dotProduct_mulVec]; exact hx _
      rwa [hQ_skew, neg_mulVec, neg_eq_zero] at h1 : Q *ᵥ x = 0).trans (mulVec_zero Q).symm)
  set G := GeneralLinearGroup.formZariskiClosure Q hQ_unit Γ hQ
  have hΓG : Γ ≤ G := GeneralLinearGroup.le_formZariskiClosure Q hQ_unit Γ hQ
  have hGQ : G ≤ GeneralLinearGroup.formIsometrySubgroup Q :=
    GeneralLinearGroup.formZariskiClosure_le_formIsometrySubgroup Q hQ_unit Γ hQ
  obtain ⟨c₀, hc₀_ne, hh1_eq⟩ := exists_formTransvectionGL_eq_leveltOne hcop hf hfdeg hg hgdeg
    hf0 hg0 hQ_ne hQ hQ_alt
  set u := hypergeometricReflVec d f g hf0
  have hu_S : u ∈ transvectionCone Q hQ_alt G := fun t ↦
    GeneralLinearGroup.formTransvectionGL_mem_formZariskiClosure_of_mem hQ_unit hQ_alt hQ hc₀_ne
      (hh1_eq ▸ leveltOne_mem_hypergeometricGroup d f g hf0 hg0) t
  have hfg_ne : f ≠ g := fun h ↦ Nat.succ_ne_zero d (WithBot.coe_inj.mp
    (hfdeg.symm.trans (degree_eq_zero_of_isUnit (isCoprime_self.mp (h ▸ hcop)))))
  have hu_ne : u ≠ 0 := hypergeometricReflVec_ne_zero hcop hf hfdeg hg hgdeg hf0 hg0
  have hirr : IsCompanionIrreducible (d + 1) f g :=
    (isCompanionIrreducible_iff_isCoprime_of_ne hf hfdeg hg hgdeg hfg_ne).mpr hcop
  have hspan_S : Submodule.span K (transvectionCone Q hQ_alt G) = ⊤ :=
    ((isCompanionIrreducible_iff_forall.mp hirr) _ <| by
      rw [isJointCompanionInvariant_iff_map_mulVecLin]
      exact ⟨Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr fun w hw ↦
          Submodule.subset_span (transvectionCone_act hGQ
            (hΓG (companionGL_left_mem_hypergeometricGroup d f g hf0 hg0)) hw)),
        Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr fun w hw ↦
          Submodule.subset_span (transvectionCone_act hGQ
            (hΓG (companionGL_right_mem_hypergeometricGroup d f g hf0 hg0)) hw))⟩).resolve_left
      fun hbot ↦ hu_ne ((Submodule.eq_bot_iff _).mp hbot u (Submodule.subset_span hu_S))
  have hnb : ∀ x : NonZeroCone Q hQ_alt G, ∃ z : NonZeroCone Q hQ_alt G, coneAdj x z := fun x ↦ by
    by_contra h; push Not at h
    have htop := hspan_S ▸ Submodule.span_le.mpr (show transvectionCone Q hQ_alt G ⊆
        (LinearMap.ker (Matrix.toBilin' Q x.1) : Set (Fin (d + 1) → K)) from fun w hw ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker, toBilin'_apply']
      exact if hw0 : w = 0 then by simp [hw0] else not_not.mp (h ⟨w, hw, hw0⟩))
    exact x.2.2 (hΩ_nd x.1 fun y ↦ by
      have hy := htop (Submodule.mem_top (x := y)); rwa [LinearMap.mem_ker, toBilin'_apply'] at hy)
  let W := coneSubmodule hGQ hnb
  have hW_ne_bot : ∀ c, W c ≠ ⊥ := fun c ↦ Quotient.inductionOn c fun x hbot ↦
    x.2.2 <| (Submodule.mem_bot K).mp (hbot ▸ (Or.inr ⟨x.2, rfl⟩ : x.1 ∈ W _))
  have hW_orth : ∀ {c₁ c₂}, c₁ ≠ c₂ → ∀ x ∈ W c₁, ∀ y ∈ W c₂, x ⬝ᵥ (Q *ᵥ y) = 0 := by
    rintro c₁ c₂ hne x (rfl | ⟨hx, hmkx⟩) y (rfl | ⟨hy, hmky⟩) <;> try simp
    by_contra hnz
    exact hne (hmkx.symm.trans ((Quotient.sound (Relation.EqvGen.rel _ _ hnz)).trans hmky))
  have hW_sup : ⨆ c, W c = ⊤ := by
    rw [eq_top_iff, ← hspan_S, Submodule.span_le]; intro x hx
    exact if hx0 : x = 0 then hx0 ▸ Submodule.zero_mem _ else
      Submodule.mem_iSup_of_mem (Quotient.mk (coneSetoid Q hQ_alt G) ⟨x, hx, hx0⟩)
        (Or.inr ⟨⟨hx, hx0⟩, rfl⟩)
  have hW_ind : iSupIndep W := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro t f' hf' hsum c hc
    refine hΩ_nd (f' c) fun y ↦ ?_
    have hle : (⨆ c', W c') ≤ LinearMap.ker (Matrix.toBilin' Q (f' c)) := iSup_le fun c' y' hy' ↦ by
      rw [LinearMap.mem_ker, toBilin'_apply']
      by_cases hcc : c = c'
      · subst hcc
        have h0 : ∑ c'' ∈ t, f' c'' ⬝ᵥ (Q *ᵥ y') = 0 := by
          rw [← show (∑ c'' ∈ t, f' c'') ⬝ᵥ (Q *ᵥ y') = ∑ c'' ∈ t, f' c'' ⬝ᵥ (Q *ᵥ y') by
            simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm],
            hsum, zero_dotProduct]
        rwa [Finset.sum_eq_single c (fun c'' hc'' hne ↦
          hW_orth hne (f' c'') (hf' c'' hc'') y' hy') (fun hc' ↦ absurd hc hc')] at h0
      · exact hW_orth hcc (f' c) (hf' c hc) y' hy'
    have hy := (hW_sup ▸ hle) (Submodule.mem_top (x := y))
    rwa [LinearMap.mem_ker, toBilin'_apply'] at hy
  let : Fintype (ConeClasses Q hQ_alt G) := @Fintype.ofEquiv _ _
    hW_ind.fintypeNeBotOfFiniteDimensional
    ⟨Subtype.val, fun c ↦ ⟨c, hW_ne_bot c⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  set π := conePerm hQ_alt hGQ
  have hW_map : ∀ (γ : G) (c : ConeClasses Q hQ_alt G),
      (W c).map (γ.1 : Matrix _ _ K).mulVecLin = W (π γ c) := fun γ c ↦
    le_antisymm (by rintro _ ⟨x, rfl | ⟨hx, rfl⟩, rfl⟩; · simp
                    exact Or.inr ⟨(coneActS₀ hGQ γ ⟨x, hx⟩).2, rfl⟩)
      fun y hy ↦ ⟨(↑γ.1⁻¹ : Matrix _ _ K) *ᵥ y, by
        have hy' : (↑γ.1⁻¹ : Matrix _ _ K) *ᵥ y ∈ W (π γ⁻¹ (π γ c)) := by
          rcases hy with rfl | ⟨hy, hmk⟩; · simp
          exact Or.inr ⟨(coneActS₀ hGQ γ⁻¹ ⟨y, hy⟩).2, by rw [← hmk]; rfl⟩
        rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Equiv.Perm.one_apply] at hy', by simp [mulVec_mulVec]⟩
  let Ag : G := ⟨companionGL d f hf0, hΓG (companionGL_left_mem_hypergeometricGroup d f g hf0 hg0)⟩
  let Bg : G := ⟨companionGL d g hg0, hΓG (companionGL_right_mem_hypergeometricGroup d f g hf0 hg0)⟩
  let H1g : G := ⟨leveltOne d f g hf0 hg0, hΓG (leveltOne_mem_hypergeometricGroup d f g hf0 hg0)⟩
  let c₀_cls : ConeClasses Q hQ_alt G := Quotient.mk (coneSetoid Q hQ_alt G) ⟨u, hu_S, hu_ne⟩
  have hH1_fix : π H1g = 1 := by
    ext c; induction c using Quotient.inductionOn with
    | h x =>
      have hact_x : (H1g.1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) *ᵥ x.1 =
          x.1 + (c₀ * (u ⬝ᵥ (Q *ᵥ x.1))) • u := by
        change (leveltOne d f g hf0 hg0 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) *ᵥ x.1 = _
        rw [hh1_eq, coe_formTransvectionGL, formTransvection_mulVec]
      by_cases hux : u ⬝ᵥ (Q *ᵥ x.1) = 0
      · exact congrArg (Quotient.mk _) (Subtype.ext (by
          change (H1g.1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) *ᵥ x.1 = x.1; simp [hact_x, hux]))
      · have hx_u : Quotient.mk (coneSetoid Q hQ_alt G) x = c₀_cls :=
          Quotient.sound (Relation.EqvGen.rel _ _ (coneAdj_symm (x := ⟨u, hu_S, hu_ne⟩) hux))
        have hmem_W : (coneActS₀ hGQ H1g x).1 ∈ W c₀_cls := by
          change (H1g.1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) *ᵥ x.1 ∈ _; rw [hact_x]
          exact Submodule.add_mem _ (Or.inr ⟨x.2, hx_u⟩)
            (Submodule.smul_mem _ _ (Or.inr ⟨⟨hu_S, hu_ne⟩, rfl⟩))
        rcases hmem_W with h0 | ⟨_, hmk⟩
        · exact absurd h0 (coneActS₀ hGQ H1g x).2.2
        · exact hmk.trans hx_u.symm
  have hAB_perm : π Bg = π Ag := by
    rw [show Bg = Ag * H1g from Subtype.ext (by
      change companionGL d g hg0 = companionGL d f hf0 * leveltOne d f g hf0 hg0
      rw [leveltOne_def, mul_inv_cancel_left]), map_mul, hH1_fix, mul_one]
  set σ := π Ag
  have htrans : ∀ c, ∃ m : ℕ, (σ ^ m) c₀_cls = c := by
    let O : Set (ConeClasses Q hQ_alt G) := {c | ∃ m : ℕ, (σ ^ m) c₀_cls = c}
    let U : Submodule K (Fin (d + 1) → K) := ⨆ c ∈ O, W c
    have hU_inv : IsJointCompanionInvariant (d + 1) f g U := by
      rw [isJointCompanionInvariant_iff_map_mulVecLin]
      have hmap_le : ∀ (γ : G), π γ = σ → U.map (γ.1 : Matrix _ _ K).mulVecLin ≤ U := fun γ hγ ↦ by
        simp only [U, Submodule.map_iSup]; refine iSup₂_le fun c ⟨m, hm⟩ ↦ ?_; rw [hW_map γ c, hγ]
        exact le_iSup₂_of_le (σ c) ⟨m + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hm]⟩ le_rfl
      exact ⟨hmap_le Ag rfl, hmap_le Bg hAB_perm⟩
    have hU_top : U = ⊤ := ((isCompanionIrreducible_iff_forall.mp hirr) U hU_inv).resolve_left
      fun hbot ↦ hW_ne_bot c₀_cls <| le_bot_iff.mp (hbot ▸ le_iSup₂_of_le c₀_cls ⟨0, rfl⟩ le_rfl)
    intro c; by_contra hcO
    exact hW_ne_bot c <| (Submodule.eq_bot_iff _).mpr fun x hx ↦ hΩ_nd x fun y ↦ by
      have hle : U ≤ LinearMap.ker (Matrix.toBilin' Q x) := iSup₂_le fun c' hc' z hz ↦ by
        rw [LinearMap.mem_ker, toBilin'_apply']
        exact hW_orth (c₁ := c) (c₂ := c') (fun h ↦ hcO (h ▸ hc')) x hx z hz
      have hy := (hU_top ▸ hle) (Submodule.mem_top (x := y))
      rwa [LinearMap.mem_ker, toBilin'_apply'] at hy
  have hcard_one : Fintype.card (ConeClasses Q hQ_alt G) = 1 :=
    card_coneClasses_eq_one_of_cyclic hprim hf hfdeg hg hgdeg (hf0 := hf0) (hg0 := hg0)
      W hW_ind hW_sup σ c₀_cls htrans (hW_map Ag) (fun c ↦ (hW_map Bg c).trans (by rw [hAB_perm]))
  have hS_univ : ∀ w : Fin (d + 1) → K, w ∈ transvectionCone Q hQ_alt G := by
    have := Fintype.card_le_one_iff_subsingleton.mp hcard_one.le
    have hW_top : W c₀_cls = ⊤ := hW_sup ▸
      le_antisymm (le_iSup W c₀_cls) (iSup_le fun c ↦ by rw [Subsingleton.elim c c₀_cls])
    intro w; rcases (hW_top.symm ▸ Submodule.mem_top : w ∈ W c₀_cls) with rfl | ⟨hw, _⟩
    · exact fun t ↦ by rw [formTransvectionGL_zero_left]; exact one_mem G
    · exact hw.1
  refine le_antisymm hGQ fun γ hγ ↦ ?_
  have htr_le : hQ_alt.transvectionSubgroup ≤ G.map (glToLinearEquiv (d + 1)).toMonoidHom := by
    rw [LinearMap.BilinForm.transvectionSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨v, c, rfl⟩; exact ⟨formTransvectionGL Q hQ_alt v c, hS_univ v c,
      glToLinearEquiv_formTransvectionGL hQ_alt v c⟩
  have hγ_iso := mem_formIsometrySubgroup_iff_glToLinearEquiv.mp hγ
  rw [← LinearMap.BilinForm.transvectionSubgroup_eq_isometryGroup hQ_alt hB_nd] at hγ_iso
  obtain ⟨γ', hγ'_G, hγ'_eq⟩ := htr_le hγ_iso
  exact (glToLinearEquiv (d + 1)).injective hγ'_eq ▸ hγ'_G
/-- **Beukers–Heckman Theorem 6.5 (Zariski Density)**: over any field `K` of characteristic zero,
every primitive coprime symplectic hypergeometric monodromy group is Zariski-dense in
`formIsometrySubgroup Q`. -/
theorem isZariskiDenseIn_formIsometrySubgroup_of_isPrimitivePair {d : ℕ} {f g : K[X]}
    (hcop : IsCoprime f g) (hprim : Polynomial.IsPrimitivePair f g)
    (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = g.coeff 0)
    {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    IsZariskiDenseIn
      (Units.val '' (hypergeometricGroup d f g hf0 hg0 : Set (GL (Fin (d + 1)) K)))
      (Units.val '' (GeneralLinearGroup.formIsometrySubgroup Q : Set (GL (Fin (d + 1)) K))) := by
  rw [← GeneralLinearGroup.formZariskiClosure_eq_formIsometrySubgroup_iff_isZariskiDenseIn Q
    (isUnit_of_hypergeometricGroup_le_formIsometrySubgroup hcop hf hfdeg hg hgdeg hf0 hg0 hQ_ne hQ)
    (hypergeometricGroup d f g hf0 hg0) hQ]
  exact formZariskiClosure_hypergeometricGroup_eq_formIsometrySubgroup hcop hprim hf hfdeg hg hgdeg
    hf0 hg0 h0 hQ_ne hQ
/-- Integer specialization of Beukers–Heckman Theorem 6.5 over `ℚ`. -/
theorem isZariskiDenseIn_formIsometrySubgroup_rat_of_int {d : ℕ} {f g : ℤ[X]}
    (hcop : IsCoprime (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    (hprim : Polynomial.IsPrimitivePair f g)
    (hf : f.Monic) (hfdeg : f.degree = (d + 1 : ℕ))
    (hg : g.Monic) (hgdeg : g.degree = (d + 1 : ℕ))
    (hf0 : IsUnit (f.coeff 0)) (hg0 : IsUnit (g.coeff 0)) (h0 : f.coeff 0 = g.coeff 0)
    {Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hQ_ne : Q ≠ 0)
    (hQ : hypergeometricGroup d f g hf0 hg0 ≤ GeneralLinearGroup.formIsometrySubgroup Q) :
    IsZariskiDenseIn
      (Units.val '' (hypergeometricGroup d (f.map (Int.castRingHom ℚ))
        (g.map (Int.castRingHom ℚ))
        (coeff_map (Int.castRingHom ℚ) 0 ▸ hf0.map (Int.castRingHom ℚ))
        (coeff_map (Int.castRingHom ℚ) 0 ▸ hg0.map (Int.castRingHom ℚ)) :
        Set (GL (Fin (d + 1)) ℚ)))
      (Units.val '' (GeneralLinearGroup.formIsometrySubgroup (Q.map (Int.castRingHom ℚ)) :
        Set (GL (Fin (d + 1)) ℚ))) := by
  let φ := Int.castRingHom ℚ
  have hdegQ : ∀ {p : ℤ[X]}, p.Monic → p.degree = (d + 1 : ℕ) → (p.map φ).degree = (d + 1 : ℕ) :=
    fun hp hd ↦ by rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by simp [hp.leadingCoeff]), hd]
  have hQ_neQ : Q.map φ ≠ 0 := fun h0' ↦ hQ_ne <| Matrix.map_injective (Int.cast_injective (α := ℚ))
    (h0'.trans (Matrix.map_zero φ (map_zero _)).symm)
  obtain ⟨hQf, hQg⟩ := (hypergeometricGroup_le_formIsometrySubgroup_iff hf0 hg0).mp hQ
  have hlift : ∀ {p : ℤ[X]} (hp0 : IsUnit (p.coeff 0)),
      companionGL d p hp0 ∈ GeneralLinearGroup.formIsometrySubgroup Q →
      companionGL d (p.map φ) (coeff_map φ 0 ▸ hp0.map φ) ∈
        GeneralLinearGroup.formIsometrySubgroup (Q.map φ) := fun {p} hp0 hmem ↦ by
    have hm := GeneralLinearGroup.map_mem_formIsometrySubgroup φ hmem
    have hcoe : (GeneralLinearGroup.map φ (companionGL d p hp0) : Matrix _ _ ℚ) =
        companion (d + 1) (p.map φ) := by
      rw [← companion_map]; ext i j; exact GeneralLinearGroup.map_apply _ i j _
    rw [GeneralLinearGroup.mem_formIsometrySubgroup_iff] at hm ⊢
    simpa only [coe_companionGL, hcoe] using hm
  exact isZariskiDenseIn_formIsometrySubgroup_of_isPrimitivePair hcop
    (hprim.map_of_injective (Int.cast_injective (α := ℚ)))
    (hf.map _) (hdegQ hf hfdeg) (hg.map _) (hdegQ hg hgdeg) _ _ (by rw [coeff_map, coeff_map, h0])
    hQ_neQ ((hypergeometricGroup_le_formIsometrySubgroup_iff _ _).mpr
      ⟨hlift hf0 hQf, hlift hg0 hQg⟩)
end BeukersHeckmanZariskiDensity

/-! ### Concrete separation witnesses -/

section Witnesses
/-- Positive witness: `((X - 1) ^ 4, cyclotomic 5 ℤ)` is primitive over `ℤ`. -/
theorem isPrimitivePair_quinticMirror_int :
    Polynomial.IsPrimitivePair ((X - 1 : ℤ[X]) ^ 4) (Polynomial.cyclotomic 5 ℤ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; rw [Polynomial.isPrimitivePair_iff_exists_coeff_ne_zero]
  refine fun k hk ↦ ⟨1, Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one (by omega), Or.inr ?_⟩
  rw [Polynomial.cyclotomic_prime]; norm_num [Finset.sum_range_succ, coeff_one, coeff_X_pow]
/-- Negative witness: `(X ^ 2 - 1, X ^ 2 + 1)` is not primitive over any commutative ring. -/
theorem not_isPrimitivePair_X_sq_sub_one_add_one {R : Type*} [CommRing R] :
    ¬ Polynomial.IsPrimitivePair (X ^ 2 - 1 : R[X]) (X ^ 2 + 1 : R[X]) := fun h ↦
  h 2 le_rfl ⟨X - 1, X + 1, by simp, by simp⟩
/-- Positive Zariski-density witness: the quintic mirror monodromy group over `ℚ` is Zariski-dense
in `formIsometrySubgroup Q`. -/
theorem exists_isZariskiDenseIn_quinticMirror_rat :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℚ, Q ≠ 0 ∧
      hypergeometricGroup 3 ((X - 1 : ℚ[X]) ^ 4) (Polynomial.cyclotomic 5 ℚ)
          (isUnit_X_sub_one_pow_coeff_zero 4) (isUnit_cyclotomic_coeff_zero (by decide)) ≤
        GeneralLinearGroup.formIsometrySubgroup Q ∧
      IsZariskiDenseIn
        (Units.val '' (hypergeometricGroup 3 ((X - 1 : ℚ[X]) ^ 4) (Polynomial.cyclotomic 5 ℚ)
          (isUnit_X_sub_one_pow_coeff_zero 4) (isUnit_cyclotomic_coeff_zero (by decide)) :
          Set (GL (Fin 4) ℚ)))
        (Units.val '' (GeneralLinearGroup.formIsometrySubgroup Q : Set (GL (Fin 4) ℚ))) := by
  obtain ⟨Q, hQ_ne, hQ⟩ := exists_ne_zero_invariant_form_quinticMirror_rat
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have hx1 : (X - 1 : ℚ[X]) = X - C 1 := by rw [map_one]
  have hf : ((X - 1 : ℚ[X]) ^ 4).Monic := hx1 ▸ (monic_X_sub_C (1 : ℚ)).pow 4
  have hfdeg : ((X - 1 : ℚ[X]) ^ 4).degree = (3 + 1 : ℕ) := by
    rw [hx1, degree_pow, degree_X_sub_C]; rfl
  have hg : (Polynomial.cyclotomic 5 ℚ).Monic := Polynomial.cyclotomic.monic 5 ℚ
  have hgdeg : (Polynomial.cyclotomic 5 ℚ).degree = (3 + 1 : ℕ) := by rw [degree_cyclotomic]; decide
  have hne : ((X - 1 : ℚ[X]) ^ 4) ≠ Polynomial.cyclotomic 5 ℚ := fun heq ↦ by
    have hev := congrArg (Polynomial.eval 1) heq; rw [Polynomial.cyclotomic_prime ℚ 5] at hev
    norm_num [Finset.sum_range_succ, eval_pow, eval_sub, eval_X, eval_one] at hev
  have hprim : Polynomial.IsPrimitivePair ((X - 1 : ℚ[X]) ^ 4) (Polynomial.cyclotomic 5 ℚ) := by
    simpa [Polynomial.map_cyclotomic] using isPrimitivePair_quinticMirror_int.map_of_injective
      (φ := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  exact ⟨Q, hQ_ne, hQ, isZariskiDenseIn_formIsometrySubgroup_of_isPrimitivePair
    ((isCompanionIrreducible_iff_isCoprime_of_ne hf hfdeg hg hgdeg hne).mp
      isCompanionIrreducible_quinticMirror_rat) hprim hf hfdeg hg hgdeg _ _ (by
      rw [Polynomial.cyclotomic_prime ℚ 5,
        show ((X - 1 : ℚ[X]) ^ 4) = X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 4 * X + 1 by ring]
      simp [Finset.sum_range_succ, coeff_X_pow]) hQ_ne hQ⟩
/-- Negative Zariski-density witness: `⊥` is not Zariski-dense in
`formIsometrySubgroup (TauCeti.JFin 1 ℚ)`. -/
theorem not_isZariskiDenseIn_formIsometrySubgroup_bot :
    ¬ IsZariskiDenseIn
      (Units.val '' ((⊥ : Subgroup (GL (Fin 2) ℚ)) : Set (GL (Fin 2) ℚ)))
      (Units.val '' (GeneralLinearGroup.formIsometrySubgroup (TauCeti.JFin 1 ℚ) :
        Set (GL (Fin 2) ℚ))) := fun hd ↦ by
  have hJ_alt := isAlt_toBilin'_of_transpose_eq_neg (TauCeti.JFin_transpose 1 ℚ)
  let Tgl := formTransvectionGL (TauCeti.JFin 1 ℚ) hJ_alt (Pi.single 0 1) 1
  have h0 := hd (MvPolynomial.X ((0 : Fin 2), (1 : Fin 2))) (by
      rintro _ ⟨g, hg, rfl⟩; rw [SetLike.mem_coe, Subgroup.mem_bot] at hg; subst hg; simp) Tgl
    ⟨Tgl, formTransvectionGL_mem_formIsometrySubgroup _ hJ_alt _ 1, rfl⟩
  simp only [Tgl, MvPolynomial.eval_X, coe_formTransvectionGL, formTransvection_def,
    Matrix.add_apply, Matrix.one_apply, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte,
    one_smul, vecMulVec_apply, Pi.single_eq_same, single_vecMul, one_mul, zero_add,
    TauCeti.JFin_eq_submatrix] at h0
  have h1 : (Matrix.J (Fin 1) ℚ) (finSumFinEquiv.symm 0) (finSumFinEquiv.symm 1) = 0 := h0
  rw [show finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 from rfl,
    show finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 from rfl] at h1; simp [Matrix.J] at h1
end Witnesses
end Matrix
