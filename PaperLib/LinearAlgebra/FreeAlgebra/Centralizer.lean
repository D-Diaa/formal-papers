module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import PaperLib.LinearAlgebra.FreeAlgebra.AugmentedFiltration.Coordinates
public import PaperLib.RingTheory.Groebner.WordReduction
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.Lie.Derivation.LocallyNilpotent
public import TauCeti.Algebra.Lie.Derivation.Quotient
public import TauCeti.LinearAlgebra.End.Exp

import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.FreeMonoid.Antidiagonal
import TauCeti.Data.Nat.Choose.Cast

/-!
# Locally Nilpotent Associative Derivations, `DegLex` Leading Words, and Generator Centralizers

1. **Locally nilpotent derivations and noncommutative Taylor exponentials**
   (`DerivationLieAlgebra`): local nilpotence `IsLocallyNilpotent`, closure properties,
   quotient descent, noncommutative general and divided Leibniz rules, and the Taylor exponential
   automorphism `taylorExp` (and `taylorExpOfRatModule`) with quotient intertwining `mk_taylorExp`.
2. **Word support and length-lexicographic (`DegLex`) leading words** (`FreeAlgebra`): finite word
   support `support`, `DegLex`-degree `degLexDeg`, leading word `leadingWord`, and leading
   coefficient `leadingCoeff`, with subtraction dominance and product multiplicativity.
3. **Generator centralizers and locally nilpotent inner derivations** (`FreeAlgebra`): generator
   centralizer `Subalgebra.centralizer R {ι R i} = Algebra.adjoin R {ι R i}` (`≃ₐ[R] Polynomial R`),
   trivial center `center_eq_bot`, and characterization `isLocallyNilpotent_innerDerivation_iff`.

## Main declarations

- `DerivationLieAlgebra`: `IsLocallyNilpotent`, `isLocallyNilpotent_iff_mem_adjoin`,
  `isLocallyNilpotent_derivationEquiv_iff`, `isLocallyNilpotent_congr_iff`,
  `IsLocallyNilpotent.quotient`, `inv_factorial_smul_pow_apply_mul`,
  `taylorExpOfRatModule`, `taylorExp`, `mk_taylorExp`,
  `exists_matrix_innerDerivation_isLocallyNilpotent_ne_zero`.
- `FreeAlgebra`: `support`, `degLexDeg`, `leadingWord`, `leadingCoeff`,
  `leadingWord_sub_of_degLexDeg_lt`, `leadingCoeff_sub_of_degLexDeg_lt`, `leadingWord_mul`,
  `leadingCoeff_mul`, `commute_ι_iff_mem_adjoin`, `centralizer_singleton_ι`, `aeval_ι_injective`,
  `adjoinIotaAlgEquivPolynomial`, `adjoin_ι_inf_adjoin_ι_eq_bot`, `center_eq_bot`,
  `isLocallyNilpotent_innerDerivation_iff`,
  `innerDerivation_ι_unit_isLocallyNilpotent_and_notMem_bot`,
  `not_isLocallyNilpotent_innerDerivation_ι_fin_two`.
-/

public section

/-! ### 1. Locally nilpotent derivations and noncommutative Taylor exponentials -/

namespace DerivationLieAlgebra
open TauCeti (derivationLieAlgebra)
open TauCeti.derivationLieAlgebra
  (apply_one_eq_zero exists_pow_apply_eq_zero_of_mem_adjoin leibniz pow_apply_mul_eq_zero)

section LocallyNilpotent

variable {R A B : Type*} [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
  [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

/-- A derivation `D : TauCeti.derivationLieAlgebra R A` is locally nilpotent if every `a : A` is
annihilated by some power of `(D : Module.End R A)`. -/
@[expose] def IsLocallyNilpotent (D : derivationLieAlgebra R A) : Prop :=
  ∀ a : A, ∃ n : ℕ, ((D : Module.End R A) ^ n) a = 0

/-- Definitional unfolding of `IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_def (D : derivationLieAlgebra R A) :
    IsLocallyNilpotent D = ∀ a : A, ∃ n : ℕ, ((D : Module.End R A) ^ n) a = 0 := (rfl)

theorem isLocallyNilpotent_iff (D : derivationLieAlgebra R A) :
    IsLocallyNilpotent D ↔ ∀ a : A, ∃ n : ℕ, ((D : Module.End R A) ^ n) a = 0 := Iff.rfl

/-- The zero derivation is locally nilpotent. -/
@[simp] theorem isLocallyNilpotent_zero : IsLocallyNilpotent (0 : derivationLieAlgebra R A) :=
  fun _ ↦ ⟨1, by simp⟩

/-- Negating a locally nilpotent derivation preserves local nilpotence. -/
theorem IsLocallyNilpotent.neg {D : derivationLieAlgebra R A} (hD : IsLocallyNilpotent D) :
    IsLocallyNilpotent (-D) := fun a ↦ (hD a).imp fun n hn ↦ by
  change ((-(D : Module.End R A)) ^ n) a = 0; rwa [Module.End.neg_pow_apply_eq_zero_iff]

/-- Scaling a locally nilpotent derivation by `r : R` preserves local nilpotence. -/
theorem IsLocallyNilpotent.smul {D : derivationLieAlgebra R A} (hD : IsLocallyNilpotent D)
    (r : R) : IsLocallyNilpotent (r • D) := fun a ↦ (hD a).imp fun n hn ↦ by
  change ((r • (D : Module.End R A)) ^ n) a = 0; rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]

private lemma congr_pow_apply (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y)
    (D : derivationLieAlgebra R A) (n : ℕ) (b : B) :
    ((TauCeti.derivationLieAlgebraCongr e he D : Module.End R B) ^ n) b =
      e (((D : Module.End R A) ^ n) (e.symm b)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, TauCeti.derivationLieAlgebraCongr_apply,
      e.symm_apply_apply, ← _root_.mul_apply_eq_comp, ← pow_succ']

/-- Conjugation by a multiplicative `R`-linear equivalence preserves and reflects local
nilpotence. -/
@[simp] theorem isLocallyNilpotent_congr_iff (e : A ≃ₗ[R] B)
    (he : ∀ x y : A, e (x * y) = e x * e y) (D : derivationLieAlgebra R A) :
    IsLocallyNilpotent (TauCeti.derivationLieAlgebraCongr e he D) ↔ IsLocallyNilpotent D := by
  refine ⟨fun h a ↦ ?_, fun h b ↦ (h (e.symm b)).imp fun _ hn ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h (e a); rw [congr_pow_apply, e.symm_apply_apply] at hn
    exact ⟨n, e.injective (hn.trans (map_zero e).symm)⟩
  · rw [congr_pow_apply, hn, map_zero]

private theorem pow_apply_mul (D : derivationLieAlgebra R A) (n : ℕ) (x y : A) :
    ((D : Module.End R A) ^ n) (x * y) =
      ∑ ij ∈ Finset.antidiagonal n,
        n.choose ij.1 • (((D : Module.End R A) ^ ij.1) x * ((D : Module.End R A) ^ ij.2) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j ↦ ((D : Module.End R A) ^ i) x * ((D : Module.End R A) ^ j) y) n]
    simp only [pow_succ', _root_.mul_apply_eq_comp, ih, map_sum, map_nsmul, leibniz,
      nsmul_add, Finset.sum_add_distrib]
    rw [add_comm, add_left_cancel_iff]
    exact Finset.sum_congr rfl fun ij hij ↦ by
      rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hij).symm]

end LocallyNilpotent

section Associative

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A derivation of a unital associative `R`-algebra `A` is locally nilpotent iff every element of
a generating set `s` (`Algebra.adjoin R s = ⊤`) is annihilated by some power of `D`. -/
theorem isLocallyNilpotent_iff_mem_adjoin (D : derivationLieAlgebra R A) {s : Set A}
    (hs : Algebra.adjoin R s = ⊤) :
    IsLocallyNilpotent D ↔ ∀ x ∈ s, ∃ n : ℕ, ((D : Module.End R A) ^ n) x = 0 :=
  ⟨fun h x _ ↦ h x, fun h _ ↦ exists_pow_apply_eq_zero_of_mem_adjoin D h (hs ▸ Algebra.mem_top)⟩

private lemma quotientHom_pow_apply {I : Ideal A} [I.IsTwoSided]
    (D : TauCeti.stableDerivations R (I.restrictScalars R)) (n : ℕ) (x : A) :
    ((TauCeti.derivationQuotientHom R I D : Module.End R (A ⧸ I)) ^ n) (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk I ((((D : derivationLieAlgebra R A) : Module.End R A) ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, TauCeti.derivationQuotientHom_apply_mk]
    congr 1; rw [← _root_.mul_apply_eq_comp, ← pow_succ']

/-- Descending a locally nilpotent derivation along a stable two-sided ideal `I` produces a locally
nilpotent derivation on `A ⧸ I`. -/
theorem IsLocallyNilpotent.quotient {I : Ideal A} [I.IsTwoSided]
    {D : TauCeti.stableDerivations R (I.restrictScalars R)}
    (hD : IsLocallyNilpotent (D : derivationLieAlgebra R A)) :
    IsLocallyNilpotent (TauCeti.derivationQuotientHom R I D) := fun q ↦ by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact (hD x).imp fun _ hn ↦ by rw [quotientHom_pow_apply, hn, map_zero]

/-- Under `TauCeti.derivationEquivDerivationLieAlgebra`, local nilpotence in
`TauCeti.derivationLieAlgebra R B` agrees with `Derivation.IsLocallyNilpotent`. -/
@[simp] theorem isLocallyNilpotent_derivationEquiv_iff {B : Type*} [CommRing B] [Algebra R B]
    (D : Derivation R B B) :
    IsLocallyNilpotent (TauCeti.derivationEquivDerivationLieAlgebra D) ↔ D.IsLocallyNilpotent := by
  have hpow : ∀ (n : ℕ) (b : B),
      ((TauCeti.derivationEquivDerivationLieAlgebra D : Module.End R B) ^ n) b = (⇑D)^[n] b := by
    intro n b; induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, ih,
        TauCeti.derivationEquivDerivationLieAlgebra_apply, Function.iterate_succ_apply']
  simp_rw [isLocallyNilpotent_iff, Derivation.isLocallyNilpotent_iff, hpow]

/-- Noncommutative divided Leibniz rule for powers of a derivation `D`. -/
theorem inv_factorial_smul_pow_apply_mul [Module ℚ A] (D : derivationLieAlgebra R A) (n : ℕ)
    (x y : A) :
    (n.factorial : ℚ)⁻¹ • ((D : Module.End R A) ^ n) (x * y) =
      ∑ ij ∈ Finset.antidiagonal n,
        ((ij.1.factorial : ℚ)⁻¹ • ((D : Module.End R A) ^ ij.1) x) *
          ((ij.2.factorial : ℚ)⁻¹ • ((D : Module.End R A) ^ ij.2) y) := by
  rw [pow_apply_mul, Finset.smul_sum]; refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    Nat.inv_factorial_mul_choose n ij.1 ij.2 (Finset.mem_antidiagonal.mp hij)]

/-- `Module.End.locallyNilpotentExp` of a derivation fixes `1`. -/
theorem locallyNilpotentExp_map_one [Module ℚ A] (D : derivationLieAlgebra R A)
    (hD : IsLocallyNilpotent D) :
    Module.End.locallyNilpotentExp (D : Module.End R A) hD 1 = 1 := by
  rw [Module.End.locallyNilpotentExp_apply_eq_sum (D : Module.End R A) hD (k := 1)
    (by simp [apply_one_eq_zero])]; simp

/-- `Module.End.locallyNilpotentExp` of a derivation preserves multiplication. -/
theorem locallyNilpotentExp_map_mul [Module ℚ A] (D : derivationLieAlgebra R A)
    (hD : IsLocallyNilpotent D) (x y : A) :
    Module.End.locallyNilpotentExp (D : Module.End R A) hD (x * y) =
      Module.End.locallyNilpotentExp (D : Module.End R A) hD x *
        Module.End.locallyNilpotentExp (D : Module.End R A) hD y := by
  obtain ⟨n, hx⟩ := hD x; obtain ⟨m, hy⟩ := hD y
  have hx' := Module.End.pow_map_zero_of_le (le_max_left n m) hx
  have hy' := Module.End.pow_map_zero_of_le (le_max_right n m) hy
  rw [Module.End.locallyNilpotentExp_apply_eq_sum _ hD (pow_apply_mul_eq_zero D hx' hy'),
    Module.End.locallyNilpotentExp_apply_eq_sum _ hD hx',
    Module.End.locallyNilpotentExp_apply_eq_sum _ hD hy', Finset.sum_mul_sum]
  simp_rw [inv_factorial_smul_pow_apply_mul]
  refine TauCeti.sum_range_add_antidiagonal_of_support (max n m) (max n m)
    (fun ij ↦ ((ij.1.factorial : ℚ)⁻¹ • ((D : Module.End R A) ^ ij.1) x) *
      ((ij.2.factorial : ℚ)⁻¹ • ((D : Module.End R A) ^ ij.2) y)) fun i j hij ↦ ?_
  rcases hij with hi | hj
  · rw [Module.End.pow_map_zero_of_le hi hx', smul_zero, zero_mul]
  · rw [Module.End.pow_map_zero_of_le hj hy', smul_zero, mul_zero]

/-- Noncommutative Taylor exponential of a locally nilpotent derivation under `[Module ℚ A]`. -/
noncomputable def taylorExpOfRatModule [Module ℚ A] (D : derivationLieAlgebra R A)
    (hD : IsLocallyNilpotent D) : A ≃ₐ[R] A :=
  AlgEquiv.ofLinearEquiv (Module.End.locallyNilpotentExp (D : Module.End R A) hD)
    (locallyNilpotentExp_map_one D hD) (locallyNilpotentExp_map_mul D hD)

@[simp] theorem taylorExpOfRatModule_toLinearEquiv [Module ℚ A] (D : derivationLieAlgebra R A)
    (hD : IsLocallyNilpotent D) :
    (taylorExpOfRatModule D hD).toLinearEquiv =
      Module.End.locallyNilpotentExp (D : Module.End R A) hD := (rfl)

end Associative

section TaylorExp

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]

/-- Noncommutative Taylor exponential `a ↦ ∑ (i!)⁻¹ • Dⁱ a` of a locally nilpotent derivation over
a commutative `ℚ`-algebra `R` (including any characteristic-zero field `K`), as `A ≃ₐ[R] A`. -/
noncomputable def taylorExp (D : derivationLieAlgebra R A) (hD : IsLocallyNilpotent D) :
    A ≃ₐ[R] A :=
  let _ : Module ℚ A := Module.compHom A (algebraMap ℚ R); taylorExpOfRatModule D hD

/-- When `[Module ℚ A]` is in scope, `taylorExp` agrees with `taylorExpOfRatModule`. -/
theorem taylorExp_eq_taylorExpOfRatModule [Module ℚ A] (D : derivationLieAlgebra R A)
    (hD : IsLocallyNilpotent D) : taylorExp D hD = taylorExpOfRatModule D hD :=
  congrArg (fun m : Module ℚ A ↦ @taylorExpOfRatModule R A _ _ _ m D hD) (Subsingleton.elim _ _)

/-- Underlying `R`-linear automorphism of `taylorExp` when `[Module ℚ A]` is present. -/
@[simp] theorem taylorExp_toLinearEquiv [Module ℚ A] (D : derivationLieAlgebra R A)
    (hD : IsLocallyNilpotent D) :
    (taylorExp D hD).toLinearEquiv = Module.End.locallyNilpotentExp (D : Module.End R A) hD := by
  rw [taylorExp_eq_taylorExpOfRatModule, taylorExpOfRatModule_toLinearEquiv]

/-- Finite Taylor expansion of `taylorExp D hD x` truncated at any `n` with `(D ^ n) x = 0`. -/
theorem taylorExp_apply_eq_sum (D : derivationLieAlgebra R A) (hD : IsLocallyNilpotent D)
    {x : A} {n : ℕ} (hn : ((D : Module.End R A) ^ n) x = 0) :
    taylorExp D hD x =
      ∑ i ∈ Finset.range n, algebraMap ℚ R (i.factorial : ℚ)⁻¹ • ((D : Module.End R A) ^ i) x :=
  let _ : Module ℚ A := Module.compHom A (algebraMap ℚ R)
  Module.End.locallyNilpotentExp_apply_eq_sum (D : Module.End R A) hD hn

/-- Finite Taylor expansion of `taylorExp D hD x` using `ℚ`-scalars when `[Module ℚ A]` holds. -/
theorem taylorExp_apply_eq_sum_rat_smul [Module ℚ A] (D : derivationLieAlgebra R A)
    (hD : IsLocallyNilpotent D) {x : A} {n : ℕ} (hn : ((D : Module.End R A) ^ n) x = 0) :
    taylorExp D hD x =
      ∑ i ∈ Finset.range n, (i.factorial : ℚ)⁻¹ • ((D : Module.End R A) ^ i) x := by
  rw [taylorExp_eq_taylorExpOfRatModule]
  exact Module.End.locallyNilpotentExp_apply_eq_sum (D : Module.End R A) hD hn

/-- The inverse of `taylorExp D hD` is `taylorExp (-D) hD.neg`. -/
@[simp] theorem taylorExp_symm (D : derivationLieAlgebra R A) (hD : IsLocallyNilpotent D) :
    (taylorExp D hD).symm = taylorExp (-D) hD.neg := by
  let _ : Module ℚ A := Module.compHom A (algebraMap ℚ R)
  apply AlgEquiv.toLinearEquiv_injective; ext x; obtain ⟨n, hn⟩ := hD x
  have hn' : (((-D : derivationLieAlgebra R A) : Module.End R A) ^ n) x = 0 :=
    (Module.End.neg_pow_apply_eq_zero_iff (D : Module.End R A) n x).mpr hn
  exact (Module.End.locallyNilpotentExp_symm_apply_eq_sum (D : Module.End R A) hD hn).trans
    (Module.End.locallyNilpotentExp_apply_eq_sum _ hD.neg hn').symm

/-- The Taylor exponential of the zero derivation is `AlgEquiv.refl`. -/
@[simp] theorem taylorExp_zero (hD : IsLocallyNilpotent (0 : derivationLieAlgebra R A)) :
    taylorExp (0 : derivationLieAlgebra R A) hD = AlgEquiv.refl := by
  ext x; rw [taylorExp_apply_eq_sum 0 hD (n := 1) (by simp)]; simp

/-- Elements annihilated by `D` are fixed by `taylorExp D hD`. -/
@[simp] theorem taylorExp_apply_of_apply_eq_zero (D : derivationLieAlgebra R A)
    (hD : IsLocallyNilpotent D) {x : A} (hx : (D : Module.End R A) x = 0) :
    taylorExp D hD x = x := by
  rw [taylorExp_apply_eq_sum D hD (n := 1) (by simpa using hx)]; simp

/-- Quotient intertwining for `taylorExp` modulo a `D`-stable two-sided ideal `I`. -/
theorem mk_taylorExp {I : Ideal A} [I.IsTwoSided]
    (D : TauCeti.stableDerivations R (I.restrictScalars R))
    (hD : IsLocallyNilpotent (D : derivationLieAlgebra R A))
    (hQ : IsLocallyNilpotent (TauCeti.derivationQuotientHom R I D)) (x : A) :
    Ideal.Quotient.mk I (taylorExp (D : derivationLieAlgebra R A) hD x) =
      taylorExp (TauCeti.derivationQuotientHom R I D) hQ (Ideal.Quotient.mk I x) := by
  let _ : Module ℚ A := Module.compHom A (algebraMap ℚ R)
  let _ : Module ℚ (A ⧸ I) := Module.compHom (A ⧸ I) (algebraMap ℚ R)
  exact Module.End.map_locallyNilpotentExp ((D : derivationLieAlgebra R A) : Module.End R A) hD hQ
    (Ideal.Quotient.mk I) (fun y ↦ (TauCeti.derivationQuotientHom_apply_mk R I D y).symm) x

/-- Over a characteristic-zero field `K`, `taylorExp D hD x` expands directly with `K`-scalars. -/
theorem taylorExp_apply_eq_sum_field {K B : Type*} [Field K] [CharZero K] [Ring B] [Algebra K B]
    (D : derivationLieAlgebra K B) (hD : IsLocallyNilpotent D) {x : B} {n : ℕ}
    (hn : ((D : Module.End K B) ^ n) x = 0) :
    taylorExp D hD x =
      ∑ i ∈ Finset.range n, (i.factorial : K)⁻¹ • ((D : Module.End K B) ^ i) x := by
  rw [taylorExp_apply_eq_sum D hD hn]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]

/-- On `Matrix (Fin 2) (Fin 2) ℚ`, the inner derivation of the strictly upper-triangular matrix
unit is nonzero, locally nilpotent, and exponentiates to a non-identity `ℚ`-algebra
automorphism. -/
theorem exists_matrix_innerDerivation_isLocallyNilpotent_ne_zero :
    ∃ (N : Matrix (Fin 2) (Fin 2) ℚ) (hN : IsLocallyNilpotent (TauCeti.innerDerivation ℚ N)),
      TauCeti.innerDerivation ℚ N ≠ 0 ∧
        taylorExp (TauCeti.innerDerivation ℚ N) hN ≠ AlgEquiv.refl := by
  let N : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single (0 : Fin 2) 1 1
  have hN_sq : N * N = 0 := by simp [N]
  have hsq : ∀ M : Matrix (Fin 2) (Fin 2) ℚ,
      (((TauCeti.innerDerivation ℚ N : Module.End ℚ _) ^ 2) M) = -(N * M * N + N * M * N) := by
    intro M; simp only [pow_succ', pow_zero, _root_.mul_apply_eq_comp, _root_.one_apply_eq_self,
      TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
    rw [mul_sub, sub_mul, ← mul_assoc N N M, mul_assoc M N N, hN_sq, zero_mul, mul_zero,
      zero_sub, sub_zero, mul_assoc N M N]; abel
  have hln : IsLocallyNilpotent (TauCeti.innerDerivation ℚ N) := fun M ↦ ⟨3, by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', _root_.mul_apply_eq_comp, hsq M]
    simp only [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, map_neg, map_add]
    have hL : N * (N * M * N) = 0 := by rw [← mul_assoc, ← mul_assoc, hN_sq, zero_mul, zero_mul]
    have hR : (N * M * N) * N = 0 := by rw [mul_assoc, hN_sq, mul_zero]
    rw [hL, hR]; abel⟩
  let E11 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ)
  refine ⟨N, hln, fun h0 ↦ ?_, fun hrefl ↦ ?_⟩
  · have happ := congrArg (fun D : derivationLieAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) ↦
      (D : Module.End ℚ _) E11 0 1) h0
    simp [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, N, E11] at happ
  · have h1 : ((TauCeti.innerDerivation ℚ N : Module.End ℚ _) ^ 2) E11 = 0 := by
      rw [hsq E11, show N * E11 * N = 0 by simp [N, E11], add_zero, neg_zero]
    have hexp := congrArg (fun f : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ ↦
      f E11 0 1) hrefl
    rw [taylorExp_apply_eq_sum _ hln h1] at hexp
    simp [Finset.sum_range_succ, TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
      N, E11] at hexp

end TaylorExp

end DerivationLieAlgebra

/-! ### 2. Word support and length-lexicographic (`DegLex`) leading words on `FreeAlgebra R X` -/

namespace FreeAlgebra

section Support

variable {R X : Type*} [CommSemiring R]

variable (R) in
/-- Finite word support of `u : FreeAlgebra R X` in `FreeAlgebra.basisFreeMonoid`. -/
noncomputable def support (u : FreeAlgebra R X) : Finset (FreeMonoid X) :=
  ((basisFreeMonoid R X).repr u).support

theorem support_def (u : FreeAlgebra R X) :
    support R u = ((basisFreeMonoid R X).repr u).support := (rfl)

@[simp, grind =] theorem mem_support_iff {w : FreeMonoid X} {u : FreeAlgebra R X} :
    w ∈ support R u ↔ coeff R w u ≠ 0 := by
  rw [support_def, Finsupp.mem_support_iff, repr_basisFreeMonoid_apply]

@[simp, grind =] theorem support_eq_empty_iff {u : FreeAlgebra R X} :
    support R u = ∅ ↔ u = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]; simp only [mem_support_iff, not_not, coeff_iff, map_zero]

theorem support_nonempty_iff {u : FreeAlgebra R X} : (support R u).Nonempty ↔ u ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, support_eq_empty_iff]

@[simp, grind =] theorem support_zero : support R (0 : FreeAlgebra R X) = ∅ :=
  support_eq_empty_iff.mpr rfl

/-- Word support of a nonzero scalar `algebraMap R (FreeAlgebra R X) r`. -/
theorem support_algebraMap {r : R} (hr : r ≠ 0) :
    support R (algebraMap R (FreeAlgebra R X) r) = {1} := by
  refine Finset.Subset.antisymm (fun w hw ↦ ?_)
    (by rwa [Finset.singleton_subset_iff, mem_support_iff, coeff_one_algebraMap])
  rw [mem_support_iff, coeff_algebraMap] at hw; rw [Finset.mem_singleton]
  by_contra hne; exact hw (by simp [show w.toList ≠ [] from fun hnil ↦ hne (FreeMonoid.ext hnil)])

@[simp, grind =] theorem support_one [Nontrivial R] : support R (1 : FreeAlgebra R X) = {1} :=
  map_one (algebraMap R (FreeAlgebra R X)) ▸ support_algebraMap one_ne_zero

@[simp, grind =] theorem support_ι [Nontrivial R] (x : X) :
    support R (ι R x) = {FreeMonoid.of x} := by
  refine Finset.Subset.antisymm (fun w hw ↦ ?_)
    (by rw [Finset.singleton_subset_iff, mem_support_iff, coeff_of_ι_self]; exact one_ne_zero)
  classical rw [mem_support_iff, coeff_ι] at hw; rw [Finset.mem_singleton]
  by_contra hne; exact hw (by simp [show w.toList ≠ [x] from fun hl ↦ hne (FreeMonoid.ext hl)])

/-- Expansion of `u : FreeAlgebra R X` over its finite word support `support R u`. -/
theorem sum_support_basisFreeMonoid (u : FreeAlgebra R X) :
    ∑ w ∈ support R u, coeff R w u • basisFreeMonoid R X w = u := by
  simpa [support_def, Finsupp.linearCombination_apply, Finsupp.sum, repr_basisFreeMonoid_apply]
    using (basisFreeMonoid R X).linearCombination_repr u

end Support

section DegLexLeading

variable {R X : Type*} [CommSemiring R] [LinearOrder X]

variable (R) in
/-- Length-lexicographic (`DegLex`) degree of `u : FreeAlgebra R X` (`⊥` at `0`). -/
noncomputable def degLexDeg (u : FreeAlgebra R X) : WithBot (FreeMonoid.DegLex X) :=
  ((support R u).image FreeMonoid.toDegLex).max

theorem degLexDeg_def (u : FreeAlgebra R X) :
    degLexDeg R u = ((support R u).image FreeMonoid.toDegLex).max := (rfl)

@[simp, grind =] theorem degLexDeg_zero : degLexDeg R (0 : FreeAlgebra R X) = ⊥ := by
  simp [degLexDeg_def]

@[simp, grind =] theorem degLexDeg_eq_bot_iff {u : FreeAlgebra R X} :
    degLexDeg R u = ⊥ ↔ u = 0 := by
  rw [degLexDeg_def, Finset.max_eq_bot, Finset.image_eq_empty, support_eq_empty_iff]

variable (R) in
/-- `DegLex`-leading word of `u : FreeAlgebra R X` (`1` when `u = 0`). -/
noncomputable def leadingWord (u : FreeAlgebra R X) : FreeMonoid X :=
  FreeMonoid.ofDegLex ((degLexDeg R u).unbotD 1)

theorem leadingWord_def (u : FreeAlgebra R X) :
    leadingWord R u = FreeMonoid.ofDegLex ((degLexDeg R u).unbotD 1) := (rfl)

@[simp, grind =] theorem leadingWord_zero : leadingWord R (0 : FreeAlgebra R X) = 1 := by
  simp [leadingWord_def]

variable (R) in
/-- Leading coefficient `coeff R (leadingWord R u) u` of `u : FreeAlgebra R X`. -/
noncomputable def leadingCoeff (u : FreeAlgebra R X) : R := coeff R (leadingWord R u) u

theorem leadingCoeff_def (u : FreeAlgebra R X) :
    leadingCoeff R u = coeff R (leadingWord R u) u := (rfl)

@[simp, grind =] theorem leadingCoeff_zero : leadingCoeff R (0 : FreeAlgebra R X) = 0 := map_zero _

/-- When `u ≠ 0`, `degLexDeg R u` is the coercion of `FreeMonoid.toDegLex (leadingWord R u)`. -/
theorem coe_toDegLex_leadingWord {u : FreeAlgebra R X} (hu : u ≠ 0) :
    (FreeMonoid.toDegLex (leadingWord R u) : WithBot (FreeMonoid.DegLex X)) = degLexDeg R u := by
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty ((support_nonempty_iff.mpr hu).image FreeMonoid.toDegLex)
  rw [leadingWord_def, degLexDeg_def, hm]; simp

theorem le_degLexDeg_of_mem_support {w : FreeMonoid X} {u : FreeAlgebra R X}
    (hw : w ∈ support R u) :
    (FreeMonoid.toDegLex w : WithBot (FreeMonoid.DegLex X)) ≤ degLexDeg R u :=
  Finset.le_max (Finset.mem_image_of_mem FreeMonoid.toDegLex hw)

/-- When `u ≠ 0`, `leadingWord R u` belongs to `support R u`. -/
theorem leadingWord_mem_support {u : FreeAlgebra R X} (hu : u ≠ 0) :
    leadingWord R u ∈ support R u := by
  rcases Finset.mem_image.mp (Finset.mem_of_max (coe_toDegLex_leadingWord hu).symm) with
    ⟨w, hw, hweq⟩
  rwa [← FreeMonoid.toDegLex.injective hweq]

/-- Every word in `support R u` is `≤ leadingWord R u` in `FreeMonoid.DegLex X`. -/
theorem toDegLex_le_toDegLex_leadingWord_of_mem_support {w : FreeMonoid X} {u : FreeAlgebra R X}
    (hw : w ∈ support R u) :
    FreeMonoid.toDegLex w ≤ FreeMonoid.toDegLex (leadingWord R u) :=
  WithBot.coe_le_coe.mp
    ((coe_toDegLex_leadingWord (support_nonempty_iff.mp ⟨w, hw⟩)) ▸ le_degLexDeg_of_mem_support hw)

/-- Words strictly above `leadingWord R u` in `FreeMonoid.DegLex X` have zero coefficient in `u`. -/
theorem coeff_eq_zero_of_toDegLex_leadingWord_lt {w : FreeMonoid X} {u : FreeAlgebra R X}
    (hw : FreeMonoid.toDegLex (leadingWord R u) < FreeMonoid.toDegLex w) : coeff R w u = 0 := by
  by_contra hne
  exact not_le_of_gt hw (toDegLex_le_toDegLex_leadingWord_of_mem_support (mem_support_iff.mpr hne))

/-- `leadingWord R u` is the unique word in `support R u` dominating all supported words. -/
theorem leadingWord_eq_of_mem_support {u : FreeAlgebra R X} {w : FreeMonoid X}
    (hw : w ∈ support R u)
    (hmax : ∀ v ∈ support R u, FreeMonoid.toDegLex v ≤ FreeMonoid.toDegLex w) :
    leadingWord R u = w :=
  FreeMonoid.toDegLex.injective (le_antisymm
    (hmax _ (leadingWord_mem_support (support_nonempty_iff.mp ⟨w, hw⟩)))
    (toDegLex_le_toDegLex_leadingWord_of_mem_support hw))

theorem leadingCoeff_ne_zero {u : FreeAlgebra R X} (hu : u ≠ 0) : leadingCoeff R u ≠ 0 :=
  mem_support_iff.mp (leadingWord_mem_support hu)

@[simp, grind =] theorem leadingCoeff_eq_zero_iff {u : FreeAlgebra R X} :
    leadingCoeff R u = 0 ↔ u = 0 :=
  ⟨fun h ↦ by_contra fun hu ↦ leadingCoeff_ne_zero hu h, fun h ↦ h ▸ leadingCoeff_zero⟩

@[simp, grind =] theorem leadingWord_algebraMap (r : R) :
    leadingWord R (algebraMap R (FreeAlgebra R X) r) = 1 := by
  by_cases hr : r = 0
  · simp [hr]
  · refine leadingWord_eq_of_mem_support (by simp [support_algebraMap hr]) fun v hv ↦ ?_
    rw [support_algebraMap hr, Finset.mem_singleton] at hv; simp [hv]

@[simp, grind =] theorem leadingWord_one : leadingWord R (1 : FreeAlgebra R X) = 1 := by
  simpa using leadingWord_algebraMap (R := R) (X := X) 1

@[simp, grind =] theorem leadingWord_ι [Nontrivial R] (x : X) :
    leadingWord R (ι R x) = FreeMonoid.of x := by
  refine leadingWord_eq_of_mem_support (by simp) fun v hv ↦ ?_
  rw [support_ι, Finset.mem_singleton] at hv; simp [hv]

/-- For every `u : FreeAlgebra R X`, `leadingWord R u = 1` holds iff `u ∈ ⊥`. -/
theorem leadingWord_eq_one_iff {u : FreeAlgebra R X} :
    leadingWord R u = 1 ↔ u ∈ (⊥ : Subalgebra R (FreeAlgebra R X)) := by
  rw [Algebra.mem_bot]
  refine ⟨fun h ↦ ⟨coeff R 1 u, ext_coeff fun w ↦ ?_⟩, fun ⟨r, hr⟩ ↦ hr ▸ leadingWord_algebraMap r⟩
  by_cases hw : w = 1
  · subst hw; simp
  · have hlt : FreeMonoid.toDegLex (leadingWord R u) < FreeMonoid.toDegLex w :=
      h ▸ lt_of_le_of_ne (FreeMonoid.DegLex.one_le _)
        (fun heq ↦ hw (FreeMonoid.toDegLex.injective heq.symm))
    simp [coeff_algebraMap, show w.toList ≠ [] from fun hnil ↦ hw (FreeMonoid.ext hnil),
      coeff_eq_zero_of_toDegLex_leadingWord_lt hlt]

private lemma degLex_mul_le_mul {a₁ b₁ a₂ b₂ : FreeMonoid.DegLex X}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) : a₁ * a₂ ≤ b₁ * b₂ := by
  rcases eq_or_lt_of_le h₁ with rfl | hlt₁
  · rcases eq_or_lt_of_le h₂ with rfl | hlt₂
    · exact le_rfl
    · exact (FreeMonoid.DegLex.mul_lt_mul_left hlt₂ _).le
  · refine le_trans (FreeMonoid.DegLex.mul_lt_mul_right hlt₁ _).le ?_
    rcases eq_or_lt_of_le h₂ with rfl | hlt₂
    · exact le_rfl
    · exact (FreeMonoid.DegLex.mul_lt_mul_left hlt₂ _).le

/-- The `(leadingWord R u * leadingWord R v)`-coordinate of `u * v` is
`leadingCoeff R u * leadingCoeff R v`. -/
theorem coeff_leadingWord_mul_leadingWord (u v : FreeAlgebra R X) :
    coeff R (leadingWord R u * leadingWord R v) (u * v) =
      leadingCoeff R u * leadingCoeff R v := by
  let w₁ := leadingWord R u; let w₂ := leadingWord R v
  rw [coeff_mul_antidiag (w₁ * w₂) u v (Finset.mulAntidiagonal (w₁ * w₂))
    Finset.mem_mulAntidiagonal, Finset.sum_eq_single (w₁, w₂)]
  · rfl
  · intro p hp hne; rw [Finset.mem_mulAntidiagonal] at hp
    by_cases hp1 : coeff R p.1 u = 0
    · rw [hp1, zero_mul]
    · by_cases hp2 : coeff R p.2 v = 0
      · rw [hp2, mul_zero]
      · exfalso
        have hle1 := toDegLex_le_toDegLex_leadingWord_of_mem_support (mem_support_iff.mpr hp1)
        have hle2 := toDegLex_le_toDegLex_leadingWord_of_mem_support (mem_support_iff.mpr hp2)
        have hlt : FreeMonoid.toDegLex p.1 * FreeMonoid.toDegLex p.2 <
            FreeMonoid.toDegLex w₁ * FreeMonoid.toDegLex w₂ := by
          by_cases h1 : p.1 = w₁
          · rw [h1]; exact FreeMonoid.DegLex.mul_lt_mul_left
              (lt_of_le_of_ne hle2 (FreeMonoid.toDegLex.injective.ne fun h2 ↦ hne (Prod.ext h1 h2)))
              _
          · exact lt_of_lt_of_le
              (FreeMonoid.DegLex.mul_lt_mul_right
                (lt_of_le_of_ne hle1 (FreeMonoid.toDegLex.injective.ne h1)) _)
              (degLex_mul_le_mul le_rfl hle2)
        rw [← map_mul, ← map_mul, hp] at hlt; exact lt_irrefl _ hlt
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_mulAntidiagonal.mpr rfl))

/-- Over a `NoZeroDivisors` semiring, `leadingWord R (u * v) = leadingWord R u * leadingWord R v`
for nonzero `u, v`. -/
theorem leadingWord_mul [NoZeroDivisors R] {u v : FreeAlgebra R X} (hu : u ≠ 0) (hv : v ≠ 0) :
    leadingWord R (u * v) = leadingWord R u * leadingWord R v := by
  have hmem : leadingWord R u * leadingWord R v ∈ support R (u * v) := by
    rw [mem_support_iff, coeff_leadingWord_mul_leadingWord]
    exact mul_ne_zero (leadingCoeff_ne_zero hu) (leadingCoeff_ne_zero hv)
  refine leadingWord_eq_of_mem_support hmem fun w hw ↦ ?_
  rw [mem_support_iff,
    coeff_mul_antidiag w u v (Finset.mulAntidiagonal w) Finset.mem_mulAntidiagonal] at hw
  obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [← Finset.mem_mulAntidiagonal.mp hp_mem, map_mul, map_mul]
  exact degLex_mul_le_mul
    (toDegLex_le_toDegLex_leadingWord_of_mem_support
      (mem_support_iff.mpr (left_ne_zero_of_mul hp_ne)))
    (toDegLex_le_toDegLex_leadingWord_of_mem_support
      (mem_support_iff.mpr (right_ne_zero_of_mul hp_ne)))

/-- Over a `NoZeroDivisors` semiring, `leadingCoeff R (u * v) = leadingCoeff R u * leadingCoeff R v`
for nonzero `u, v`. -/
theorem leadingCoeff_mul [NoZeroDivisors R] {u v : FreeAlgebra R X} (hu : u ≠ 0) (hv : v ≠ 0) :
    leadingCoeff R (u * v) = leadingCoeff R u * leadingCoeff R v := by
  rw [leadingCoeff_def, leadingWord_mul hu hv, coeff_leadingWord_mul_leadingWord]

end DegLexLeading

section DegLexSub

variable {R X : Type*} [CommRing R] [LinearOrder X]

private lemma ne_zero_and_coeff_eq_zero_of_degLexDeg_lt {u v : FreeAlgebra R X}
    (h : degLexDeg R v < degLexDeg R u) : u ≠ 0 ∧ coeff R (leadingWord R u) v = 0 := by
  have hu : u ≠ 0 := by rintro rfl; rw [degLexDeg_zero] at h; exact not_lt_bot h
  exact ⟨hu, by_contra fun hne ↦ not_le_of_gt h
    ((coe_toDegLex_leadingWord hu) ▸ le_degLexDeg_of_mem_support (mem_support_iff.mpr hne))⟩

/-- If `degLexDeg R v < degLexDeg R u`, then `u - v ≠ 0`. -/
theorem sub_ne_zero_of_degLexDeg_lt {u v : FreeAlgebra R X}
    (h : degLexDeg R v < degLexDeg R u) : u - v ≠ 0 := by
  rcases ne_zero_and_coeff_eq_zero_of_degLexDeg_lt h with ⟨hu, hv0⟩
  intro hsub; have hc := congrArg (coeff R (leadingWord R u)) hsub
  rw [map_sub, hv0, sub_zero, map_zero] at hc; exact leadingCoeff_ne_zero hu hc

/-- Strict `DegLex`-dominance for subtraction: `degLexDeg R v < degLexDeg R u` implies
`leadingWord R (u - v) = leadingWord R u`. -/
theorem leadingWord_sub_of_degLexDeg_lt {u v : FreeAlgebra R X}
    (h : degLexDeg R v < degLexDeg R u) : leadingWord R (u - v) = leadingWord R u := by
  rcases ne_zero_and_coeff_eq_zero_of_degLexDeg_lt h with ⟨hu, hv0⟩
  have hmem : leadingWord R u ∈ support R (u - v) := by
    rw [mem_support_iff, map_sub, hv0, sub_zero]; exact leadingCoeff_ne_zero hu
  refine leadingWord_eq_of_mem_support hmem fun w hw ↦ ?_
  rw [mem_support_iff, map_sub, sub_ne_zero] at hw
  by_cases hwu : coeff R w u = 0
  · have hwv : w ∈ support R v := mem_support_iff.mpr fun h0 ↦ hw (hwu.trans h0.symm)
    exact WithBot.coe_le_coe.mp (le_of_lt (lt_of_le_of_lt (le_degLexDeg_of_mem_support hwv)
      (coe_toDegLex_leadingWord hu ▸ h)))
  · exact toDegLex_le_toDegLex_leadingWord_of_mem_support (mem_support_iff.mpr hwu)

/-- Strict `DegLex`-dominance for leading coefficients: `degLexDeg R v < degLexDeg R u` implies
`leadingCoeff R (u - v) = leadingCoeff R u`. -/
theorem leadingCoeff_sub_of_degLexDeg_lt {u v : FreeAlgebra R X}
    (h : degLexDeg R v < degLexDeg R u) : leadingCoeff R (u - v) = leadingCoeff R u := by
  rcases ne_zero_and_coeff_eq_zero_of_degLexDeg_lt h with ⟨_, hv0⟩
  rw [leadingCoeff_def, leadingWord_sub_of_degLexDeg_lt h, map_sub, hv0, sub_zero, leadingCoeff_def]

end DegLexSub

/-! ### 3. Generator centralizers and locally nilpotent inner derivations on `FreeAlgebra R X` -/

section GeneratorCentralizer

variable {R X : Type*} [CommSemiring R]

private lemma coeff_ofList_cons_ι_mul [DecidableEq X] (a x : X) (l : List X)
    (u : FreeAlgebra R X) :
    coeff R (FreeMonoid.ofList (a :: l)) (ι R x * u) =
      if x = a then coeff R (FreeMonoid.ofList l) u else 0 := by
  let lhs : FreeAlgebra R X →ₗ[R] R :=
    (coeff R (FreeMonoid.ofList (a :: l))).comp (LinearMap.mulLeft R (ι R x))
  let rhs : FreeAlgebra R X →ₗ[R] R := if x = a then coeff R (FreeMonoid.ofList l) else 0
  suffices h : lhs = rhs by
    simpa only [lhs, rhs, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      apply_ite (fun f : FreeAlgebra R X →ₗ[R] R ↦ f u), LinearMap.zero_apply]
      using LinearMap.congr_fun h u
  apply (basisFreeMonoid R X).ext fun v ↦ ?_
  change coeff R (FreeMonoid.ofList (a :: l)) (ι R x * basisFreeMonoid R X v) =
    (if x = a then coeff R (FreeMonoid.ofList l) else 0) (basisFreeMonoid R X v)
  rw [TauCeti.basisFreeMonoid_apply, ← List.prod_cons, ← List.map_cons, coeff_list_prod_map_ι,
    FreeMonoid.toList_ofList]
  by_cases hxa : x = a
  · subst hxa; simp [coeff_list_prod_map_ι]
  · simp [hxa, show x :: v.toList ≠ a :: l from fun hcons ↦ hxa (List.cons.inj hcons).1]

private lemma coeff_ofList_append_mul_ι [DecidableEq X] (a x : X) (l : List X)
    (u : FreeAlgebra R X) :
    coeff R (FreeMonoid.ofList (l ++ [a])) (u * ι R x) =
      if x = a then coeff R (FreeMonoid.ofList l) u else 0 := by
  have hrev₁ : star (FreeMonoid.ofList (l ++ [a])) = FreeMonoid.ofList (a :: l.reverse) :=
    FreeMonoid.ext (List.reverse_append (as := l) (bs := [a]))
  have hrev₂ : star (FreeMonoid.ofList l.reverse) = FreeMonoid.ofList l :=
    FreeMonoid.ext (List.reverse_reverse l)
  rw [← star_star (u * ι R x), coeff_star, star_mul, star_ι, hrev₁, coeff_ofList_cons_ι_mul,
    coeff_star, hrev₂]

private lemma exists_append_ne_replicate {i : X} :
    ∀ {l : List X}, (∃ y ∈ l, y ≠ i) →
      ∃ (l₀ : List X) (z : X) (r : ℕ), z ≠ i ∧ l = l₀ ++ [z] ++ List.replicate r i := by
  intro l; induction l using List.reverseRecOn with
  | nil => rintro ⟨_, hy, _⟩; cases hy
  | append_singleton init a ih =>
    rintro ⟨y, hy, hyi⟩; by_cases hai : a = i
    · subst hai
      obtain ⟨l₀, z, r, hzi, rfl⟩ := ih ⟨y, (List.mem_append.mp hy).resolve_right
        fun h ↦ hyi (List.mem_singleton.mp h), hyi⟩
      exact ⟨l₀, z, r + 1, hzi, by rw [List.replicate_succ', ← List.append_assoc]⟩
    · exact ⟨init, a, 0, hai, by simp⟩

/-- If `u : FreeAlgebra R X` commutes with `ι R i`, then `coeff R w u = 0` for every word `w`
containing a letter `y ≠ i`. -/
theorem coeff_eq_zero_of_commute_ι {i : X} {u : FreeAlgebra R X} (hu : Commute (ι R i) u)
    {w : FreeMonoid X} {y : X} (hyw : y ∈ w.toList) (hyi : y ≠ i) : coeff R w u = 0 := by
  classical
  have hrep : ∀ (r : ℕ) (l₀ : List X) {z : X}, z ≠ i →
      coeff R (FreeMonoid.ofList (l₀ ++ [z] ++ List.replicate r i)) u = 0 := by
    intro r; induction r with
    | zero =>
      intro l₀ z hzi
      have hcomm := congrArg (coeff R (FreeMonoid.ofList (i :: (l₀ ++ [z])))) hu.eq
      rw [coeff_ofList_cons_ι_mul, show i :: (l₀ ++ [z]) = (i :: l₀) ++ [z] from rfl,
        coeff_ofList_append_mul_ι] at hcomm
      simpa [hzi.symm] using hcomm
    | succ r ih =>
      intro l₀ z hzi
      have hcomm :=
        congrArg (coeff R (FreeMonoid.ofList (i :: (l₀ ++ [z] ++ List.replicate (r + 1) i)))) hu.eq
      have heq_list : i :: (l₀ ++ [z] ++ List.replicate (r + 1) i) =
          ((i :: l₀) ++ [z] ++ List.replicate r i) ++ [i] := by
        simp [List.replicate_succ', List.cons_append, List.append_assoc]
      rw [coeff_ofList_cons_ι_mul, heq_list, coeff_ofList_append_mul_ι] at hcomm
      simp only [↓reduceIte] at hcomm; exact hcomm.trans (ih (i :: l₀) hzi)
  obtain ⟨l₀, z, r, hzi, hlist⟩ := exists_append_ne_replicate (i := i) ⟨y, hyw, hyi⟩
  rw [show w = FreeMonoid.ofList (l₀ ++ [z] ++ List.replicate r i) by
    rw [← hlist, FreeMonoid.ofList_toList]]
  exact hrep r l₀ hzi

/-- Over any commutative semiring `R` and alphabet `X`, `u : FreeAlgebra R X` commutes with `ι R i`
if and only if `u ∈ Algebra.adjoin R {ι R i}`. -/
theorem commute_ι_iff_mem_adjoin (i : X) (u : FreeAlgebra R X) :
    Commute (ι R i) u ↔ u ∈ Algebra.adjoin R ({ι R i} : Set (FreeAlgebra R X)) := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [← sum_support_basisFreeMonoid (R := R) u]
    refine Subalgebra.sum_mem _ fun w hw ↦ Subalgebra.smul_mem _ ?_ (coeff R w u)
    have hall : ∀ y ∈ w.toList, y = i := fun y hyw ↦ by
      by_contra hyi; exact (mem_support_iff.mp hw) (coeff_eq_zero_of_commute_ι hu hyw hyi)
    rw [TauCeti.basisFreeMonoid_apply, List.eq_replicate_iff.mpr ⟨rfl, hall⟩, List.map_replicate,
      List.prod_replicate]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R (ι R i)) _
  · induction hu using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]
    | algebraMap r => exact (Algebra.commutes r (ι R i)).symm
    | add _ _ _ _ hx hy => exact hx.add_right hy
    | mul _ _ _ _ hx hy => exact hx.mul_right hy

/-- Bergman's centralizer theorem for a single generator: over any commutative semiring `R` and
alphabet `X`, `Subalgebra.centralizer R {ι R i} = Algebra.adjoin R {ι R i}`. -/
theorem centralizer_singleton_ι (i : X) :
    Subalgebra.centralizer R ({ι R i} : Set (FreeAlgebra R X)) =
      Algebra.adjoin R ({ι R i} : Set (FreeAlgebra R X)) := by
  ext u; rw [Subalgebra.mem_centralizer_iff]
  exact ⟨fun h ↦ (commute_ι_iff_mem_adjoin i u).mp (h (ι R i) rfl),
    fun h g hg ↦ (Set.mem_singleton_iff.mp hg) ▸ (commute_ι_iff_mem_adjoin i u).mpr h⟩

/-- Evaluation `Polynomial.aeval (ι R i) : Polynomial R →ₐ[R] FreeAlgebra R X` is injective over
every commutative semiring `R` and alphabet `X`. -/
theorem aeval_ι_injective (i : X) :
    Function.Injective (Polynomial.aeval (ι R i) : Polynomial R →ₐ[R] FreeAlgebra R X) := by
  let φ : FreeAlgebra R X →ₐ[R] Polynomial R := lift R fun _ : X ↦ Polynomial.X
  have hcomp : φ.comp (Polynomial.aeval (ι R i) : Polynomial R →ₐ[R] FreeAlgebra R X) =
      AlgHom.id R (Polynomial R) := Polynomial.algHom_ext (by simp [φ])
  exact Function.LeftInverse.injective fun p ↦ AlgHom.congr_fun hcomp p

/-- `Algebra.adjoin R {ι R i}` is canonically `R`-algebra isomorphic to `Polynomial R`. -/
noncomputable def adjoinIotaAlgEquivPolynomial (i : X) :
    Polynomial R ≃ₐ[R] Algebra.adjoin R ({ι R i} : Set (FreeAlgebra R X)) :=
  (AlgEquiv.ofInjective (Polynomial.aeval (ι R i) : Polynomial R →ₐ[R] FreeAlgebra R X)
    (aeval_ι_injective i)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval R (ι R i)).symm)

@[simp, grind =] theorem coe_adjoinIotaAlgEquivPolynomial_apply (i : X) (p : Polynomial R) :
    (adjoinIotaAlgEquivPolynomial i p : FreeAlgebra R X) = Polynomial.aeval (ι R i) p := (rfl)

/-- Single-generator subalgebras generated by distinct letters intersect in `⊥`. -/
theorem adjoin_ι_inf_adjoin_ι_eq_bot {i j : X} (hij : i ≠ j) :
    Algebra.adjoin R ({ι R i} : Set (FreeAlgebra R X)) ⊓
      Algebra.adjoin R ({ι R j} : Set (FreeAlgebra R X)) = ⊥ := by
  refine le_antisymm (fun u hu ↦ ?_) bot_le
  rcases Algebra.mem_inf.mp hu with ⟨hui, huj⟩
  have hci := (commute_ι_iff_mem_adjoin i u).mpr hui
  have hcj := (commute_ι_iff_mem_adjoin j u).mpr huj
  rw [Algebra.mem_bot]; refine ⟨coeff R 1 u, ext_coeff fun w ↦ ?_⟩
  by_cases hw : w.toList = []
  · have hw1 : w = 1 := FreeMonoid.ext hw; subst hw1; simp
  · obtain ⟨y, l, hyl⟩ := List.exists_cons_of_ne_nil hw
    have hyw : y ∈ w.toList := by simp [hyl]
    by_cases hyi : y = i
    · simp [coeff_algebraMap, hw, coeff_eq_zero_of_commute_ι hcj hyw (hyi ▸ hij)]
    · simp [coeff_algebraMap, hw, coeff_eq_zero_of_commute_ι hci hyw hyi]

/-- Over any commutative semiring `R` and nontrivial alphabet `X`, the center of `FreeAlgebra R X`
is `⊥`. -/
theorem center_eq_bot [Nontrivial X] : Subalgebra.center R (FreeAlgebra R X) = ⊥ := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne X; refine le_antisymm ?_ bot_le
  calc Subalgebra.center R (FreeAlgebra R X)
      ≤ Subalgebra.centralizer R ({ι R i} : Set (FreeAlgebra R X)) ⊓
          Subalgebra.centralizer R ({ι R j} : Set (FreeAlgebra R X)) :=
        le_inf (Subalgebra.center_le_centralizer R ({ι R i} : Set (FreeAlgebra R X)))
          (Subalgebra.center_le_centralizer R ({ι R j} : Set (FreeAlgebra R X)))
    _ = ⊥ := by
        rw [centralizer_singleton_ι, centralizer_singleton_ι, adjoin_ι_inf_adjoin_ι_eq_bot hij]

end GeneratorCentralizer

section InnerDerivations

private lemma lex_prepend {X : Type*} {r : X → X → Prop} (p : List X) {s₁ s₂ : List X}
    (h : List.Lex r s₁ s₂) : List.Lex r (p ++ s₁) (p ++ s₂) := by
  induction p with | nil => exact h | cons _ _ ih => exact List.Lex.cons ih

private lemma degLexDeg_lt_of_eq_length_lex {R X : Type*} [CommSemiring R] [LinearOrder X]
    {u v : FreeAlgebra R X} (hu : u ≠ 0) (hv : v ≠ 0)
    (hlen : (leadingWord R u).toList.length = (leadingWord R v).toList.length)
    (hlex : List.Lex (· < ·) (leadingWord R u).toList (leadingWord R v).toList) :
    degLexDeg R u < degLexDeg R v := by
  rw [← coe_toDegLex_leadingWord hu, ← coe_toDegLex_leadingWord hv, WithBot.coe_lt_coe,
    FreeMonoid.DegLex.lt_iff]
  simpa only [FreeMonoid.ofDegLex_toDegLex] using Or.inr ⟨hlen, hlex⟩

private lemma exists_replicate_append_lt {X : Type*} [LinearOrder X] {b : X} :
    ∀ {l : List X}, (∀ x ∈ l, x ≤ b) → l ≠ List.replicate l.length b →
      ∃ (p : ℕ) (c : X) (rest : List X), c < b ∧ l = List.replicate p b ++ (c :: rest)
  | [], _, hne => False.elim (hne rfl)
  | x :: xs, hle, hne => by
    rcases lt_or_eq_of_le (hle x List.mem_cons_self) with hlt | hxeq
    · exact ⟨0, x, xs, hlt, rfl⟩
    · subst hxeq
      obtain ⟨p, c, rest, hcb, hxs_eq⟩ := exists_replicate_append_lt
        (fun y hy ↦ hle y (List.mem_cons_of_mem x hy)) (fun heq ↦ hne (congrArg (x :: ·) heq))
      exact ⟨p + 1, c, rest, hcb, by simp [List.replicate_succ, hxs_eq]⟩

private lemma not_ln_of_replicate {R X : Type*} [CommRing R] [IsDomain R] [LinearOrder X]
    {w : FreeAlgebra R X} (hw0 : w ≠ 0) {a b : X} (hab : a < b) {k' : ℕ}
    (hrep : (leadingWord R w).toList = List.replicate (k' + 1) b) :
    ¬ DerivationLieAlgebra.IsLocallyNilpotent (TauCeti.innerDerivation R w) := by
  intro hln; let D : Module.End R (FreeAlgebra R X) := TauCeti.innerDerivation R w; let k := k' + 1
  have hiter : ∀ m : ℕ, (D ^ m) (ι R a) ≠ 0 ∧
      (leadingWord R ((D ^ m) (ι R a))).toList = List.replicate (m * k) b ++ [a] := by
    intro m; induction m with
    | zero => exact ⟨by simp, by simp⟩
    | succ m ih =>
      rcases ih with ⟨hzm, hlz⟩; set z := (D ^ m) (ι R a)
      have hd_step : (D ^ (m + 1)) (ι R a) = w * z - z * w := by
        simp [D, pow_succ', _root_.mul_apply_eq_comp, TauCeti.coe_innerDerivation,
          LieAlgebra.ad_apply, Ring.lie_def, z]
      have hl_wz : (leadingWord R (w * z)).toList = List.replicate ((m + 1) * k) b ++ [a] := by
        rw [leadingWord_mul hw0 hzm, FreeMonoid.toList_mul, hrep, hlz, ← List.append_assoc,
          ← List.replicate_add, show k + m * k = (m + 1) * k by ring]
      have hl_zw : (leadingWord R (z * w)).toList =
          List.replicate (m * k) b ++ (a :: List.replicate (k' + 1) b) := by
        rw [leadingWord_mul hzm hw0, FreeMonoid.toList_mul, hlz, hrep, List.append_assoc]; rfl
      have hl_wz' : (leadingWord R (w * z)).toList =
          List.replicate (m * k) b ++ (b :: (List.replicate k' b ++ [a])) := by
        rw [hl_wz, show (m + 1) * k = m * k + (k' + 1) by dsimp [k]; ring, List.replicate_add,
          List.replicate_succ, List.append_assoc, List.cons_append]
      have hlt_deg := degLexDeg_lt_of_eq_length_lex (mul_ne_zero hzm hw0) (mul_ne_zero hw0 hzm)
        (by rw [hl_zw, hl_wz']; simp [List.length_append])
        (by rw [hl_zw, hl_wz']; exact lex_prepend _ (List.Lex.rel hab))
      rw [hd_step]; exact ⟨sub_ne_zero_of_degLexDeg_lt hlt_deg,
        (congrArg FreeMonoid.toList (leadingWord_sub_of_degLexDeg_lt hlt_deg)).trans hl_wz⟩
  obtain ⟨m, hm⟩ := hln (ι R a); exact (hiter m).1 hm

private lemma not_ln_of_ne_replicate {R X : Type*} [CommRing R] [IsDomain R] [LinearOrder X]
    {w : FreeAlgebra R X} (hw0 : w ≠ 0) {b c : X} {p : ℕ} {rest : List X} (hcb : c < b)
    (hu_eq : (leadingWord R w).toList = List.replicate p b ++ (c :: rest)) :
    ¬ DerivationLieAlgebra.IsLocallyNilpotent (TauCeti.innerDerivation R w) := by
  intro hln; let u := leadingWord R w
  let E : Module.End R (FreeAlgebra R X) :=
    ((-TauCeti.innerDerivation R w : TauCeti.derivationLieAlgebra R (FreeAlgebra R X)) :
      Module.End R (FreeAlgebra R X))
  have hiter : ∀ m : ℕ, (E ^ m) (ι R b) ≠ 0 ∧
      leadingWord R ((E ^ m) (ι R b)) = FreeMonoid.of b * u ^ m := by
    intro m; induction m with
    | zero => exact ⟨by simp, by simp⟩
    | succ m ih =>
      rcases ih with ⟨hym, hly⟩; set y := (E ^ m) (ι R b)
      have he_step : (E ^ (m + 1)) (ι R b) = y * w - w * y := by
        rw [pow_succ', _root_.mul_apply_eq_comp]
        change -(TauCeti.innerDerivation R w : Module.End R _) y = y * w - w * y
        simp [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
      have hl_yw : leadingWord R (y * w) = FreeMonoid.of b * u ^ (m + 1) := by
        rw [leadingWord_mul hym hw0, hly, show leadingWord R w = u from rfl, mul_assoc, ← pow_succ]
      have hl_wy : leadingWord R (w * y) = u * (FreeMonoid.of b * u ^ m) := by
        rw [leadingWord_mul hw0 hym, hly, show leadingWord R w = u from rfl]
      have hlist_yw : (leadingWord R (y * w)).toList =
          List.replicate p b ++ (b :: c :: (rest ++ (u ^ m).toList)) := by
        have hb_rep : b :: List.replicate p b = List.replicate p b ++ [b] := by
          rw [← List.replicate_succ, List.replicate_succ']
        rw [hl_yw, pow_succ', FreeMonoid.toList_of_mul, FreeMonoid.toList_mul, hu_eq]
        calc b :: ((List.replicate p b ++ c :: rest) ++ (u ^ m).toList)
            = (b :: List.replicate p b) ++ (c :: (rest ++ (u ^ m).toList)) := by
                simp [List.cons_append, List.append_assoc]
          _ = List.replicate p b ++ (b :: c :: (rest ++ (u ^ m).toList)) := by
                rw [hb_rep, List.append_assoc, List.singleton_append]
      have hlist_wy : (leadingWord R (w * y)).toList =
          List.replicate p b ++ (c :: (rest ++ (b :: (u ^ m).toList))) := by
        rw [hl_wy, FreeMonoid.toList_mul, FreeMonoid.toList_of_mul, hu_eq]; simp [List.append_assoc]
      have hlt_deg := degLexDeg_lt_of_eq_length_lex (mul_ne_zero hw0 hym) (mul_ne_zero hym hw0)
        (by rw [hlist_wy, hlist_yw]; simp [List.length_append]; omega)
        (by rw [hlist_wy, hlist_yw]; exact lex_prepend _ (List.Lex.rel hcb))
      rw [he_step]; exact ⟨sub_ne_zero_of_degLexDeg_lt hlt_deg,
        (leadingWord_sub_of_degLexDeg_lt hlt_deg).trans hl_yw⟩
  obtain ⟨m, hm⟩ := hln.neg (ι R b); exact (hiter m).1 hm

/-- Every scalar element `w ∈ ⊥` induces a locally nilpotent (zero) inner derivation. -/
theorem isLocallyNilpotent_innerDerivation_of_mem_bot {R X : Type*} [CommRing R]
    {w : FreeAlgebra R X} (hw : w ∈ (⊥ : Subalgebra R (FreeAlgebra R X))) :
    DerivationLieAlgebra.IsLocallyNilpotent (TauCeti.innerDerivation R w) := by
  rcases Algebra.mem_bot.mp hw with ⟨r, rfl⟩
  rw [TauCeti.innerDerivation_eq_zero_of_mem_center R
    (Subalgebra.algebraMap_mem (Subalgebra.center R (FreeAlgebra R X)) r)]
  exact DerivationLieAlgebra.isLocallyNilpotent_zero

/-- Over an integral domain `R` and a nontrivial alphabet `X`, `TauCeti.innerDerivation R w` on
`FreeAlgebra R X` is locally nilpotent if and only if `w ∈ ⊥`. -/
theorem isLocallyNilpotent_innerDerivation_iff {R X : Type*} [CommRing R] [IsDomain R]
    [Nontrivial X] (w : FreeAlgebra R X) :
    DerivationLieAlgebra.IsLocallyNilpotent (TauCeti.innerDerivation R w) ↔
      w ∈ (⊥ : Subalgebra R (FreeAlgebra R X)) := by
  refine ⟨fun hln ↦ ?_, isLocallyNilpotent_innerDerivation_of_mem_bot⟩
  by_contra hw_bot; classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  have hw0 : w ≠ 0 := fun h0 ↦ hw_bot (h0 ▸ Subalgebra.zero_mem _)
  let u : FreeMonoid X := leadingWord R w
  have hu1 : u ≠ 1 := fun h1 ↦ hw_bot ((leadingWord_eq_one_iff (u := w)).mp h1)
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero
    (fun hk0 ↦ hu1 (FreeMonoid.ext (List.length_eq_zero_iff.mp hk0)))
  obtain ⟨x₁, x₂, hx₁₂⟩ := exists_pair_ne X
  let S : Finset X := insert x₁ (insert x₂ u.toList.toFinset)
  have hS : S.Nonempty := ⟨x₁, Finset.mem_insert_self x₁ _⟩
  let a : X := S.min' hS; let b : X := S.max' hS
  have hab : a < b := by
    apply lt_of_le_of_ne (Finset.min'_le S _ (Finset.max'_mem S hS)) fun heq ↦ hx₁₂ ?_
    have h₁ := le_antisymm ((Finset.le_max' S x₁ (Finset.mem_insert_self x₁ _)).trans_eq heq.symm)
      (Finset.min'_le S x₁ (Finset.mem_insert_self x₁ _))
    have h₂ := le_antisymm
      ((Finset.le_max' S x₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self x₂ _))).trans_eq
        heq.symm)
      (Finset.min'_le S x₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self x₂ _)))
    exact h₁.trans h₂.symm
  have hub : ∀ x ∈ u.toList, x ≤ b := fun x hx ↦
    Finset.le_max' S x (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)))
  by_cases hrep : u.toList = List.replicate u.toList.length b
  · exact not_ln_of_replicate hw0 hab (hk' ▸ hrep) hln
  · obtain ⟨p, c, rest, hcb, hu_eq⟩ := exists_replicate_append_lt hub hrep
    exact not_ln_of_ne_replicate hw0 hcb hu_eq hln

/-- Over a subsingleton alphabet `X`, `FreeAlgebra R X` is commutative and every inner derivation
vanishes. -/
theorem innerDerivation_eq_zero_of_subsingleton {R X : Type*} [CommRing R] [Subsingleton X]
    (w : FreeAlgebra R X) : TauCeti.innerDerivation R w = 0 := by
  apply TauCeti.innerDerivation_eq_zero_of_mem_center R; rw [Subalgebra.mem_center_iff]; intro z
  induction w using FreeAlgebra.induction with
  | grade0 r => exact (Algebra.commutes r z).symm
  | grade1 x =>
    refine ((commute_ι_iff_mem_adjoin x z).mpr ?_).symm.eq
    rw [← sum_support_basisFreeMonoid (R := R) z]
    refine Subalgebra.sum_mem _ fun v _ ↦ Subalgebra.smul_mem _ ?_ _
    rw [TauCeti.basisFreeMonoid_apply, show v.toList = List.replicate v.toList.length x from
      List.eq_replicate_iff.mpr ⟨rfl, fun y _ ↦ Subsingleton.elim y x⟩, List.map_replicate,
      List.prod_replicate]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R (ι R x)) _
  | mul _ _ ihu ihv => rw [← mul_assoc, ihu, mul_assoc, ihv, ← mul_assoc]
  | add _ _ ihu ihv => rw [mul_add, add_mul, ihu, ihv]

/-- On `FreeAlgebra ℚ Unit` (where `X` is not nontrivial), `innerDerivation ℚ (ι ℚ ())` is locally
nilpotent even though `ι ℚ () ∉ ⊥`. -/
theorem innerDerivation_ι_unit_isLocallyNilpotent_and_notMem_bot :
    DerivationLieAlgebra.IsLocallyNilpotent
        (TauCeti.innerDerivation ℚ (FreeAlgebra.ι ℚ () : FreeAlgebra ℚ Unit)) ∧
      FreeAlgebra.ι ℚ () ∉ (⊥ : Subalgebra ℚ (FreeAlgebra ℚ Unit)) :=
  ⟨by rw [innerDerivation_eq_zero_of_subsingleton]
      exact DerivationLieAlgebra.isLocallyNilpotent_zero,
    by rw [Algebra.mem_bot]; rintro ⟨r, hr⟩
       have hc := congrArg (coeff ℚ (FreeMonoid.of ())) hr; simp at hc⟩

/-- On `FreeAlgebra ℚ (Fin 2)`, `TauCeti.innerDerivation ℚ (ι ℚ i)` is not locally nilpotent. -/
theorem not_isLocallyNilpotent_innerDerivation_ι_fin_two (i : Fin 2) :
    ¬ DerivationLieAlgebra.IsLocallyNilpotent
        (TauCeti.innerDerivation ℚ (FreeAlgebra.ι ℚ i : FreeAlgebra ℚ (Fin 2))) := by
  rw [isLocallyNilpotent_innerDerivation_iff, Algebra.mem_bot]; rintro ⟨r, hr⟩
  have hc := congrArg (coeff ℚ (FreeMonoid.of i)) hr; simp at hc
end InnerDerivations
end FreeAlgebra
