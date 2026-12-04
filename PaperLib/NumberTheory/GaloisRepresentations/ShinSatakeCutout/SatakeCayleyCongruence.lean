module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Operator Eichler–Shimura–Satake Congruences and Lagrange Spectral Idempotents

This module develops the operator-algebraic core converting a split characteristic-polynomial
factorization of an unramified Hecke or Frobenius endomorphism into an operator-valued congruence
relation on cohomology, its reduction modulo arbitrary ideals on invariant integral lattices, and
its spectral decomposition via Lagrange interpolation projectors over fields.

Classical references:
* P. Deligne (1971), *Formes modulaires et représentations ℓ-adiques*, Séminaire Bourbaki,
  Exposé 355, Lecture Notes in Mathematics, Vol. 179, Springer.
* S. W. Shin (2011), *Galois representations arising from some compact Shimura varieties*,
  Annals of Mathematics (2) 173, 1645–1741, Section 6 (Corollary 6.2).

## Main definitions and results

* `satakeLinearPoly` and `satakeOperatorProd`: the degree-`n` split monic Satake polynomial
  `∏ i : Fin n, (X - C (β i))` and the ordered operator product
  `(List.ofFn fun i : Fin n => F - β i • 1).prod` in `Module.End R V`.
* `aeval_linearFactors`: compatibility of `Polynomial.aeval F` with the product of linear factors,
  together with Weyl-group (`Equiv.Perm (Fin n)`) symmetry.
* `satakeOperatorProd_eq_zero_of_charpoly`, `satakeOperatorProd_pow_eq_zero_of_charpoly`,
  `satakeOperatorProd_eq_zero_of_squarefree_minpoly`, and
  `satakeOperatorProd_eq_zero_of_isSemisimple`: Cayley–Hamilton vanishing, `m`-fold multiplicity
  power vanishing, and multiplicity collapse under squarefree `minpoly` or `IsSemisimple`.
* `trace_eq_sum_of_charpoly`, `det_eq_prod_of_charpoly`, and explicit specializations in degrees
  `n = 1`, `n = 2` (`quadratic_congruence_of_charpoly`, `trace_eq_add_of_charpoly_fin_two`,
  `det_eq_mul_of_charpoly_fin_two`), and `n = 3`.
* `residualEnd` and `residualEnd_satake_prod_eq_zero`: invariant submodule restriction and
  modulo-`I` reduction on `L ⧸ (I • ⊤ : Submodule R L)` over `R ⧸ I`.
* `lagrangeIdempotent`: explicit Lagrange spectral projectors for distinct Satake parameters over a
  field, satisfying partition of unity, eigenspace equality, orthogonality, and idempotence.
* Concrete ground producers (`heckeProdEnd`, `cubicUpperEnd`, `jordanEnd`) and the Jordan-block
  counterexample proving sharpness of semisimplicity when `m ≥ 2`.
-/

@[expose] public section

namespace SatakeCayleyCongruence

open Polynomial Matrix
open scoped Pointwise

universe u v

/-! ### 1. Split Satake polynomials, operator products, and Cayley–Hamilton vanishing -/

section OperatorProduct

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]

/-- The monic degree-`n` split Satake polynomial `∏ i : Fin n, (X - C (β i))` over `R`. -/
noncomputable def satakeLinearPoly {n : ℕ} (β : Fin n → R) : R[X] :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))

@[scoped simp]
theorem satakeLinearPoly_zero (β : Fin 0 → R) : satakeLinearPoly β = 1 := by
  simp [satakeLinearPoly]

theorem satakeLinearPoly_succ {n : ℕ} (β : Fin (n + 1) → R) :
    satakeLinearPoly β =
      (Polynomial.X - Polynomial.C (β 0)) * satakeLinearPoly (fun i => β i.succ) := by
  rw [satakeLinearPoly, Fin.prod_univ_succ, satakeLinearPoly]

theorem satakeLinearPoly_monic {n : ℕ} (β : Fin n → R) : (satakeLinearPoly β).Monic := by
  rw [satakeLinearPoly]
  exact Polynomial.monic_prod_of_monic Finset.univ
    (fun i => Polynomial.X - Polynomial.C (β i))
    (fun i _ => Polynomial.monic_X_sub_C (β i))

theorem eval_satakeLinearPoly {n : ℕ} (β : Fin n → R) (x : R) :
    (satakeLinearPoly β).eval x = ∏ i : Fin n, (x - β i) := by
  rw [satakeLinearPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp

theorem eval_satakeLinearPoly_at_param {n : ℕ} (β : Fin n → R) (i : Fin n) :
    (satakeLinearPoly β).eval (β i) = 0 := by
  rw [eval_satakeLinearPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (β i))

theorem map_satakeLinearPoly {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (β : Fin n → R) :
    (satakeLinearPoly β).map f = satakeLinearPoly (fun i => f (β i)) := by
  rw [satakeLinearPoly, Polynomial.map_prod, satakeLinearPoly]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp

theorem satakeLinearPoly_reindex {n : ℕ} (β : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    satakeLinearPoly (β ∘ σ) = satakeLinearPoly β := by
  rw [satakeLinearPoly, satakeLinearPoly]
  exact Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (β i))

/-- The degree-`n` Satake operator product `(F - β 0 • 1) * ⋯ * (F - β (n - 1) • 1)` in the
(generally noncommutative) endomorphism ring `Module.End R V`. -/
def satakeOperatorProd {n : ℕ} (F : Module.End R V) (β : Fin n → R) : Module.End R V :=
  (List.ofFn fun i : Fin n => F - β i • 1).prod

@[scoped simp]
theorem satakeOperatorProd_zero (F : Module.End R V) (β : Fin 0 → R) :
    satakeOperatorProd F β = 1 := by
  simp [satakeOperatorProd]

theorem satakeOperatorProd_succ {n : ℕ} (F : Module.End R V) (β : Fin (n + 1) → R) :
    satakeOperatorProd F β =
      (F - β 0 • 1) * satakeOperatorProd F (fun i => β i.succ) := by
  rw [satakeOperatorProd, List.ofFn_succ, List.prod_cons, satakeOperatorProd]

private lemma aeval_X_sub_C_end (F : Module.End R V) (r : R) :
    Polynomial.aeval F (Polynomial.X - Polynomial.C r) = F - r • 1 := by
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

private lemma aeval_list_prod (F : Module.End R V) (l : List R[X]) :
    Polynomial.aeval F l.prod = (l.map (Polynomial.aeval F)).prod := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons, map_mul, ih, List.map_cons, List.prod_cons]

/-- Evaluating the product of linear factors `∏ i : Fin n, (X - C (β i))` at `F` yields
`satakeOperatorProd F β`. -/
theorem aeval_linearFactors {n : ℕ} (F : Module.End R V) (β : Fin n → R) :
    Polynomial.aeval F (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) =
      satakeOperatorProd F β := by
  rw [← Fin.prod_ofFn (fun i : Fin n => Polynomial.X - Polynomial.C (β i))]
  rw [aeval_list_prod, List.map_ofFn, satakeOperatorProd]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact aeval_X_sub_C_end F (β i)

@[scoped simp]
theorem aeval_satakeLinearPoly {n : ℕ} (F : Module.End R V) (β : Fin n → R) :
    Polynomial.aeval F (satakeLinearPoly β) = satakeOperatorProd F β :=
  aeval_linearFactors F β

/-- Evaluating the `m`-th power of the split linear factor product at `F` yields the `m`-th power
of `satakeOperatorProd F β`. -/
theorem aeval_linearFactors_pow {n : ℕ} (F : Module.End R V) (β : Fin n → R) (m : ℕ) :
    Polynomial.aeval F ((∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) ^ m) =
      satakeOperatorProd F β ^ m := by
  rw [map_pow, aeval_linearFactors]

/-- Any two shifted operators `F - r • 1` and `F - s • 1` commute in `Module.End R V`. -/
theorem commute_sub_smul_one (F : Module.End R V) (r s : R) :
    Commute (F - r • 1) (F - s • 1) := by
  rw [← aeval_X_sub_C_end F r, ← aeval_X_sub_C_end F s]
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- `F` commutes with `satakeOperatorProd F β`. -/
theorem commute_self_satakeOperatorProd {n : ℕ} (F : Module.End R V) (β : Fin n → R) :
    Commute F (satakeOperatorProd F β) := by
  have hcomm :
      Polynomial.aeval F (Polynomial.X : R[X]) * Polynomial.aeval F (satakeLinearPoly β) =
        Polynomial.aeval F (satakeLinearPoly β) * Polynomial.aeval F (Polynomial.X : R[X]) := by
    rw [← map_mul, ← map_mul, mul_comm]
  rw [Commute, SemiconjBy]
  simpa only [Polynomial.aeval_X, aeval_satakeLinearPoly] using hcomm

/-- Weyl-group permutation invariance: `satakeOperatorProd F β` is unchanged upon permuting the
Satake parameters `β` by any `σ : Equiv.Perm (Fin n)`. -/
theorem satakeOperatorProd_reindex {n : ℕ} (F : Module.End R V) (β : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    satakeOperatorProd F (β ∘ σ) = satakeOperatorProd F β := by
  rw [← aeval_satakeLinearPoly, ← aeval_satakeLinearPoly, satakeLinearPoly_reindex]

/-- **Eichler–Shimura–Satake Operator Vanishing**: if the characteristic polynomial of `F` on a
finite free `R`-module `V` splits as `∏ i : Fin n, (X - C (β i))`, then
`satakeOperatorProd F β = 0` in `Module.End R V`. -/
theorem satakeOperatorProd_eq_zero_of_charpoly [Module.Free R V] [Module.Finite R V]
    {n : ℕ} (F : Module.End R V) (β : Fin n → R)
    (hchar : F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) :
    satakeOperatorProd F β = 0 := by
  rw [← aeval_linearFactors, ← hchar]
  exact LinearMap.aeval_self_charpoly F

/-- **Multiplicity-`m` Eichler–Shimura–Satake Vanishing**: if `F.charpoly` is the `m`-th power of
the split Satake polynomial `∏ i : Fin n, (X - C (β i))`, then `(satakeOperatorProd F β) ^ m = 0`
in `Module.End R V`. -/
theorem satakeOperatorProd_pow_eq_zero_of_charpoly [Module.Free R V] [Module.Finite R V]
    {n m : ℕ} (F : Module.End R V) (β : Fin n → R)
    (hchar : F.charpoly = (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) ^ m) :
    satakeOperatorProd F β ^ m = 0 := by
  rw [← aeval_linearFactors_pow, ← hchar]
  exact LinearMap.aeval_self_charpoly F

/-- Under an `m`-fold power factorization of `F.charpoly`, `satakeOperatorProd F β` is nilpotent
for every `m : ℕ`. -/
theorem isNilpotent_satakeOperatorProd_of_charpoly_pow [Module.Free R V] [Module.Finite R V]
    {n m : ℕ} (F : Module.End R V) (β : Fin n → R)
    (hchar : F.charpoly = (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) ^ m) :
    IsNilpotent (satakeOperatorProd F β) :=
  ⟨m, satakeOperatorProd_pow_eq_zero_of_charpoly F β hchar⟩

end OperatorProduct

section SemisimpleCollapse

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- Over a field `K`, if the minimal polynomial of `F` is squarefree and a nonzero power
`(satakeOperatorProd F β) ^ m` vanishes, then `satakeOperatorProd F β = 0`. -/
theorem satakeOperatorProd_eq_zero_of_squarefree_minpoly_of_pow_eq_zero
    {n m : ℕ} (F : Module.End K V) (β : Fin n → K)
    (hsq : Squarefree (minpoly K F)) (hm : m ≠ 0)
    (hpow : satakeOperatorProd F β ^ m = 0) :
    satakeOperatorProd F β = 0 := by
  have haeval_pow : Polynomial.aeval F ((satakeLinearPoly β) ^ m) = 0 := by
    rw [satakeLinearPoly, aeval_linearFactors_pow]
    exact hpow
  have hdvd : minpoly K F ∣ satakeLinearPoly β :=
    (hsq.dvd_pow_iff_dvd hm).mp (minpoly.dvd K F haeval_pow)
  rcases hdvd with ⟨Q, hQ⟩
  rw [← aeval_satakeLinearPoly, hQ, map_mul, minpoly.aeval, zero_mul]

/-- **Semisimple Multiplicity Collapse (Squarefree Minimal Polynomial Form)**: over a field `K` on
a finite-dimensional vector space `V`, if `minpoly K F` is squarefree and
`F.charpoly = (∏ i : Fin n, (X - C (β i))) ^ m`, then `satakeOperatorProd F β = 0` for every
`m : ℕ` (dropping the exponent `m` completely). -/
theorem satakeOperatorProd_eq_zero_of_squarefree_minpoly [FiniteDimensional K V]
    {n m : ℕ} (F : Module.End K V) (β : Fin n → K)
    (hsq : Squarefree (minpoly K F))
    (hchar : F.charpoly = (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) ^ m) :
    satakeOperatorProd F β = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [pow_zero] at hchar
    let b := Module.Free.chooseBasis K V
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex K V) = 0 := by
      have hdeg := Matrix.charpoly_natDegree_eq_dim (LinearMap.toMatrix b b F)
      rw [LinearMap.charpoly_toMatrix F b, hchar, Polynomial.natDegree_one] at hdeg
      exact hdeg.symm
    have hempty : IsEmpty (Module.Free.ChooseBasisIndex K V) :=
      Fintype.card_eq_zero_iff.mp hcard
    ext v
    have hrepr : b.repr v = 0 := Subsingleton.elim _ _
    have hv : v = 0 := by
      rw [← b.repr.symm_apply_apply v, hrepr, map_zero]
    rw [hv, map_zero, LinearMap.zero_apply]
  · exact satakeOperatorProd_eq_zero_of_squarefree_minpoly_of_pow_eq_zero F β hsq hm
      (satakeOperatorProd_pow_eq_zero_of_charpoly F β hchar)

/-- **Semisimple Multiplicity Collapse (Endomorphism Semisimplicity Form)**: over a field `K` on a
finite-dimensional vector space `V`, if `F` is a semisimple endomorphism (`F.IsSemisimple`) and
`F.charpoly = (∏ i : Fin n, (X - C (β i))) ^ m`, then `satakeOperatorProd F β = 0` for every
`m : ℕ`. -/
theorem satakeOperatorProd_eq_zero_of_isSemisimple [FiniteDimensional K V]
    {n m : ℕ} (F : Module.End K V) (β : Fin n → K)
    (hss : F.IsSemisimple)
    (hchar : F.charpoly = (∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) ^ m) :
    satakeOperatorProd F β = 0 :=
  satakeOperatorProd_eq_zero_of_squarefree_minpoly F β hss.minpoly_squarefree hchar

end SemisimpleCollapse

/-! ### 2. Vieta trace/determinant identities and low-degree specializations (`n = 1, 2, 3`) -/

section LowDegreeSpecializations

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]

/-- Over a nontrivial commutative ring `R`, `satakeLinearPoly β` has `natDegree` equal to `n`. -/
private lemma natDegree_satakeLinearPoly [Nontrivial R] {n : ℕ} (β : Fin n → R) :
    (satakeLinearPoly β).natDegree = n := by
  induction n with
  | zero => rw [satakeLinearPoly_zero, Polynomial.natDegree_one]
  | succ n ih =>
    rw [satakeLinearPoly_succ]
    rw [(Polynomial.monic_X_sub_C (β 0)).natDegree_mul (satakeLinearPoly_monic _)]
    rw [Polynomial.natDegree_X_sub_C, ih (fun i => β i.succ), Nat.add_comm]

/-- **Degree-`n` Vieta Trace Identity**: if `F.charpoly = ∏ i : Fin n, (X - C (β i))` on a finite
free `R`-module `V`, then `LinearMap.trace R V F = ∑ i : Fin n, β i`. -/
theorem trace_eq_sum_of_charpoly [Module.Free R V] [Module.Finite R V]
    {n : ℕ} (F : Module.End R V) (β : Fin n → R)
    (hchar : F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) :
    LinearMap.trace R V F = ∑ i : Fin n, β i := by
  nontriviality R
  let b := Module.Free.chooseBasis R V
  let M := LinearMap.toMatrix b b F
  have hMchar : M.charpoly = satakeLinearPoly β := by
    rw [LinearMap.charpoly_toMatrix F b, hchar, satakeLinearPoly]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R V) = n := by
    have hdeg := Matrix.charpoly_natDegree_eq_dim M
    rw [hMchar, natDegree_satakeLinearPoly] at hdeg
    exact hdeg.symm
  rw [LinearMap.trace_eq_matrix_trace R b F]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : IsEmpty (Module.Free.ChooseBasisIndex R V) :=
      Fintype.card_eq_zero_iff.mp hcard
    simp [Matrix.trace]
  · have hne : Nonempty (Module.Free.ChooseBasisIndex R V) :=
      Fintype.card_pos_iff.mp (hcard ▸ hn)
    rw [Matrix.trace_eq_neg_charpoly_coeff M, hcard, hMchar, satakeLinearPoly]
    have hpos_card : 0 < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_fin]
      exact hn
    have hcoeff := Polynomial.prod_X_sub_C_coeff_card_pred
      (Finset.univ : Finset (Fin n)) β hpos_card
    rw [Finset.card_fin] at hcoeff
    rw [hcoeff, neg_neg]

/-- **Degree-`n` Vieta Determinant Identity**: if `F.charpoly = ∏ i : Fin n, (X - C (β i))` on a
finite free `R`-module `V`, then `LinearMap.det F = ∏ i : Fin n, β i`. -/
theorem det_eq_prod_of_charpoly [Module.Free R V] [Module.Finite R V]
    {n : ℕ} (F : Module.End R V) (β : Fin n → R)
    (hchar : F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) :
    LinearMap.det F = ∏ i : Fin n, β i := by
  nontriviality R
  let b := Module.Free.chooseBasis R V
  let M := LinearMap.toMatrix b b F
  have hMchar : M.charpoly = satakeLinearPoly β := by
    rw [LinearMap.charpoly_toMatrix F b, hchar, satakeLinearPoly]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R V) = n := by
    have hdeg := Matrix.charpoly_natDegree_eq_dim M
    rw [hMchar, natDegree_satakeLinearPoly] at hdeg
    exact hdeg.symm
  rw [← LinearMap.det_toMatrix b F]
  rw [Matrix.det_eq_sign_charpoly_coeff M, hcard, hMchar]
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_satakeLinearPoly]
  have hprod_neg : (∏ i : Fin n, (0 - β i)) = (-1 : R) ^ n * ∏ i : Fin n, β i := by
    calc
      (∏ i : Fin n, (0 - β i)) = ∏ i : Fin n, ((-1 : R) * β i) := by
        refine Finset.prod_congr rfl ?_
        intro i _
        ring
      _ = (∏ _i : Fin n, (-1 : R)) * ∏ i : Fin n, β i := Finset.prod_mul_distrib
      _ = (-1 : R) ^ n * ∏ i : Fin n, β i := by simp
  rw [hprod_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-! #### Degree `1`: Class-field reciprocity specialization -/

/-- For `n = 1`, `satakeOperatorProd F β` is the linear shift `F - β 0 • 1`. -/
theorem satakeOperatorProd_fin_one (F : Module.End R V) (β : Fin 1 → R) :
    satakeOperatorProd F β = F - β 0 • 1 := by
  rw [satakeOperatorProd_succ, satakeOperatorProd_zero, mul_one]

/-- **Degree-`1` Eichler–Shimura / Class-Field Reciprocity Specialization**: if
`F.charpoly = ∏ i : Fin 1, (X - C (β i))`, then `F = β 0 • 1`, `trace F = β 0`,
and `det F = β 0`. -/
theorem eq_smul_one_of_charpoly_fin_one [Module.Free R V] [Module.Finite R V]
    (F : Module.End R V) (β : Fin 1 → R)
    (hchar : F.charpoly = ∏ i : Fin 1, (Polynomial.X - Polynomial.C (β i))) :
    F = β 0 • 1 ∧ LinearMap.trace R V F = β 0 ∧ LinearMap.det F = β 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← satakeOperatorProd_fin_one]
    exact satakeOperatorProd_eq_zero_of_charpoly F β hchar
  · rw [trace_eq_sum_of_charpoly F β hchar, Fin.sum_univ_one]
  · rw [det_eq_prod_of_charpoly F β hchar, Fin.prod_univ_one]

/-! #### Degree `2`: Classical quadratic Eichler–Shimura congruence -/

/-- Expansion of the quadratic split Satake polynomial into elementary symmetric coefficients. -/
theorem satakeLinearPoly_fin_two (β : Fin 2 → R) :
    satakeLinearPoly β =
      Polynomial.X ^ 2 - Polynomial.C (β 0 + β 1) * Polynomial.X +
        Polynomial.C (β 0 * β 1) := by
  rw [satakeLinearPoly, Fin.prod_univ_two]
  simp only [map_add, map_mul]
  ring

/-- Expansion of `satakeOperatorProd F β` for `n = 2`:
`(F - β 0 • 1) * (F - β 1 • 1) = F ^ 2 - (β 0 + β 1) • F + (β 0 * β 1) • 1`. -/
theorem satakeOperatorProd_fin_two (F : Module.End R V) (β : Fin 2 → R) :
    satakeOperatorProd F β =
      F ^ 2 - (β 0 + β 1) • F + (β 0 * β 1) • 1 := by
  rw [← aeval_satakeLinearPoly, satakeLinearPoly_fin_two]
  simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← add_smul, smul_smul]

/-- Explicit factorized form of `satakeOperatorProd F β` in degree `n = 2`. -/
theorem satakeOperatorProd_fin_two_factors (F : Module.End R V) (β : Fin 2 → R) :
    satakeOperatorProd F β = (F - β 0 • 1) * (F - β 1 • 1) := by
  rw [satakeOperatorProd_succ, satakeOperatorProd_fin_one]
  rfl

/-- **Classical Quadratic Eichler–Shimura Operator Congruence**: when
`F.charpoly = ∏ i : Fin 2, (X - C (β i))`, we have
`F ^ 2 - (β 0 + β 1) • F + (β 0 * β 1) • 1 = 0`. -/
theorem quadratic_congruence_of_charpoly [Module.Free R V] [Module.Finite R V]
    (F : Module.End R V) (β : Fin 2 → R)
    (hchar : F.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (β i))) :
    F ^ 2 - (β 0 + β 1) • F + (β 0 * β 1) • 1 = 0 := by
  rw [← satakeOperatorProd_fin_two]
  exact satakeOperatorProd_eq_zero_of_charpoly F β hchar

/-- Trace identity `LinearMap.trace R V F = β 0 + β 1` when
`F.charpoly = ∏ i : Fin 2, (X - C (β i))`. -/
theorem trace_eq_add_of_charpoly_fin_two [Module.Free R V] [Module.Finite R V]
    (F : Module.End R V) (β : Fin 2 → R)
    (hchar : F.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (β i))) :
    LinearMap.trace R V F = β 0 + β 1 := by
  rw [trace_eq_sum_of_charpoly F β hchar, Fin.sum_univ_two]

/-- Determinant identity `LinearMap.det F = β 0 * β 1` when
`F.charpoly = ∏ i : Fin 2, (X - C (β i))`. -/
theorem det_eq_mul_of_charpoly_fin_two [Module.Free R V] [Module.Finite R V]
    (F : Module.End R V) (β : Fin 2 → R)
    (hchar : F.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (β i))) :
    LinearMap.det F = β 0 * β 1 := by
  rw [det_eq_prod_of_charpoly F β hchar, Fin.prod_univ_two]

/-- Complete quadratic Eichler–Shimura theorem combining the quadratic operator equation, trace
formula, and determinant formula. -/
theorem quadratic_eichler_shimura [Module.Free R V] [Module.Finite R V]
    (F : Module.End R V) (β : Fin 2 → R)
    (hchar : F.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (β i))) :
    F ^ 2 - (β 0 + β 1) • F + (β 0 * β 1) • 1 = 0 ∧
      LinearMap.trace R V F = β 0 + β 1 ∧
      LinearMap.det F = β 0 * β 1 :=
  ⟨quadratic_congruence_of_charpoly F β hchar,
    trace_eq_add_of_charpoly_fin_two F β hchar,
    det_eq_mul_of_charpoly_fin_two F β hchar⟩

/-! #### Degree `3`: Cubic Eichler–Shimura identity -/

/-- First, second, and third elementary symmetric combinations of three Satake parameters. -/
def cubicElemSymm1 (β : Fin 3 → R) : R := β 0 + β 1 + β 2

/-- Second elementary symmetric sum `β 0 * β 1 + β 0 * β 2 + β 1 * β 2`. -/
def cubicElemSymm2 (β : Fin 3 → R) : R := β 0 * β 1 + β 0 * β 2 + β 1 * β 2

/-- Third elementary symmetric product `β 0 * β 1 * β 2`. -/
def cubicElemSymm3 (β : Fin 3 → R) : R := β 0 * β 1 * β 2

@[scoped simp]
theorem cubicElemSymm1_apply (β : Fin 3 → R) : cubicElemSymm1 β = β 0 + β 1 + β 2 := rfl

@[scoped simp]
theorem cubicElemSymm2_apply (β : Fin 3 → R) :
    cubicElemSymm2 β = β 0 * β 1 + β 0 * β 2 + β 1 * β 2 := rfl

@[scoped simp]
theorem cubicElemSymm3_apply (β : Fin 3 → R) : cubicElemSymm3 β = β 0 * β 1 * β 2 := rfl

/-- Expansion of the cubic split Satake polynomial into elementary symmetric polynomials
`X ^ 3 - e₁ X ^ 2 + e₂ X - e₃`. -/
theorem satakeLinearPoly_fin_three (β : Fin 3 → R) :
    satakeLinearPoly β =
      Polynomial.X ^ 3 - Polynomial.C (cubicElemSymm1 β) * Polynomial.X ^ 2 +
        Polynomial.C (cubicElemSymm2 β) * Polynomial.X -
        Polynomial.C (cubicElemSymm3 β) := by
  rw [satakeLinearPoly, Fin.prod_univ_three]
  rw [cubicElemSymm1, cubicElemSymm2, cubicElemSymm3]
  simp only [map_add, map_mul]
  ring

/-- Expansion of `satakeOperatorProd F β` for `n = 3`:
`F ^ 3 - e₁ • F ^ 2 + e₂ • F - e₃ • 1`. -/
theorem satakeOperatorProd_fin_three (F : Module.End R V) (β : Fin 3 → R) :
    satakeOperatorProd F β =
      F ^ 3 - cubicElemSymm1 β • F ^ 2 + cubicElemSymm2 β • F -
        cubicElemSymm3 β • 1 := by
  rw [← aeval_satakeLinearPoly, satakeLinearPoly_fin_three]
  simp only [map_sub, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- **Cubic Eichler–Shimura Identity**: if `F.charpoly = ∏ i : Fin 3, (X - C (β i))`, then
`F ^ 3 - e₁ • F ^ 2 + e₂ • F - e₃ • 1 = 0`, `trace F = e₁`, and `det F = e₃`. -/
theorem cubic_eichler_shimura [Module.Free R V] [Module.Finite R V]
    (F : Module.End R V) (β : Fin 3 → R)
    (hchar : F.charpoly = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (β i))) :
    F ^ 3 - cubicElemSymm1 β • F ^ 2 + cubicElemSymm2 β • F - cubicElemSymm3 β • 1 = 0 ∧
      LinearMap.trace R V F = cubicElemSymm1 β ∧
      LinearMap.det F = cubicElemSymm3 β := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← satakeOperatorProd_fin_three]
    exact satakeOperatorProd_eq_zero_of_charpoly F β hchar
  · rw [trace_eq_sum_of_charpoly F β hchar, Fin.sum_univ_three, cubicElemSymm1]
  · rw [det_eq_prod_of_charpoly F β hchar, Fin.prod_univ_three, cubicElemSymm3]

end LowDegreeSpecializations

/-! ### 3. Integral lattice restriction and modulo-`I` residual Eichler–Shimura congruence -/

section LatticeAndResidual

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]

/-- Powers of the restricted endomorphism `F.restrict hL` agree with powers of `F` upon coercion to
the ambient module `V`. -/
theorem coe_restrict_pow_apply (F : Module.End R V) {L : Submodule R V}
    (hL : ∀ x ∈ L, F x ∈ L) (k : ℕ) (x : L) :
    (((F.restrict hL) ^ k) x : V) = (F ^ k) (x : V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change F (((F.restrict hL) ^ k) x : V) = F ((F ^ k) (x : V))
    rw [ih]

/-- Polynomial evaluation `Polynomial.aeval (F.restrict hL) P` commutes with submodule inclusion
`L → V`. -/
theorem aeval_restrict_apply (F : Module.End R V) {L : Submodule R V}
    (hL : ∀ x ∈ L, F x ∈ L) (P : R[X]) (x : L) :
    ((Polynomial.aeval (F.restrict hL) P) x : V) = Polynomial.aeval F P (x : V) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ihp, ihq]
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, SetLike.val_smul]
    rw [coe_restrict_pow_apply]

/-- If a polynomial `P : R[X]` annihilates `F` on `V`, then `P` also annihilates the restricted
endomorphism `F.restrict hL` on any `F`-invariant submodule `L`. -/
theorem aeval_restrict_eq_zero (F : Module.End R V) {L : Submodule R V}
    (hL : ∀ x ∈ L, F x ∈ L) {P : R[X]} (hP : Polynomial.aeval F P = 0) :
    Polynomial.aeval (F.restrict hL) P = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [aeval_restrict_apply, hP, LinearMap.zero_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]

/-- If `satakeOperatorProd F β = 0` on `V`, then `satakeOperatorProd (F.restrict hL) β = 0` on
`L`. -/
theorem satakeOperatorProd_restrict_eq_zero {n : ℕ} (F : Module.End R V) {L : Submodule R V}
    (hL : ∀ x ∈ L, F x ∈ L) (β : Fin n → R) (hF : satakeOperatorProd F β = 0) :
    satakeOperatorProd (F.restrict hL) β = 0 := by
  rw [← aeval_linearFactors]
  apply aeval_restrict_eq_zero F hL
  rw [aeval_linearFactors]
  exact hF

/-- For any `F`-invariant submodule `L` and any ideal `I : Ideal R`, `F.restrict hL` preserves
`I • ⊤ : Submodule R L`. -/
theorem restrict_mapsTo_ideal_smul_top (F : Module.End R V) {L : Submodule R V}
    (hL : ∀ x ∈ L, F x ∈ L) (I : Ideal R) :
    ∀ x ∈ (I • ⊤ : Submodule R L), F.restrict hL x ∈ (I • ⊤ : Submodule R L) := by
  intro x hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

/-- Modulo-`I` reduction of endomorphisms on `M` defines a unital ring homomorphism
`Module.End R M →+* Module.End (R ⧸ I) (M ⧸ (I • ⊤ : Submodule R M))`. -/
noncomputable def reduceEndModIdealRingHom {M : Type*} [AddCommGroup M] [Module R M]
    (I : Ideal R) :
    Module.End R M →+* Module.End (R ⧸ I) (M ⧸ (I • ⊤ : Submodule R M)) where
  toFun G := G.reduceModIdeal I
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [Module.End.one_eq_id, LinearMap.reduceModIdeal_apply, LinearMap.id_apply]
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_apply]
    simp only [LinearMap.reduceModIdeal_apply, LinearMap.comp_apply]
  map_zero' := (LinearMap.reduceModIdeal I).map_zero
  map_add' f g := (LinearMap.reduceModIdeal I).map_add f g

@[scoped simp]
theorem reduceEndModIdealRingHom_apply {M : Type*} [AddCommGroup M] [Module R M]
    (I : Ideal R) (G : Module.End R M) :
    reduceEndModIdealRingHom I G = G.reduceModIdeal I :=
  rfl

private lemma reduceModIdeal_smul_mk {M : Type*} [AddCommGroup M] [Module R M]
    (I : Ideal R) (r : R) (G : Module.End R M) :
    (r • G).reduceModIdeal I = Ideal.Quotient.mk I r • G.reduceModIdeal I := by
  apply LinearMap.ext
  intro x
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.smul_apply, LinearMap.reduceModIdeal_apply]
  rfl

/-- Polynomial evaluation commutes with `reduceEndModIdealRingHom I` and coefficientwise reduction
`P.map (Ideal.Quotient.mk I)`. -/
theorem aeval_reduceModIdeal_map {M : Type*} [AddCommGroup M] [Module R M]
    (I : Ideal R) (G : Module.End R M) (P : R[X]) :
    Polynomial.aeval (G.reduceModIdeal I) (P.map (Ideal.Quotient.mk I)) =
      (Polynomial.aeval G P).reduceModIdeal I := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.map_add, map_add, map_add, ihp, ihq, map_add]
  | monomial k r =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rw [smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]
    rw [reduceModIdeal_smul_mk]
    congr 1
    exact ((reduceEndModIdealRingHom I).map_pow G k).symm

/-- The induced residual `(R ⧸ I)`-linear endomorphism on `L ⧸ (I • ⊤ : Submodule R L)` associated
to an `R`-linear endomorphism `F : Module.End R V` leaving `L : Submodule R V` invariant. -/
noncomputable def residualEnd (F : Module.End R V) {L : Submodule R V}
    (hL : ∀ x ∈ L, F x ∈ L) (I : Ideal R) :
    Module.End (R ⧸ I) (L ⧸ (I • ⊤ : Submodule R L)) :=
  (F.restrict hL).reduceModIdeal I

@[scoped simp]
theorem residualEnd_mk (F : Module.End R V) {L : Submodule R V}
    (hL : ∀ x ∈ L, F x ∈ L) (I : Ideal R) (x : L) :
    residualEnd F hL I (Submodule.Quotient.mk (p := (I • ⊤ : Submodule R L)) x) =
      Submodule.Quotient.mk (p := (I • ⊤ : Submodule R L)) (F.restrict hL x) :=
  rfl

/-- If `P : R[X]` annihilates `F.restrict hL` on `L`, then `P.map (Ideal.Quotient.mk I)` annihilates
`residualEnd F hL I` on `L ⧸ (I • ⊤ : Submodule R L)`. -/
theorem aeval_residualEnd_eq_zero_of_restrict (F : Module.End R V) {L : Submodule R V}
    (hL : ∀ x ∈ L, F x ∈ L) (I : Ideal R) {P : R[X]}
    (hP : Polynomial.aeval (F.restrict hL) P = 0) :
    Polynomial.aeval (residualEnd F hL I) (P.map (Ideal.Quotient.mk I)) = 0 := by
  rw [residualEnd, aeval_reduceModIdeal_map, hP, map_zero]

/-- If `P : R[X]` annihilates `F` on `V`, then `P.map (Ideal.Quotient.mk I)` annihilates
`residualEnd F hL I` on `L ⧸ (I • ⊤ : Submodule R L)`. -/
theorem aeval_residualEnd_eq_zero (F : Module.End R V) {L : Submodule R V}
    (hL : ∀ x ∈ L, F x ∈ L) (I : Ideal R) {P : R[X]}
    (hP : Polynomial.aeval F P = 0) :
    Polynomial.aeval (residualEnd F hL I) (P.map (Ideal.Quotient.mk I)) = 0 :=
  aeval_residualEnd_eq_zero_of_restrict F hL I (aeval_restrict_eq_zero F hL hP)

/-- **Modulo-`I` Residual Eichler–Shimura–Satake Congruence (from Lattice Vanishing)**: if
`satakeOperatorProd (F.restrict hL) β = 0` on `L`, then for every ideal `I : Ideal R`,
`satakeOperatorProd (residualEnd F hL I) (fun i => Ideal.Quotient.mk I (β i)) = 0`. -/
theorem residualEnd_satake_prod_eq_zero_of_restrict {n : ℕ} (F : Module.End R V)
    {L : Submodule R V} (hL : ∀ x ∈ L, F x ∈ L) (I : Ideal R) (β : Fin n → R)
    (hP : satakeOperatorProd (F.restrict hL) β = 0) :
    satakeOperatorProd (residualEnd F hL I) (fun i => Ideal.Quotient.mk I (β i)) = 0 := by
  rw [← aeval_satakeLinearPoly, ← map_satakeLinearPoly]
  apply aeval_residualEnd_eq_zero_of_restrict F hL I
  rw [aeval_satakeLinearPoly]
  exact hP

/-- **Modulo-`I` Residual Eichler–Shimura–Satake Congruence (from Ambient Vanishing)**: if
`satakeOperatorProd F β = 0` on `V` (equivalently `aeval F (∏ i, (X - C (β i))) = 0`), then for
every ideal `I : Ideal R`, the residual product of shifted operators vanishes on
`L ⧸ (I • ⊤ : Submodule R L)`. -/
theorem residualEnd_satake_prod_eq_zero {n : ℕ} (F : Module.End R V)
    {L : Submodule R V} (hL : ∀ x ∈ L, F x ∈ L) (I : Ideal R) (β : Fin n → R)
    (hP : satakeOperatorProd F β = 0) :
    (List.ofFn fun i : Fin n =>
      residualEnd F hL I - (Ideal.Quotient.mk I (β i)) • 1).prod = 0 :=
  residualEnd_satake_prod_eq_zero_of_restrict F hL I β
    (satakeOperatorProd_restrict_eq_zero F hL β hP)

/-- **Modulo-`I` Residual Eichler–Shimura–Satake Congruence (from Ambient `charpoly`)**: if `V` is
finite free over `R` and `F.charpoly = ∏ i : Fin n, (X - C (β i))`, then for every `F`-invariant
submodule `L` and every ideal `I : Ideal R`,
`satakeOperatorProd (residualEnd F hL I) (fun i => Ideal.Quotient.mk I (β i)) = 0`. -/
theorem residualEnd_satake_prod_eq_zero_of_charpoly [Module.Free R V] [Module.Finite R V]
    {n : ℕ} (F : Module.End R V) {L : Submodule R V} (hL : ∀ x ∈ L, F x ∈ L)
    (I : Ideal R) (β : Fin n → R)
    (hchar : F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) :
    satakeOperatorProd (residualEnd F hL I) (fun i => Ideal.Quotient.mk I (β i)) = 0 :=
  residualEnd_satake_prod_eq_zero F hL I β (satakeOperatorProd_eq_zero_of_charpoly F β hchar)

/-- **Modulo-`I` Residual Eichler–Shimura–Satake Congruence (from Lattice `charpoly`)**: if the
invariant lattice `L` itself is finite free over `R` and
`(F.restrict hL).charpoly = ∏ i : Fin n, (X - C (β i))`, then
`satakeOperatorProd (residualEnd F hL I) (fun i => Ideal.Quotient.mk I (β i)) = 0`. -/
theorem residualEnd_satake_prod_eq_zero_of_restrict_charpoly {L : Submodule R V}
    [Module.Free R L] [Module.Finite R L] {n : ℕ} (F : Module.End R V)
    (hL : ∀ x ∈ L, F x ∈ L) (I : Ideal R) (β : Fin n → R)
    (hchar : (F.restrict hL).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i))) :
    satakeOperatorProd (residualEnd F hL I) (fun i => Ideal.Quotient.mk I (β i)) = 0 :=
  residualEnd_satake_prod_eq_zero_of_restrict F hL I β
    (satakeOperatorProd_eq_zero_of_charpoly (F.restrict hL) β hchar)

/-- Quadratic modulo-`I` Eichler–Shimura congruence on `L ⧸ (I • ⊤ : Submodule R L)`. -/
theorem residualEnd_quadratic_congruence [Module.Free R V] [Module.Finite R V]
    (F : Module.End R V) {L : Submodule R V} (hL : ∀ x ∈ L, F x ∈ L)
    (I : Ideal R) (β : Fin 2 → R)
    (hchar : F.charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (β i))) :
    residualEnd F hL I ^ 2 -
        Ideal.Quotient.mk I (β 0 + β 1) • residualEnd F hL I +
        Ideal.Quotient.mk I (β 0 * β 1) • 1 = 0 := by
  have hprod := residualEnd_satake_prod_eq_zero_of_charpoly F hL I β hchar
  rw [satakeOperatorProd_fin_two, ← map_add, ← map_mul] at hprod
  exact hprod

/-- Compatibility of `residualEnd` across nested ideals `I ≤ J` (such as `𝔪 ^ (r + 1) ≤ 𝔪 ^ r`):
the natural quotient transition map `Submodule.factor` intertwines the two residual actions. -/
theorem factor_residualEnd_apply (F : Module.End R V) {L : Submodule R V}
    (hL : ∀ x ∈ L, F x ∈ L) {I J : Ideal R} (hIJ : I ≤ J)
    (x : L ⧸ (I • ⊤ : Submodule R L)) :
    Submodule.factor (Submodule.smul_mono_left hIJ) (residualEnd F hL I x) =
      residualEnd F hL J (Submodule.factor (Submodule.smul_mono_left hIJ) x) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end LatticeAndResidual

/-! ### 4. Distinct Satake parameters and Lagrange spectral idempotents -/

section LagrangeSpectral

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- The `i`-th Lagrange spectral projector associated to `F : Module.End K V` and Satake
parameters `β : Fin n → K`, defined as the ordered product over `j ≠ i` of
`(β i - β j)⁻¹ • (F - β j • 1)`. -/
noncomputable def lagrangeIdempotent {n : ℕ} (F : Module.End K V) (β : Fin n → K)
    (i : Fin n) : Module.End K V :=
  (((List.finRange n).filter (· ≠ i)).map fun j => (β i - β j)⁻¹ • (F - β j • 1)).prod

/-- Evaluating the Mathlib Lagrange basis polynomial `Lagrange.basis Finset.univ β i` at `F` yields
`lagrangeIdempotent F β i`. -/
theorem aeval_lagrange_basis {n : ℕ} (F : Module.End K V) (β : Fin n → K) (i : Fin n) :
    Polynomial.aeval F (Lagrange.basis Finset.univ β i) = lagrangeIdempotent F β i := by
  let l : List (Fin n) := (List.finRange n).filter (· ≠ i)
  have hl : l.Nodup := (List.nodup_finRange n).filter _
  have hfin : l.toFinset = Finset.univ.erase i := by
    ext j
    simp [l, Finset.mem_erase]
  rw [Lagrange.basis, ← hfin, List.prod_toFinset _ hl]
  rw [aeval_list_prod, List.map_map, lagrangeIdempotent]
  congr 2
  funext j
  change Polynomial.aeval F (Lagrange.basisDivisor (β i) (β j)) =
    (β i - β j)⁻¹ • (F - β j • 1)
  rw [Lagrange.basisDivisor, map_mul, Polynomial.aeval_C, aeval_X_sub_C_end]
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Factoring `(X - C (β i)) * Lagrange.basis Finset.univ β i` in `K[X]` as a scalar multiple of
`satakeLinearPoly β`. -/
private lemma X_sub_C_mul_lagrange_basis {n : ℕ} (β : Fin n → K) (i : Fin n) :
    (Polynomial.X - Polynomial.C (β i)) * Lagrange.basis Finset.univ β i =
      Polynomial.C (∏ j ∈ Finset.univ.erase i, (β i - β j)⁻¹) * satakeLinearPoly β := by
  rw [Lagrange.basis]
  have hprod :
      (∏ j ∈ Finset.univ.erase i, Lagrange.basisDivisor (β i) (β j)) =
        (∏ j ∈ Finset.univ.erase i, Polynomial.C (β i - β j)⁻¹) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (β j)) := by
    rw [← Finset.prod_mul_distrib]
    rfl
  rw [hprod, ← mul_assoc, mul_comm (Polynomial.X - Polynomial.C (β i)), mul_assoc]
  rw [Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (β j))
    (Finset.mem_univ i)]
  rw [← map_prod, satakeLinearPoly]

/-- When `0 < n` and `β` is injective, the Lagrange operators sum to `1` unconditionally. -/
theorem sum_lagrangeIdempotent_of_pos {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hβ : Function.Injective β) (hn : 0 < n) :
    ∑ i : Fin n, lagrangeIdempotent F β i = 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have haeval := congrArg (Polynomial.aeval F) (Lagrange.sum_basis hβ.injOn hne)
  rw [map_sum, map_one] at haeval
  refine (Finset.sum_congr rfl ?_).trans haeval
  intro i _
  exact (aeval_lagrange_basis F β i).symm

/-- **Partition of Unity**: if `β : Fin n → K` is injective and `satakeOperatorProd F β = 0`, then
`∑ i : Fin n, lagrangeIdempotent F β i = 1` for every `n : ℕ`. -/
theorem sum_lagrangeIdempotent {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hβ : Function.Injective β) (hprod : satakeOperatorProd F β = 0) :
    ∑ i : Fin n, lagrangeIdempotent F β i = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [satakeOperatorProd_zero] at hprod
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact hprod.symm
  · exact sum_lagrangeIdempotent_of_pos F hβ hn

/-- Left annihilation by the `i`-th linear factor: `(F - β i • 1) * lagrangeIdempotent F β i = 0`
whenever `satakeOperatorProd F β = 0`. -/
theorem sub_smul_mul_lagrangeIdempotent {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hprod : satakeOperatorProd F β = 0) (i : Fin n) :
    (F - β i • 1) * lagrangeIdempotent F β i = 0 := by
  rw [← aeval_X_sub_C_end, ← aeval_lagrange_basis, ← map_mul]
  rw [X_sub_C_mul_lagrange_basis, map_mul, aeval_satakeLinearPoly, hprod, mul_zero]

/-- Right annihilation by the `i`-th linear factor: `lagrangeIdempotent F β i * (F - β i • 1) = 0`
whenever `satakeOperatorProd F β = 0`. -/
theorem lagrangeIdempotent_mul_sub_smul {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hprod : satakeOperatorProd F β = 0) (i : Fin n) :
    lagrangeIdempotent F β i * (F - β i • 1) = 0 := by
  rw [← aeval_lagrange_basis, ← aeval_X_sub_C_end, ← map_mul, mul_comm]
  rw [X_sub_C_mul_lagrange_basis, map_mul, aeval_satakeLinearPoly, hprod, mul_zero]

/-- **Left Eigenspace Intertwining**: when `satakeOperatorProd F β = 0`, we have
`F * lagrangeIdempotent F β i = β i • lagrangeIdempotent F β i`. -/
theorem mul_lagrangeIdempotent_eq_smul {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hprod : satakeOperatorProd F β = 0) (i : Fin n) :
    F * lagrangeIdempotent F β i = β i • lagrangeIdempotent F β i := by
  have h := sub_smul_mul_lagrangeIdempotent F hprod i
  rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h
  exact h

/-- **Right Eigenspace Intertwining**: when `satakeOperatorProd F β = 0`, we have
`lagrangeIdempotent F β i * F = β i • lagrangeIdempotent F β i`. -/
theorem lagrangeIdempotent_mul_eq_smul {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hprod : satakeOperatorProd F β = 0) (i : Fin n) :
    lagrangeIdempotent F β i * F = β i • lagrangeIdempotent F β i := by
  have h := lagrangeIdempotent_mul_sub_smul F hprod i
  rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h
  exact h

/-- The range of `lagrangeIdempotent F β i` is contained in `Module.End.eigenspace F (β i)`. -/
theorem range_lagrangeIdempotent_le_eigenspace {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hprod : satakeOperatorProd F β = 0) (i : Fin n) :
    LinearMap.range (lagrangeIdempotent F β i) ≤ Module.End.eigenspace F (β i) := by
  rintro v ⟨w, rfl⟩
  rw [Module.End.mem_eigenspace_iff]
  change (F * lagrangeIdempotent F β i) w = β i • lagrangeIdempotent F β i w
  rw [mul_lagrangeIdempotent_eq_smul F hprod i]
  rfl

/-- **Mutual Orthogonality**: if `β` is injective and `satakeOperatorProd F β = 0`, then
`lagrangeIdempotent F β i * lagrangeIdempotent F β j = 0` for `i ≠ j`. -/
theorem lagrangeIdempotent_mul_of_ne {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hβ : Function.Injective β) (hprod : satakeOperatorProd F β = 0)
    {i j : Fin n} (hij : i ≠ j) :
    lagrangeIdempotent F β i * lagrangeIdempotent F β j = 0 := by
  have h1 :
      β i • (lagrangeIdempotent F β i * lagrangeIdempotent F β j) =
        (lagrangeIdempotent F β i * F) * lagrangeIdempotent F β j := by
    rw [lagrangeIdempotent_mul_eq_smul F hprod i, smul_mul_assoc]
  have h2 :
      (lagrangeIdempotent F β i * F) * lagrangeIdempotent F β j =
        β j • (lagrangeIdempotent F β i * lagrangeIdempotent F β j) := by
    rw [mul_assoc, mul_lagrangeIdempotent_eq_smul F hprod j, mul_smul_comm]
  have hsub :
      (β i - β j) • (lagrangeIdempotent F β i * lagrangeIdempotent F β j) = 0 := by
    rw [sub_smul, h1.trans h2, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hβ.ne hij))

/-- **Idempotence**: if `β` is injective and `satakeOperatorProd F β = 0`, then
`(lagrangeIdempotent F β i) ^ 2 = lagrangeIdempotent F β i` for every `i : Fin n`. -/
theorem lagrangeIdempotent_sq {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hβ : Function.Injective β) (hprod : satakeOperatorProd F β = 0) (i : Fin n) :
    lagrangeIdempotent F β i ^ 2 = lagrangeIdempotent F β i := by
  have hsum :
      lagrangeIdempotent F β i * (∑ j : Fin n, lagrangeIdempotent F β j) =
        lagrangeIdempotent F β i * 1 :=
    congrArg (fun G => lagrangeIdempotent F β i * G) (sum_lagrangeIdempotent F hβ hprod)
  rw [Finset.mul_sum, mul_one] at hsum
  rw [Finset.sum_eq_single i] at hsum
  · rw [sq]
    exact hsum
  · intro j _ hji
    exact lagrangeIdempotent_mul_of_ne F hβ hprod hji.symm
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Action of any polynomial `aeval F P` on a `μ`-eigenvector of `F`. -/
private lemma aeval_apply_of_eigenvector (F : Module.End K V) {v : V} {μ : K}
    (hv : F v = μ • v) (P : K[X]) :
    Polynomial.aeval F P v = P.eval μ • v := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, LinearMap.add_apply, ihp, ihq, Polynomial.eval_add, add_smul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply]
    have hpow : ∀ m : ℕ, (F ^ m) v = (μ ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ihm, map_smul, hv,
          smul_smul, pow_succ]
    rw [hpow k, smul_smul]

/-- Action of `lagrangeIdempotent F β i` on an eigenvector `v` of `F` with eigenvalue `β j`: it
acts as the identity when `i = j` and as `0` when `i ≠ j`. -/
theorem lagrangeIdempotent_apply_of_eigenvector {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hβ : Function.Injective β) {i j : Fin n} {v : V} (hv : F v = β j • v) :
    lagrangeIdempotent F β i v = if i = j then v else 0 := by
  rw [← aeval_lagrange_basis, aeval_apply_of_eigenvector F hv]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Lagrange.eval_basis_self hβ.injOn (Finset.mem_univ i), one_smul]
  · simp only [hij, ↓reduceIte, Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), zero_smul]

/-- **Exact Eigenspace Characterization**: when `β` is injective and `satakeOperatorProd F β = 0`,
`LinearMap.range (lagrangeIdempotent F β i)` equals `Module.End.eigenspace F (β i)`. -/
theorem range_lagrangeIdempotent_eq_eigenspace {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hβ : Function.Injective β) (hprod : satakeOperatorProd F β = 0) (i : Fin n) :
    LinearMap.range (lagrangeIdempotent F β i) = Module.End.eigenspace F (β i) := by
  refine le_antisymm (range_lagrangeIdempotent_le_eigenspace F hprod i) ?_
  intro v hv
  rw [Module.End.mem_eigenspace_iff] at hv
  refine ⟨v, ?_⟩
  rw [lagrangeIdempotent_apply_of_eigenvector F hβ hv]
  simp

private lemma lagrangeIdempotent_ne_zero_of_eigenvector {n : ℕ} (F : Module.End K V)
    {β : Fin n → K} (hβ : Function.Injective β) {i : Fin n} {v : V}
    (hv : F v = β i • v) (hv0 : v ≠ 0) :
    lagrangeIdempotent F β i ≠ 0 := by
  intro hzero
  have happ := LinearMap.congr_fun hzero v
  rw [LinearMap.zero_apply, lagrangeIdempotent_apply_of_eigenvector F hβ hv] at happ
  simp only [↓reduceIte] at happ
  exact hv0 happ

/-- **Spectral Reconstruction**: if `β` is injective and `satakeOperatorProd F β = 0`, then
`F = ∑ i : Fin n, β i • lagrangeIdempotent F β i`. -/
theorem spectral_sum_lagrangeIdempotent {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hβ : Function.Injective β) (hprod : satakeOperatorProd F β = 0) :
    ∑ i : Fin n, β i • lagrangeIdempotent F β i = F := by
  calc
    ∑ i : Fin n, β i • lagrangeIdempotent F β i =
        ∑ i : Fin n, F * lagrangeIdempotent F β i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact (mul_lagrangeIdempotent_eq_smul F hprod i).symm
    _ = F * ∑ i : Fin n, lagrangeIdempotent F β i := (Finset.mul_sum _ _ _).symm
    _ = F * 1 := by rw [sum_lagrangeIdempotent F hβ hprod]
    _ = F := mul_one F

/-- Functional calculus over Lagrange idempotents: for every polynomial `P : K[X]`,
`Polynomial.aeval F P = ∑ i : Fin n, P.eval (β i) • lagrangeIdempotent F β i`. -/
theorem aeval_eq_sum_lagrangeIdempotent {n : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hβ : Function.Injective β) (hprod : satakeOperatorProd F β = 0) (P : K[X]) :
    Polynomial.aeval F P = ∑ i : Fin n, P.eval (β i) • lagrangeIdempotent F β i := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Polynomial.eval_add, add_smul]
  | monomial k c =>
    have hpow : ∀ m : ℕ, F ^ m = ∑ i : Fin n, (β i ^ m) • lagrangeIdempotent F β i := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, ← sum_lagrangeIdempotent F hβ hprod]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [pow_zero, one_smul]
      | succ m ihm =>
        rw [pow_succ', ihm, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [mul_smul_comm, mul_lagrangeIdempotent_eq_smul F hprod i, smul_smul, mul_comm,
          ← pow_succ']
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hpow k, Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Polynomial.eval_monomial, smul_smul]

/-- An endomorphism annihilated by `satakeOperatorProd F β` for injective `β : Fin n → K` is
automatically semisimple (`F.IsSemisimple`), without any finite-dimensionality assumption on `V`. -/
theorem isSemisimple_of_injective_satakeOperatorProd {n : ℕ} (F : Module.End K V)
    {β : Fin n → K} (hβ : Function.Injective β) (hprod : satakeOperatorProd F β = 0) :
    F.IsSemisimple := by
  have hsq : Squarefree (satakeLinearPoly β) := by
    rw [satakeLinearPoly]
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro i _ j _ hij
      exact (Polynomial.pairwise_coprime_X_sub_C hβ hij).isRelPrime
    · intro i _
      exact (Polynomial.irreducible_X_sub_C (β i)).squarefree
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq
  rw [aeval_satakeLinearPoly]
  exact hprod

end LagrangeSpectral

/-! ### 5. Concrete ground producers and the non-semisimple Jordan counterexample -/

section GroundProducers

/-! #### Producer 1: Integral degree-`2` Hecke companion matrix on `ℤ × ℤ` and mod-`I` reduction -/

/-- The `2 × 2` companion Hecke matrix `![![0, -p], ![1, a_p]]` over any commutative ring `R`. -/
def heckeMatrix {R : Type u} [CommRing R] (p a_p : R) : Matrix (Fin 2) (Fin 2) R :=
  ![![0, -p], ![1, a_p]]

/-- Canonical `R`-linear equivalence `(Fin 2 → R) ≃ₗ[R] R × R` sending `v ↦ (v 0, v 1)`. -/
def finTwoProdEquiv (R : Type u) [CommRing R] : (Fin 2 → R) ≃ₗ[R] R × R where
  toFun v := (v 0, v 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ![x.1, x.2]
  left_inv v := by
    ext i
    fin_cases i
    · rfl
    · rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Standard `Fin 2`-indexed `R`-basis `((1, 0), (0, 1))` of `R × R`. -/
noncomputable def prodFinTwoBasis (R : Type u) [CommRing R] : Module.Basis (Fin 2) R (R × R) :=
  (Pi.basisFun R (Fin 2)).map (finTwoProdEquiv R)

/-- The integral degree-`2` Hecke endomorphism on `ℤ × ℤ` represented in the standard basis by
`heckeMatrix p a_p = ![![0, -p], ![1, a_p]]`. -/
noncomputable def heckeProdEnd (p a_p : ℤ) : Module.End ℤ (ℤ × ℤ) :=
  Matrix.toLin (prodFinTwoBasis ℤ) (prodFinTwoBasis ℤ) (heckeMatrix p a_p)

@[scoped simp]
theorem heckeMatrix_trace {R : Type u} [CommRing R] (p a_p : R) :
    (heckeMatrix p a_p).trace = a_p := by
  rw [Matrix.trace_fin_two]
  simp [heckeMatrix]

@[scoped simp]
theorem heckeMatrix_det {R : Type u} [CommRing R] (p a_p : R) :
    (heckeMatrix p a_p).det = p := by
  rw [Matrix.det_fin_two]
  simp [heckeMatrix]

theorem heckeMatrix_charpoly {R : Type u} [CommRing R] [Nontrivial R] (p a_p : R) :
    (heckeMatrix p a_p).charpoly =
      Polynomial.X ^ 2 - Polynomial.C a_p * Polynomial.X + Polynomial.C p := by
  rw [Matrix.charpoly_fin_two, heckeMatrix_trace, heckeMatrix_det]

/-- Explicit coordinate formula for `heckeProdEnd p a_p` on `(x, y) : ℤ × ℤ`. -/
@[scoped simp]
theorem heckeProdEnd_apply (p a_p x y : ℤ) :
    heckeProdEnd p a_p (x, y) = (-p * y, x + a_p * y) := by
  rw [heckeProdEnd, Matrix.toLin_apply]
  have hrepr : (prodFinTwoBasis ℤ).repr (x, y) = ![x, y] := by
    ext i
    fin_cases i
    · rfl
    · rfl
  rw [hrepr]
  simp [prodFinTwoBasis, finTwoProdEquiv, heckeMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

theorem heckeProdEnd_trace (p a_p : ℤ) :
    LinearMap.trace ℤ (ℤ × ℤ) (heckeProdEnd p a_p) = a_p := by
  rw [heckeProdEnd, Matrix.trace_toLin_eq, heckeMatrix_trace]

theorem heckeProdEnd_det (p a_p : ℤ) :
    LinearMap.det (heckeProdEnd p a_p) = p := by
  rw [heckeProdEnd, LinearMap.det_toLin, heckeMatrix_det]

theorem heckeProdEnd_charpoly (p a_p : ℤ) :
    (heckeProdEnd p a_p).charpoly =
      Polynomial.X ^ 2 - Polynomial.C a_p * Polynomial.X + Polynomial.C p := by
  rw [heckeProdEnd, Matrix.charpoly_toLin, heckeMatrix_charpoly]

/-- Unconditional quadratic Eichler–Shimura identity `F ^ 2 - a_p • F + p • 1 = 0` on `ℤ × ℤ` for
every `(p, a_p : ℤ)`. -/
theorem heckeProdEnd_quadratic_congruence (p a_p : ℤ) :
    heckeProdEnd p a_p ^ 2 - a_p • heckeProdEnd p a_p + p • 1 = 0 := by
  have hch := LinearMap.aeval_self_charpoly (heckeProdEnd p a_p)
  rw [heckeProdEnd_charpoly] at hch
  simpa only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using hch

/-- Characteristic polynomial factorization of `heckeProdEnd (β 0 * β 1) (β 0 + β 1)` for split
integral Satake parameters `β : Fin 2 → ℤ`. -/
theorem heckeProdEnd_split_charpoly (β : Fin 2 → ℤ) :
    (heckeProdEnd (β 0 * β 1) (β 0 + β 1)).charpoly =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C (β i)) := by
  rw [heckeProdEnd_charpoly, ← satakeLinearPoly, satakeLinearPoly_fin_two]

/-- Integral Satake operator vanishing on `ℤ × ℤ` for `heckeProdEnd (β 0 * β 1) (β 0 + β 1)`. -/
theorem heckeProdEnd_split_satake_eq_zero (β : Fin 2 → ℤ) :
    satakeOperatorProd (heckeProdEnd (β 0 * β 1) (β 0 + β 1)) β = 0 :=
  satakeOperatorProd_eq_zero_of_charpoly _ β (heckeProdEnd_split_charpoly β)

/-- Modulo-`I` residual Eichler–Shimura congruence for `heckeProdEnd (β 0 * β 1) (β 0 + β 1)` on
any invariant sublattice `L : Submodule ℤ (ℤ × ℤ)` and any ideal `I : Ideal ℤ`. -/
theorem heckeProdEnd_residual_satake_eq_zero (β : Fin 2 → ℤ)
    (L : Submodule ℤ (ℤ × ℤ))
    (hL : ∀ x ∈ L, heckeProdEnd (β 0 * β 1) (β 0 + β 1) x ∈ L) (I : Ideal ℤ) :
    satakeOperatorProd
        (residualEnd (heckeProdEnd (β 0 * β 1) (β 0 + β 1)) hL I)
        (fun i => Ideal.Quotient.mk I (β i)) = 0 :=
  residualEnd_satake_prod_eq_zero_of_charpoly _ hL I β (heckeProdEnd_split_charpoly β)

/-- Explicit proper rank-`1` Eisenstein sublattice `ℤ ∙ (-p, 1) ≤ ℤ × ℤ`, invariant under the
Eisenstein Hecke operator `heckeProdEnd p (1 + p)`. -/
def eisensteinSublattice (p : ℤ) : Submodule ℤ (ℤ × ℤ) :=
  Submodule.span ℤ {(-p, (1 : ℤ))}

theorem heckeProdEnd_eisenstein_mapsTo (p : ℤ) :
    ∀ x ∈ eisensteinSublattice p, heckeProdEnd p (1 + p) x ∈ eisensteinSublattice p := by
  intro x hx
  rw [eisensteinSublattice, Submodule.mem_span_singleton] at hx ⊢
  rcases hx with ⟨c, rfl⟩
  refine ⟨c, ?_⟩
  ext
  · simp [heckeProdEnd_apply]
    ring
  · simp [heckeProdEnd_apply]
    ring

/-- Concrete non-vacuous modulo-`I` Eisenstein Hecke congruence on `eisensteinSublattice p`. -/
theorem eisensteinSublattice_residual_congruence (p : ℤ) (I : Ideal ℤ) :
    (eisensteinSublattice p ≠ ⊥ ∧ eisensteinSublattice p ≠ ⊤) ∧
      satakeOperatorProd
          (residualEnd (heckeProdEnd p (1 + p)) (heckeProdEnd_eisenstein_mapsTo p) I)
          (fun i => Ideal.Quotient.mk I (![1, p] i)) = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hbot
    have hmem : (-p, (1 : ℤ)) ∈ eisensteinSublattice p :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.snd hmem)
  · intro htop
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ eisensteinSublattice p := by
      rw [htop]
      exact Submodule.mem_top
    rw [eisensteinSublattice, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc0 : c = 0 := by simpa using congrArg Prod.snd hc
    subst hc0
    have h01 : (0 : ℤ) = 1 := by simpa using congrArg Prod.fst hc
    exact zero_ne_one h01
  · have hp : (1 : ℤ) * p = p := one_mul p
    have hchar :
        (heckeProdEnd p (1 + p)).charpoly =
          ∏ i : Fin 2, (Polynomial.X - Polynomial.C (![1, p] i)) := by
      simpa [hp] using heckeProdEnd_split_charpoly ![1, p]
    exact residualEnd_satake_prod_eq_zero_of_charpoly (heckeProdEnd p (1 + p))
      (heckeProdEnd_eisenstein_mapsTo p) I ![1, p] hchar

/-! #### Producer 2: Non-diagonal degree-`3` operator over `ℚ` with Lagrange projectors -/

/-- Non-diagonal upper-triangular `3 × 3` rational matrix with eigenvalues `1, 2, 3`. -/
def cubicUpperMatrix : Matrix (Fin 3) (Fin 3) ℚ := ![![1, 1, 0], ![0, 2, 1], ![0, 0, 3]]

/-- The associated rational linear endomorphism on `Fin 3 → ℚ`. -/
def cubicUpperEnd : Module.End ℚ (Fin 3 → ℚ) := Matrix.toLin' cubicUpperMatrix

/-- Distinct Satake parameter tuple `![1, 2, 3] : Fin 3 → ℚ` for `cubicUpperEnd`. -/
def cubicUpperParams : Fin 3 → ℚ := ![1, 2, 3]

theorem cubicUpperMatrix_offDiag_ne_zero : cubicUpperMatrix 0 1 ≠ 0 := by
  norm_num [cubicUpperMatrix]

theorem cubicUpperParams_injective : Function.Injective cubicUpperParams := by
  decide

theorem cubicUpperMatrix_charpoly :
    cubicUpperMatrix.charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (cubicUpperParams i)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Fin.prod_univ_three]
  simp
  simp [cubicUpperMatrix, cubicUpperParams]

theorem cubicUpperEnd_charpoly :
    cubicUpperEnd.charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (cubicUpperParams i)) := by
  rw [cubicUpperEnd, Matrix.charpoly_toLin', cubicUpperMatrix_charpoly]

theorem cubicUpperEnd_satake_eq_zero :
    satakeOperatorProd cubicUpperEnd cubicUpperParams = 0 :=
  satakeOperatorProd_eq_zero_of_charpoly cubicUpperEnd cubicUpperParams cubicUpperEnd_charpoly

/-- Explicit cubic Eichler–Shimura equation `F₃ ^ 3 - 6 • F₃ ^ 2 + 11 • F₃ - 6 • 1 = 0`. -/
theorem cubicUpperEnd_cubic_identity :
    cubicUpperEnd ^ 3 - (6 : ℚ) • cubicUpperEnd ^ 2 +
        (11 : ℚ) • cubicUpperEnd - (6 : ℚ) • 1 = 0 := by
  have h := (cubic_eichler_shimura cubicUpperEnd cubicUpperParams cubicUpperEnd_charpoly).1
  have he1 : cubicElemSymm1 cubicUpperParams = 6 := by
    norm_num [cubicElemSymm1, cubicUpperParams]
  have he2 : cubicElemSymm2 cubicUpperParams = 11 := by
    norm_num [cubicElemSymm2, cubicUpperParams]
  have he3 : cubicElemSymm3 cubicUpperParams = 6 := by
    norm_num [cubicElemSymm3, cubicUpperParams]
  rw [he1, he2, he3] at h
  exact h

private lemma cubicUpperEnd_apply_vec (v : Fin 3 → ℚ) :
    cubicUpperEnd v =
      ![v 0 + v 1, 2 * v 1 + v 2, 3 * v 2] := by
  ext k
  rw [cubicUpperEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases k
  · simp [cubicUpperMatrix]
  · simp [cubicUpperMatrix]
  · simp [cubicUpperMatrix]

private lemma vec3_ne_zero_of_zero_eq_one {v : Fin 3 → ℚ} (h : v 0 = 1) : v ≠ 0 := by
  intro hv
  have h0 : v 0 = 0 := congrFun hv 0
  rw [h] at h0
  exact one_ne_zero h0

private lemma cubicUpperEnd_eigenvector (i : Fin 3) :
    ∃ v : Fin 3 → ℚ, v ≠ 0 ∧ cubicUpperEnd v = cubicUpperParams i • v := by
  fin_cases i
  · refine ⟨![1, 0, 0], vec3_ne_zero_of_zero_eq_one rfl, ?_⟩
    rw [cubicUpperEnd_apply_vec]
    ext k
    fin_cases k
    · norm_num [cubicUpperParams]
    · norm_num [cubicUpperParams]
    · norm_num [cubicUpperParams]
  · refine ⟨![1, 1, 0], vec3_ne_zero_of_zero_eq_one rfl, ?_⟩
    rw [cubicUpperEnd_apply_vec]
    ext k
    fin_cases k
    · norm_num [cubicUpperParams]
    · norm_num [cubicUpperParams]
    · norm_num [cubicUpperParams]
  · refine ⟨![1, 2, 2], vec3_ne_zero_of_zero_eq_one rfl, ?_⟩
    rw [cubicUpperEnd_apply_vec]
    ext k
    fin_cases k
    · norm_num [cubicUpperParams]
    · norm_num [cubicUpperParams]
    · norm_num [cubicUpperParams]

/-- Complete concrete spectral decomposition of `cubicUpperEnd` into three nonzero mutually
orthogonal Lagrange idempotents over `ℚ`. -/
theorem cubicUpperEnd_lagrange_decomposition :
    (∑ i : Fin 3, lagrangeIdempotent cubicUpperEnd cubicUpperParams i = 1) ∧
      (∀ i : Fin 3,
        lagrangeIdempotent cubicUpperEnd cubicUpperParams i ^ 2 =
          lagrangeIdempotent cubicUpperEnd cubicUpperParams i) ∧
      (∀ i j : Fin 3, i ≠ j →
        lagrangeIdempotent cubicUpperEnd cubicUpperParams i *
          lagrangeIdempotent cubicUpperEnd cubicUpperParams j = 0) ∧
      (∀ i : Fin 3,
        cubicUpperEnd * lagrangeIdempotent cubicUpperEnd cubicUpperParams i =
          cubicUpperParams i • lagrangeIdempotent cubicUpperEnd cubicUpperParams i) ∧
      (∑ i : Fin 3,
        cubicUpperParams i • lagrangeIdempotent cubicUpperEnd cubicUpperParams i =
          cubicUpperEnd) ∧
      (∀ i : Fin 3, lagrangeIdempotent cubicUpperEnd cubicUpperParams i ≠ 0) := by
  have hinj := cubicUpperParams_injective
  have hprod := cubicUpperEnd_satake_eq_zero
  refine ⟨sum_lagrangeIdempotent cubicUpperEnd hinj hprod,
    lagrangeIdempotent_sq cubicUpperEnd hinj hprod,
    fun i j hij => lagrangeIdempotent_mul_of_ne cubicUpperEnd hinj hprod hij,
    mul_lagrangeIdempotent_eq_smul cubicUpperEnd hprod,
    spectral_sum_lagrangeIdempotent cubicUpperEnd hinj hprod, ?_⟩
  intro i
  obtain ⟨v, hv0, hv⟩ := cubicUpperEnd_eigenvector i
  exact lagrangeIdempotent_ne_zero_of_eigenvector cubicUpperEnd hinj hv hv0

/-! #### Producer 3 & Sharpness Counterexample: Repeated-eigenvalue Jordan block over `ℚ` -/

/-- The `2 × 2` Jordan block `![![b, 1], ![0, b]]` over `ℚ` with eigenvalue `b : ℚ`. -/
def jordanMatrix (b : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := ![![b, 1], ![0, b]]

/-- The linear endomorphism on `Fin 2 → ℚ` associated to `jordanMatrix b`. -/
def jordanEnd (b : ℚ) : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' (jordanMatrix b)

theorem jordanMatrix_charpoly (b : ℚ) :
    (jordanMatrix b).charpoly = (Polynomial.X - Polynomial.C b) ^ 2 := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [jordanMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
    map_add, map_mul]
  ring

theorem jordanEnd_charpoly (b : ℚ) :
    (jordanEnd b).charpoly = (Polynomial.X - Polynomial.C b) ^ 2 := by
  rw [jordanEnd, Matrix.charpoly_toLin', jordanMatrix_charpoly]

/-- `jordanEnd b - b • 1` is strictly nonzero: it sends `![0, 1]` to `![1, 0] ≠ 0`. -/
theorem jordanEnd_sub_smul_ne_zero (b : ℚ) :
    jordanEnd b - b • 1 ≠ 0 := by
  intro hzero
  have happ := LinearMap.congr_fun hzero ![0, 1]
  have h0 : ((jordanEnd b - b • 1) ![0, 1]) 0 = 0 := by
    rw [happ]
    rfl
  have hcalc : ((jordanEnd b - b • 1) ![0, 1]) 0 = 1 := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id,
      LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply]
    rw [jordanEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num [jordanMatrix]
  norm_num [hcalc] at h0

/-- **Jordan Producer Case A (`m = 1`, `n = 2`, `β = ![b, b]`)**: `(jordanEnd b).charpoly` splits
as `∏ i : Fin 2, (X - C (![b, b] i))`, so `(jordanEnd b - b • 1) ^ 2 = 0` holds by
Cayley–Hamilton while `jordanEnd b - b • 1 ≠ 0`. -/
theorem jordanEnd_repeated_two_congruence (b : ℚ) :
    (jordanEnd b).charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (![b, b] i)) ∧
      satakeOperatorProd (jordanEnd b) ![b, b] = 0 ∧
      (jordanEnd b - b • 1) ^ 2 = 0 ∧
      jordanEnd b - b • 1 ≠ 0 := by
  have hchar :
      (jordanEnd b).charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (![b, b] i)) := by
    rw [jordanEnd_charpoly, Fin.prod_univ_two, sq]
    rfl
  have hsat : satakeOperatorProd (jordanEnd b) ![b, b] = 0 :=
    satakeOperatorProd_eq_zero_of_charpoly (jordanEnd b) ![b, b] hchar
  have hsq : (jordanEnd b - b • 1) ^ 2 = 0 := by
    rw [sq]
    have hfac := satakeOperatorProd_fin_two_factors (jordanEnd b) ![b, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hfac
    rw [← hfac]
    exact hsat
  exact ⟨hchar, hsat, hsq, jordanEnd_sub_smul_ne_zero b⟩

/-- **Jordan Sharpness Case B (`m = 2`, `n = 1`, `β = ![b]`)**: `(jordanEnd b).charpoly` equals
`(∏ i : Fin 1, (X - C (![b] i))) ^ 2` and `(satakeOperatorProd (jordanEnd b) ![b]) ^ 2 = 0`, yet
`satakeOperatorProd (jordanEnd b) ![b] ≠ 0`. -/
theorem jordanEnd_multiplicity_two_counterexample (b : ℚ) :
    (jordanEnd b).charpoly = (∏ i : Fin 1, (Polynomial.X - Polynomial.C (![b] i))) ^ 2 ∧
      satakeOperatorProd (jordanEnd b) ![b] ^ 2 = 0 ∧
      satakeOperatorProd (jordanEnd b) ![b] ≠ 0 := by
  have hchar :
      (jordanEnd b).charpoly = (∏ i : Fin 1, (Polynomial.X - Polynomial.C (![b] i))) ^ 2 := by
    rw [Fin.prod_univ_one, Matrix.cons_val_zero]
    exact jordanEnd_charpoly b
  refine ⟨hchar, satakeOperatorProd_pow_eq_zero_of_charpoly (jordanEnd b) ![b] hchar, ?_⟩
  rw [satakeOperatorProd_fin_one, Matrix.cons_val_zero]
  exact jordanEnd_sub_smul_ne_zero b

/-- The minimal polynomial of `jordanEnd b` over `ℚ` is NOT squarefree. -/
theorem jordanEnd_not_squarefree_minpoly (b : ℚ) :
    ¬ Squarefree (minpoly ℚ (jordanEnd b)) := by
  intro hsq
  obtain ⟨hchar, _, hne⟩ := jordanEnd_multiplicity_two_counterexample b
  exact hne (satakeOperatorProd_eq_zero_of_squarefree_minpoly (jordanEnd b) ![b] hsq hchar)

/-- `jordanEnd b` is NOT semisimple over `ℚ`. -/
theorem jordanEnd_not_isSemisimple (b : ℚ) :
    ¬ (jordanEnd b).IsSemisimple := by
  intro hss
  exact jordanEnd_not_squarefree_minpoly b hss.minpoly_squarefree

/-- **Sharpness of Semisimplicity in Eichler–Shimura Multiplicity Collapse**: there exists a
finite-dimensional rational endomorphism `F : Module.End ℚ (Fin 2 → ℚ)` and parameter
`β : Fin 1 → ℚ` such that `F.charpoly = (∏ i : Fin 1, (X - C (β i))) ^ 2` and
`(satakeOperatorProd F β) ^ 2 = 0`, while `satakeOperatorProd F β ≠ 0`,
`¬ Squarefree (minpoly ℚ F)`, and `¬ F.IsSemisimple`. -/
theorem exists_nonsemisimple_multiplicity_two_counterexample :
    ∃ (F : Module.End ℚ (Fin 2 → ℚ)) (β : Fin 1 → ℚ),
      F.charpoly = (∏ i : Fin 1, (Polynomial.X - Polynomial.C (β i))) ^ 2 ∧
        satakeOperatorProd F β ^ 2 = 0 ∧
        satakeOperatorProd F β ≠ 0 ∧
        ¬ Squarefree (minpoly ℚ F) ∧
        ¬ F.IsSemisimple := by
  obtain ⟨hchar, hsq, hne⟩ := jordanEnd_multiplicity_two_counterexample 0
  exact ⟨jordanEnd 0, ![0], hchar, hsq, hne, jordanEnd_not_squarefree_minpoly 0,
    jordanEnd_not_isSemisimple 0⟩

end GroundProducers

end SatakeCayleyCongruence
