/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Logic.Equiv.Option
public import TauCeti.Algebra.TypeAHeckeAlgebra.Finite
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Demazure–Lusztig Operators and the Polynomial Hecke Representation

Over any commutative ring `R` (without inverting elements of `R`), this module develops the
polynomial representation of the finite type-`A` Iwahori–Hecke algebra on `MvPolynomial (Fin n) R`
underlying the Casselman–Shalika unramified Whittaker formula:
- Simple reflections `simpleReflectLinear` and regularity of linear root factors `X a - C c * X b`.
- Divided-difference operators `dividedDiff` satisfying `(X i₀ - X i₁) * ∂_i(f) = f - s_i(f)`,
  nilpotence `∂_i² = 0`, twisted Leibniz rule, distant commutation, and Coxeter braid relations.
- Isobaric Demazure operators `isobaricDemazure`, proving idempotence `π_i² = π_i`, `π_i(1) = 1`,
  `π_i ∘ s_i = 1 + s_i - π_i`, braid relations, and two-variable Schur polynomial generation.
- Unnormalized and normalized Demazure–Lusztig operators `demazureLusztig` and
  `normalizedDemazureLusztig`, lifted via `TauCeti.TypeAHeckeAlgebra.lift` to the `R`-algebra
  homomorphism `heckePolynomialRep` under standard Lean axioms, together with spherical Schur
  eigenfunction theorems and sharpness counterexamples over `ℤ`.

## Main declarations

- `Automorphic.DemazureLusztigOperator.simpleReflectLinear`,
  `Automorphic.DemazureLusztigOperator.mul_X_sub_C_mul_X_eq_zero`
- `Automorphic.DemazureLusztigOperator.dividedDiff`,
  `Automorphic.DemazureLusztigOperator.mul_sub_dividedDiff`,
  `Automorphic.DemazureLusztigOperator.dividedDiff_braid`
- `Automorphic.DemazureLusztigOperator.isobaricDemazure`,
  `Automorphic.DemazureLusztigOperator.isobaricDemazure_braid`,
  `Automorphic.DemazureLusztigOperator.isobaricDemazure_fin_two_eq_diagramSchurPoly`
- `Automorphic.DemazureLusztigOperator.demazureLusztig`,
  `Automorphic.DemazureLusztigOperator.demazureLusztig_braid`,
  `Automorphic.DemazureLusztigOperator.heckePolynomialRep`,
  `Automorphic.DemazureLusztigOperator.heckePolynomialRep_T_diagramSchurPoly`

## Source correspondence

- W. Casselman and J. Shalika (1980), *The unramified principal series of p-adic groups II: The
  Whittaker function*, Compos. Math. 41, 207–231.
- G. Lusztig (1989), *Affine Hecke algebras and their graded version*, J. Amer. Math. Soc. 2,
  599–635.
- D. Bump (1997), *Automorphic Forms and Representations*, Cambridge University Press, §§4.6–4.7.
- I. G. Macdonald (1995), *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University
  Press, Ch. I.
- Companion exposition `DemazureLusztigOperator.tex`: `\label{def:demazure-lusztig-reflection}`,
  `\label{lem:demazure-lusztig-root-regular}`, `\label{def:demazure-lusztig-bgg}`,
  `\label{thm:demazure-lusztig-bgg-relations}`, `\label{def:demazure-lusztig-isobaric}`,
  `\label{thm:demazure-lusztig-isobaric-relations}`, `\label{def:demazure-lusztig-operator}`,
  `\label{thm:demazure-lusztig-hecke-relations}`, `\label{prop:demazure-lusztig-sharpness}`.
-/

public section

namespace PaperLib.Automorphic.DemazureLusztigOperator

open Finset MvPolynomial

/-! ### 1. Simple reflections and regularity of linear root factors -/

section SimpleReflection

/-- Left variable index `i` in `Fin n` attached to the simple generator `i : Fin (n - 1)`. -/
@[expose] def leftIdx {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.1, by omega⟩

/-- Right variable index `i + 1` in `Fin n` attached to the simple generator `i : Fin (n - 1)`. -/
@[expose] def rightIdx {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.1 + 1, by omega⟩

@[simp] theorem val_leftIdx {n : ℕ} (i : Fin (n - 1)) : (leftIdx i : ℕ) = i.1 := rfl

@[simp] theorem val_rightIdx {n : ℕ} (i : Fin (n - 1)) : (rightIdx i : ℕ) = i.1 + 1 := rfl

private theorem ne_of_val_ne {n : ℕ} {x y : Fin n} (h : (x : ℕ) ≠ (y : ℕ)) : x ≠ y :=
  fun heq ↦ h (congrArg Fin.val heq)

/-- The two variable indices `leftIdx i` and `rightIdx i` of a simple reflection are distinct. -/
theorem leftIdx_ne_rightIdx {n : ℕ} (i : Fin (n - 1)) : leftIdx i ≠ rightIdx i :=
  ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self i.1))

private theorem disjoint_indices {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    (leftIdx i ≠ leftIdx j ∧ leftIdx i ≠ rightIdx j) ∧
      (rightIdx i ≠ leftIdx j ∧ rightIdx i ≠ rightIdx j) := by
  refine ⟨⟨ne_of_val_ne ?_, ne_of_val_ne ?_⟩, ⟨ne_of_val_ne ?_, ne_of_val_ne ?_⟩⟩
  · simp only [val_leftIdx]
    omega
  · simp only [val_leftIdx, val_rightIdx]
    omega
  · simp only [val_rightIdx, val_leftIdx]
    omega
  · simp only [val_rightIdx]
    omega

private theorem adjacent_indices {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rightIdx i = leftIdx j ∧ leftIdx i ≠ leftIdx j ∧
      rightIdx i ≠ rightIdx j ∧ leftIdx i ≠ rightIdx j := by
  have hbj : rightIdx i = leftIdx j := Fin.ext (by simp only [val_rightIdx, val_leftIdx, h])
  have hac_v : (leftIdx i : ℕ) ≠ (rightIdx j : ℕ) := by
    simp only [val_leftIdx, val_rightIdx]
    omega
  exact ⟨hbj, hbj ▸ leftIdx_ne_rightIdx i, hbj.symm ▸ leftIdx_ne_rightIdx j, ne_of_val_ne hac_v⟩

/-- The simple transposition exchanging `leftIdx i` and `rightIdx i` in `Fin n`. -/
@[expose] def simpleSwap {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (leftIdx i) (rightIdx i)

@[simp] theorem simpleSwap_leftIdx {n : ℕ} (i : Fin (n - 1)) :
    simpleSwap i (leftIdx i) = rightIdx i :=
  Equiv.swap_apply_left (leftIdx i) (rightIdx i)

@[simp] theorem simpleSwap_rightIdx {n : ℕ} (i : Fin (n - 1)) :
    simpleSwap i (rightIdx i) = leftIdx i :=
  Equiv.swap_apply_right (leftIdx i) (rightIdx i)

theorem simpleSwap_apply_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n} (hk₀ : k ≠ leftIdx i)
    (hk₁ : k ≠ rightIdx i) : simpleSwap i k = k :=
  Equiv.swap_apply_of_ne_of_ne hk₀ hk₁

/-- Each simple transposition is an involution on `Fin n`. -/
theorem simpleSwap_involutive {n : ℕ} (i : Fin (n - 1)) : Function.Involutive (simpleSwap i) := by
  intro k
  rcases eq_or_ne k (leftIdx i) with rfl | hk₀
  · rw [simpleSwap_leftIdx, simpleSwap_rightIdx]
  · rcases eq_or_ne k (rightIdx i) with rfl | hk₁
    · rw [simpleSwap_rightIdx, simpleSwap_leftIdx]
    · rw [simpleSwap_apply_of_ne i hk₀ hk₁, simpleSwap_apply_of_ne i hk₀ hk₁]

@[simp] theorem simpleSwap_apply_self {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    simpleSwap i (simpleSwap i k) = k := simpleSwap_involutive i k

@[simp] theorem simpleSwap_sq {n : ℕ} (i : Fin (n - 1)) : simpleSwap i * simpleSwap i = 1 :=
  Equiv.Perm.ext fun k ↦ simpleSwap_apply_self i k

/-- Non-adjacent simple transpositions commute in `Equiv.Perm (Fin n)`. -/
theorem simpleSwap_comm {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    simpleSwap i * simpleSwap j = simpleSwap j * simpleSwap i := by
  obtain ⟨⟨hi₀j₀, hi₀j₁⟩, ⟨hi₁j₀, hi₁j₁⟩⟩ := disjoint_indices h
  refine Equiv.Perm.ext fun k ↦ ?_
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rcases eq_or_ne k (leftIdx i) with rfl | hk₀
  · rw [simpleSwap_apply_of_ne j hi₀j₀ hi₀j₁, simpleSwap_leftIdx,
      simpleSwap_apply_of_ne j hi₁j₀ hi₁j₁]
  · rcases eq_or_ne k (rightIdx i) with rfl | hk₁
    · rw [simpleSwap_apply_of_ne j hi₁j₀ hi₁j₁, simpleSwap_rightIdx,
        simpleSwap_apply_of_ne j hi₀j₀ hi₀j₁]
    · rcases eq_or_ne k (leftIdx j) with rfl | hkj₀
      · rw [simpleSwap_leftIdx, simpleSwap_apply_of_ne i hi₀j₁.symm hi₁j₁.symm,
          simpleSwap_apply_of_ne i hi₀j₀.symm hi₁j₀.symm, simpleSwap_leftIdx]
      · rcases eq_or_ne k (rightIdx j) with rfl | hkj₁
        · rw [simpleSwap_rightIdx, simpleSwap_apply_of_ne i hi₀j₀.symm hi₁j₀.symm,
            simpleSwap_apply_of_ne i hi₀j₁.symm hi₁j₁.symm, simpleSwap_rightIdx]
        · rw [simpleSwap_apply_of_ne j hkj₀ hkj₁, simpleSwap_apply_of_ne i hk₀ hk₁,
            simpleSwap_apply_of_ne j hkj₀ hkj₁]

/-- Adjacent simple transpositions satisfy the Coxeter braid relation in `Equiv.Perm (Fin n)`. -/
theorem simpleSwap_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    simpleSwap i * simpleSwap j * simpleSwap i = simpleSwap j * simpleSwap i * simpleSwap j := by
  obtain ⟨hbij, hab, hbc, hac⟩ := adjacent_indices h
  refine Equiv.Perm.ext fun k ↦ ?_
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rcases eq_or_ne k (leftIdx i) with rfl | hka
  · rw [simpleSwap_leftIdx, hbij, simpleSwap_leftIdx, simpleSwap_apply_of_ne i hac.symm hbc.symm,
      simpleSwap_apply_of_ne j hab hac, simpleSwap_leftIdx, hbij, simpleSwap_leftIdx]
  · rcases eq_or_ne k (rightIdx i) with rfl | hkb
    · rw [simpleSwap_rightIdx, simpleSwap_apply_of_ne j hab hac, simpleSwap_leftIdx, hbij,
        simpleSwap_leftIdx, ← hbij, simpleSwap_apply_of_ne i hac.symm hbc.symm,
        simpleSwap_rightIdx]
      exact hbij
    · rcases eq_or_ne k (rightIdx j) with rfl | hkc
      · rw [simpleSwap_apply_of_ne i hac.symm hbc.symm, simpleSwap_rightIdx, ← hbij,
          simpleSwap_rightIdx, simpleSwap_apply_of_ne j hab hac]
      · have hkb' : k ≠ leftIdx j := hbij ▸ hkb
        rw [simpleSwap_apply_of_ne i hka hkb, simpleSwap_apply_of_ne j hkb' hkc,
          simpleSwap_apply_of_ne i hka hkb, simpleSwap_apply_of_ne j hkb' hkc]

/-- The `R`-linear polynomial reflection operator `s_i` on `MvPolynomial (Fin n) R` induced by
renaming along `simpleSwap i`. -/
@[expose] noncomputable def simpleReflectLinear (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    Module.End R (MvPolynomial (Fin n) R) :=
  (MvPolynomial.rename (simpleSwap i)).toLinearMap

theorem simpleReflectLinear_apply (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    simpleReflectLinear R i f = MvPolynomial.rename (simpleSwap i) f := rfl

theorem rename_simpleSwap_rename_simpleSwap {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    rename (simpleSwap i) (rename (simpleSwap i) f) = f := by
  rw [rename_rename]
  have hcomp : (simpleSwap i : Fin n → Fin n) ∘ (simpleSwap i : Fin n → Fin n) = id :=
    funext fun k ↦ simpleSwap_apply_self i k
  rw [hcomp, rename_id_apply]

/-- The linear reflection `simpleReflectLinear R i` is an involution in `Module.End R (...)`. -/
theorem simpleReflectLinear_sq (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    simpleReflectLinear R i * simpleReflectLinear R i = 1 :=
  LinearMap.ext fun f ↦ rename_simpleSwap_rename_simpleSwap i f

theorem rename_simpleSwap_diagramSchurPoly (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (μ : YoungDiagram) :
    rename (simpleSwap i) (TauCeti.diagramSchurPoly n R μ) = TauCeti.diagramSchurPoly n R μ :=
  TauCeti.isSymmetric_diagramSchurPoly n R μ (simpleSwap i)

/-- Every Schur polynomial `diagramSchurPoly n R μ` is fixed by `simpleReflectLinear R i`. -/
@[simp] theorem simpleReflectLinear_diagramSchurPoly (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (μ : YoungDiagram) :
    simpleReflectLinear R i (TauCeti.diagramSchurPoly n R μ) = TauCeti.diagramSchurPoly n R μ :=
  rename_simpleSwap_diagramSchurPoly R i μ

/-- For any distinct indices `a ≠ b` in `Fin n` and scalar `c : R` over an arbitrary commutative
ring `R`, the linear polynomial `X a - C c * X b` has zero right-annihilator in
`MvPolynomial (Fin n) R`. -/
theorem mul_X_sub_C_mul_X_eq_zero {R : Type*} [CommRing R] {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (c : R) {g : MvPolynomial (Fin n) R} (h : (X a - C c * X b) * g = 0) : g = 0 := by
  classical
  let bSub : {x : Fin n // x ≠ a} := ⟨b, hab.symm⟩
  let e : Fin n ≃ Option {x : Fin n // x ≠ a} := (Equiv.optionSubtypeNe a).symm
  let Φ : MvPolynomial (Fin n) R ≃ₐ[R] Polynomial (MvPolynomial {x : Fin n // x ≠ a} R) :=
    (renameEquiv R e).trans (optionEquivLeft R {x : Fin n // x ≠ a})
  have hea : e a = none := Equiv.optionSubtypeNe_symm_self a
  have heb : e b = some bSub := Equiv.optionSubtypeNe_symm_of_ne hab.symm
  have hΦlin : Φ (X a - C c * X b) = Polynomial.X - Polynomial.C (C c * X bSub) := by
    simp only [Φ, AlgEquiv.trans_apply, map_sub, map_mul, renameEquiv_apply, rename_X, rename_C,
      hea, heb, optionEquivLeft_X_none, optionEquivLeft_X_some, optionEquivLeft_C]
  have hmul : (Polynomial.X - Polynomial.C (C c * X bSub)) * Φ g = 0 := by
    rw [← hΦlin, ← map_mul, h, map_zero]
  have hΦg : Φ g = 0 :=
    (Polynomial.monic_X_sub_C _).isRegular.left (by simpa only [mul_zero] using hmul)
  exact Φ.injective (hΦg.trans (map_zero Φ).symm)

/-- For distinct variable indices `a ≠ b` over any commutative ring `R`, `X a - X b` is a
non-zero-divisor in `MvPolynomial (Fin n) R`. -/
theorem mul_X_sub_X_eq_zero {R : Type*} [CommRing R] {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    {g : MvPolynomial (Fin n) R} (h : (X a - X b) * g = 0) : g = 0 :=
  mul_X_sub_C_mul_X_eq_zero hab 1 (by simpa only [map_one, one_mul] using h)

/-- Multiplication on the left by `X a - X b` (`a ≠ b`) is injective on `MvPolynomial (Fin n) R`
over any commutative ring `R`. -/
theorem eq_of_mul_X_sub_X_eq {R : Type*} [CommRing R] {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    {g₁ g₂ : MvPolynomial (Fin n) R} (h : (X a - X b) * g₁ = (X a - X b) * g₂) : g₁ = g₂ :=
  sub_eq_zero.mp (mul_X_sub_X_eq_zero hab (by rw [mul_sub, h, sub_self]))

/-- Multiplication on the left by `X a` (witnessed distinct from `b`) has zero annihilator. -/
theorem mul_X_eq_zero_of_ne {R : Type*} [CommRing R] {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    {g : MvPolynomial (Fin n) R} (h : X a * g = 0) : g = 0 :=
  mul_X_sub_C_mul_X_eq_zero hab 0 (by simpa only [map_zero, zero_mul, sub_zero] using h)

end SimpleReflection

/-! ### 2. Bernstein–Gelfand–Gelfand divided-difference operators -/

section DividedDiff

/-- Monomial action of the divided-difference operator `∂_i`: separates the exponents at
`leftIdx i` and `rightIdx i` and expands `(X_{i₀}^a X_{i₁}^b - X_{i₀}^b X_{i₁}^a)` divided by
`X_{i₀} - X_{i₁}` as a signed geometric sum over any commutative ring `R`. -/
@[expose] noncomputable def dividedDiffMonomial (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (d : Fin n →₀ ℕ) : MvPolynomial (Fin n) R :=
  let i₀ := leftIdx i
  let i₁ := rightIdx i
  let dRest := (d.erase i₀).erase i₁
  if d i₁ ≤ d i₀ then
    ∑ k ∈ Finset.range (d i₀ - d i₁),
      monomial dRest (1 : R) * X i₀ ^ (d i₁ + k) * X i₁ ^ (d i₀ - 1 - k)
  else
    -∑ k ∈ Finset.range (d i₁ - d i₀),
      monomial dRest (1 : R) * X i₀ ^ (d i₀ + k) * X i₁ ^ (d i₁ - 1 - k)

@[simp] theorem dividedDiffMonomial_zero (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    dividedDiffMonomial R i 0 = 0 := by
  simp [dividedDiffMonomial]

private theorem monomial_decompose {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (d : Fin n →₀ ℕ) :
    monomial d (1 : R) =
      monomial ((d.erase (leftIdx i)).erase (rightIdx i)) (1 : R) *
        X (leftIdx i) ^ d (leftIdx i) * X (rightIdx i) ^ d (rightIdx i) := by
  have hne : leftIdx i ≠ rightIdx i := leftIdx_ne_rightIdx i
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial,
    one_mul, one_mul]
  apply congrArg (fun m ↦ monomial m (1 : R))
  ext k
  rw [Finsupp.add_apply, Finsupp.add_apply]
  rcases eq_or_ne k (rightIdx i) with rfl | hk₁
  · rw [Finsupp.erase_same, Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same]
    omega
  · rcases eq_or_ne k (leftIdx i) with rfl | hk₀
    · rw [Finsupp.erase_ne hk₁, Finsupp.erase_same, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hk₁]
      omega
    · rw [Finsupp.erase_ne hk₁, Finsupp.erase_ne hk₀, Finsupp.single_eq_of_ne hk₀,
        Finsupp.single_eq_of_ne hk₁]
      omega

private theorem rename_simpleSwap_monomial_erase {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (d : Fin n →₀ ℕ) :
    rename (simpleSwap i) (monomial ((d.erase (leftIdx i)).erase (rightIdx i)) (1 : R)) =
      monomial ((d.erase (leftIdx i)).erase (rightIdx i)) (1 : R) := by
  rw [rename_monomial]
  apply congrArg (fun m ↦ monomial m (1 : R))
  ext k
  rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]
  have hsymm : (simpleSwap i).symm = simpleSwap i := Equiv.symm_swap (leftIdx i) (rightIdx i)
  rw [hsymm]
  rcases eq_or_ne k (leftIdx i) with rfl | hk₀
  · rw [simpleSwap_leftIdx, Finsupp.erase_same, Finsupp.erase_ne (leftIdx_ne_rightIdx i),
      Finsupp.erase_same]
  · rcases eq_or_ne k (rightIdx i) with rfl | hk₁
    · rw [simpleSwap_rightIdx, Finsupp.erase_ne (leftIdx_ne_rightIdx i), Finsupp.erase_same,
        Finsupp.erase_same]
    · rw [simpleSwap_apply_of_ne i hk₀ hk₁]

private theorem geom_sum_monomial_aux {S : Type*} [CommRing S] (p x y : S) {u v : ℕ}
    (huv : v ≤ u) :
    (x - y) * ∑ k ∈ Finset.range (u - v), p * x ^ (v + k) * y ^ (u - 1 - k) =
      p * x ^ u * y ^ v - p * x ^ v * y ^ u := by
  set m := u - v
  have hu : u = v + m := (Nat.add_sub_of_le huv).symm
  have hsum : ∑ k ∈ Finset.range m, p * x ^ (v + k) * y ^ (u - 1 - k) =
      p * x ^ v * y ^ v * ∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hexp : u - 1 - k = v + (m - 1 - k) := by omega
    rw [hexp, pow_add, pow_add]
    ring
  rw [hsum]
  calc
    (x - y) * (p * x ^ v * y ^ v * ∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k))
      = p * x ^ v * y ^ v * ((∑ k ∈ Finset.range m, x ^ k * y ^ (m - 1 - k)) * (x - y)) := by ring
    _ = p * x ^ v * y ^ v * (x ^ m - y ^ m) := by rw [geom_sum₂_mul]
    _ = p * x ^ u * y ^ v - p * x ^ v * y ^ u := by
          conv_rhs => rw [hu]
          simp only [pow_add]
          ring

/-- Characterizing polynomial identity of `dividedDiffMonomial` on a single exponent vector `d`. -/
theorem mul_sub_dividedDiffMonomial (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (d : Fin n →₀ ℕ) :
    (X (leftIdx i) - X (rightIdx i)) * dividedDiffMonomial R i d =
      monomial d (1 : R) - rename (simpleSwap i) (monomial d (1 : R)) := by
  let i₀ := leftIdx i
  let i₁ := rightIdx i
  let pRest : MvPolynomial (Fin n) R := monomial ((d.erase i₀).erase i₁) (1 : R)
  have hmon : monomial d (1 : R) = pRest * X i₀ ^ d i₀ * X i₁ ^ d i₁ := monomial_decompose i d
  have hren : rename (simpleSwap i) (monomial d (1 : R)) = pRest * X i₀ ^ d i₁ * X i₁ ^ d i₀ := by
    rw [hmon, map_mul, map_mul, map_pow, map_pow, rename_X, rename_X, simpleSwap_leftIdx,
      simpleSwap_rightIdx, rename_simpleSwap_monomial_erase i d]
    ring
  rw [hren, hmon]
  dsimp only [dividedDiffMonomial]
  change (X i₀ - X i₁) *
      (if d i₁ ≤ d i₀ then
        ∑ k ∈ Finset.range (d i₀ - d i₁), pRest * X i₀ ^ (d i₁ + k) * X i₁ ^ (d i₀ - 1 - k)
      else
        -∑ k ∈ Finset.range (d i₁ - d i₀), pRest * X i₀ ^ (d i₀ + k) * X i₁ ^ (d i₁ - 1 - k)) =
    pRest * X i₀ ^ d i₀ * X i₁ ^ d i₁ - pRest * X i₀ ^ d i₁ * X i₁ ^ d i₀
  split_ifs with hle
  · exact geom_sum_monomial_aux pRest (X i₀) (X i₁) hle
  · rw [mul_neg, geom_sum_monomial_aux pRest (X i₀) (X i₁) (Nat.le_of_not_ge hle)]
    ring

/-- The Bernstein–Gelfand–Gelfand divided-difference operator `∂_i` on `MvPolynomial (Fin n) R`
for any commutative ring `R`, defined linearly on monomials without inverting elements of `R`. -/
@[expose] noncomputable def dividedDiff (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    Module.End R (MvPolynomial (Fin n) R) where
  toFun f := ∑ d ∈ f.support, f.coeff d • dividedDiffMonomial R i d
  map_add' f g := by
    classical
    let S := f.support ∪ g.support
    have hz (p : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ) (_ : d ∈ S) (hnot : d ∉ p.support) :
        p.coeff d • dividedDiffMonomial R i d = 0 := by rw [notMem_support_iff.mp hnot, zero_smul]
    rw [Finset.sum_subset support_add (hz (f + g)), Finset.sum_subset subset_union_left (hz f),
      Finset.sum_subset subset_union_right (hz g), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show (f + g).coeff d = f.coeff d + g.coeff d from (lcoeff R d).map_add f g, add_smul]
  map_smul' c f := by
    classical
    rw [RingHom.id_apply, Finset.sum_subset support_smul fun d _ hnot ↦ by
      rw [notMem_support_iff.mp hnot, zero_smul], Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [coeff_smul, smul_eq_mul, mul_smul]

/-- Evaluating `dividedDiff` on a monomial scales `dividedDiffMonomial`. -/
@[simp] theorem dividedDiff_monomial (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (d : Fin n →₀ ℕ) (r : R) :
    dividedDiff R i (monomial d r) = r • dividedDiffMonomial R i d := by
  classical
  change ∑ d' ∈ (monomial d r).support, (monomial d r).coeff d' • dividedDiffMonomial R i d' = _
  rw [Finset.sum_subset support_monomial_subset fun d' _ hnot ↦ by
    rw [notMem_support_iff.mp hnot, zero_smul], Finset.sum_singleton]
  simp only [coeff_monomial, ↓reduceIte]

/-- Fundamental characterizing identity of the divided-difference operator:
`(X i₀ - X i₁) * dividedDiff R i f = f - s_i(f)` over any commutative ring `R`. -/
theorem mul_sub_dividedDiff (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    (X (leftIdx i) - X (rightIdx i)) * dividedDiff R i f = f - rename (simpleSwap i) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    have hmon : monomial d r = r • monomial d (1 : R) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [dividedDiff_monomial, mul_smul_comm, mul_sub_dividedDiffMonomial, smul_sub]
    conv_rhs => rw [hmon, map_smul]
  | add p q hp hq =>
    rw [map_add, mul_add, hp, hq, map_add]
    ring

/-- Uniqueness of `dividedDiff`: if `(X i₀ - X i₁) * g = f - s_i(f)`, then
`g = dividedDiff R i f`. -/
theorem eq_dividedDiff_of_mul_sub_eq {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n - 1))
    {f g : MvPolynomial (Fin n) R}
    (h : (X (leftIdx i) - X (rightIdx i)) * g = f - rename (simpleSwap i) f) :
    g = dividedDiff R i f :=
  eq_of_mul_X_sub_X_eq (leftIdx_ne_rightIdx i) (h.trans (mul_sub_dividedDiff R i f).symm)

@[simp] theorem dividedDiff_one (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    dividedDiff R i 1 = 0 :=
  (eq_dividedDiff_of_mul_sub_eq i (by rw [mul_zero, map_one, sub_self])).symm

@[simp] theorem dividedDiff_X_leftIdx (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    dividedDiff R i (X (leftIdx i)) = 1 :=
  (eq_dividedDiff_of_mul_sub_eq i (by rw [mul_one, rename_X, simpleSwap_leftIdx])).symm

/-- Kernel characterization of `dividedDiff`: `s_i(f) = f ↔ dividedDiff R i f = 0`. -/
theorem dividedDiff_symm_zero {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) : rename (simpleSwap i) f = f ↔ dividedDiff R i f = 0 := by
  constructor
  · exact fun hf ↦ (eq_dividedDiff_of_mul_sub_eq i (by rw [mul_zero, hf, sub_self])).symm
  · intro h0
    have hmul := mul_sub_dividedDiff R i f
    rw [h0, mul_zero] at hmul
    exact (sub_eq_zero.mp hmul.symm).symm

@[simp] theorem rename_simpleSwap_dividedDiff (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    rename (simpleSwap i) (dividedDiff R i f) = dividedDiff R i f := by
  apply eq_dividedDiff_of_mul_sub_eq i
  have h := congrArg (rename (simpleSwap i)) (mul_sub_dividedDiff R i f)
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, simpleSwap_leftIdx, simpleSwap_rightIdx,
    rename_simpleSwap_rename_simpleSwap] at h
  calc
    (X (leftIdx i) - X (rightIdx i)) * rename (simpleSwap i) (dividedDiff R i f)
      = -((X (rightIdx i) - X (leftIdx i)) * rename (simpleSwap i) (dividedDiff R i f)) := by ring
    _ = -(rename (simpleSwap i) f - f) := by rw [h]
    _ = f - rename (simpleSwap i) f := by ring

/-- Left reflection invariance `s_i ∘ ∂_i = ∂_i` in `Module.End R (MvPolynomial (Fin n) R)`. -/
theorem simpleReflect_comp_dividedDiff (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    simpleReflectLinear R i * dividedDiff R i = dividedDiff R i :=
  LinearMap.ext fun f ↦ rename_simpleSwap_dividedDiff R i f

@[simp] theorem dividedDiff_dividedDiff (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) : dividedDiff R i (dividedDiff R i f) = 0 :=
  (dividedDiff_symm_zero i (dividedDiff R i f)).mp (rename_simpleSwap_dividedDiff R i f)

/-- Nilpotence `∂_i² = 0` in `Module.End R (MvPolynomial (Fin n) R)`. -/
theorem dividedDiff_sq_eq_zero (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    dividedDiff R i * dividedDiff R i = 0 :=
  LinearMap.ext fun f ↦ dividedDiff_dividedDiff R i f

@[simp] theorem dividedDiff_rename_simpleSwap (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    dividedDiff R i (rename (simpleSwap i) f) = -dividedDiff R i f := by
  symm
  apply eq_dividedDiff_of_mul_sub_eq i
  rw [mul_neg, mul_sub_dividedDiff, rename_simpleSwap_rename_simpleSwap]
  ring

/-- Right reflection anti-invariance `∂_i ∘ s_i = -∂_i` in `Module.End R (...)`. -/
theorem dividedDiff_comp_simpleReflect (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    dividedDiff R i * simpleReflectLinear R i = -dividedDiff R i :=
  LinearMap.ext fun f ↦ dividedDiff_rename_simpleSwap R i f

/-- Twisted Leibniz rule for `dividedDiff`: `∂_i (f * g) = ∂_i f * g + s_i(f) * ∂_i g`. -/
theorem dividedDiff_mul (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f g : MvPolynomial (Fin n) R) :
    dividedDiff R i (f * g) =
      dividedDiff R i f * g + rename (simpleSwap i) f * dividedDiff R i g := by
  symm
  apply eq_dividedDiff_of_mul_sub_eq i
  calc
    (X (leftIdx i) - X (rightIdx i)) *
        (dividedDiff R i f * g + rename (simpleSwap i) f * dividedDiff R i g)
      = ((X (leftIdx i) - X (rightIdx i)) * dividedDiff R i f) * g +
          rename (simpleSwap i) f * ((X (leftIdx i) - X (rightIdx i)) * dividedDiff R i g) := by
          ring
    _ = f * g - rename (simpleSwap i) (f * g) := by
          rw [mul_sub_dividedDiff, mul_sub_dividedDiff, map_mul]
          ring

/-- Symmetric-polynomial linearity: if `s_i(f) = f`, then `∂_i(f * g) = f * ∂_i(g)`. -/
theorem dividedDiff_mul_of_swap_eq {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n - 1))
    {f : MvPolynomial (Fin n) R} (hf : rename (simpleSwap i) f = f)
    (g : MvPolynomial (Fin n) R) : dividedDiff R i (f * g) = f * dividedDiff R i g := by
  rw [dividedDiff_mul, (dividedDiff_symm_zero i f).mp hf, zero_mul, zero_add, hf]

/-- Distant divided-difference operators commute when `(i : ℕ) + 2 ≤ j`. -/
theorem dividedDiff_comm {R : Type*} [CommRing R] {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j) :
    dividedDiff R i * dividedDiff R j = dividedDiff R j * dividedDiff R i := by
  obtain ⟨⟨hi₀j₀, hi₀j₁⟩, ⟨hi₁j₀, hi₁j₁⟩⟩ := disjoint_indices h
  have hsi_rj : rename (simpleSwap i) (X (leftIdx j) - X (rightIdx j) : MvPolynomial (Fin n) R) =
      X (leftIdx j) - X (rightIdx j) := by
    rw [map_sub, rename_X, rename_X, simpleSwap_apply_of_ne i hi₀j₀.symm hi₁j₀.symm,
      simpleSwap_apply_of_ne i hi₀j₁.symm hi₁j₁.symm]
  have hsj_ri : rename (simpleSwap j) (X (leftIdx i) - X (rightIdx i) : MvPolynomial (Fin n) R) =
      X (leftIdx i) - X (rightIdx i) := by
    rw [map_sub, rename_X, rename_X, simpleSwap_apply_of_ne j hi₀j₀ hi₀j₁,
      simpleSwap_apply_of_ne j hi₁j₀ hi₁j₁]
  refine LinearMap.ext fun f ↦ eq_of_mul_X_sub_X_eq (leftIdx_ne_rightIdx i) <|
    eq_of_mul_X_sub_X_eq (leftIdx_ne_rightIdx j) ?_
  change (X (leftIdx j) - X (rightIdx j)) *
      ((X (leftIdx i) - X (rightIdx i)) * dividedDiff R i (dividedDiff R j f)) =
    (X (leftIdx j) - X (rightIdx j)) *
      ((X (leftIdx i) - X (rightIdx i)) * dividedDiff R j (dividedDiff R i f))
  have hcomm_swap : rename (simpleSwap i) (rename (simpleSwap j) f) =
      rename (simpleSwap j) (rename (simpleSwap i) f) := by
    rw [rename_rename, rename_rename, ← Equiv.Perm.coe_mul, ← Equiv.Perm.coe_mul,
      simpleSwap_comm h]
  have hlhs : (X (leftIdx j) - X (rightIdx j)) *
      ((X (leftIdx i) - X (rightIdx i)) * dividedDiff R i (dividedDiff R j f)) =
        f - rename (simpleSwap j) f - rename (simpleSwap i) f +
          rename (simpleSwap i) (rename (simpleSwap j) f) := by
    rw [mul_sub_dividedDiff R i, mul_sub, mul_sub_dividedDiff R j f, ← hsi_rj, ← map_mul,
      mul_sub_dividedDiff R j f, map_sub]
    ring
  have hrhs : (X (leftIdx j) - X (rightIdx j)) *
      ((X (leftIdx i) - X (rightIdx i)) * dividedDiff R j (dividedDiff R i f)) =
        f - rename (simpleSwap i) f - rename (simpleSwap j) f +
          rename (simpleSwap j) (rename (simpleSwap i) f) := by
    rw [mul_left_comm, mul_sub_dividedDiff R j, mul_sub, mul_sub_dividedDiff R i f, ← hsj_ri,
      ← map_mul, mul_sub_dividedDiff R i f, map_sub]
    ring
  rw [hlhs, hrhs, hcomm_swap]
  ring

private theorem dividedDiff_triple_mul {R : Type*} [CommRing R] {n : ℕ}
    (i₁ i₂ : Fin (n - 1)) (r₃ : MvPolynomial (Fin n) R)
    (hr₃ : r₃ = (X (leftIdx i₁) - X (rightIdx i₁)) + (X (leftIdx i₂) - X (rightIdx i₂)))
    (hs₂_r₁ : rename (simpleSwap i₂)
      (X (leftIdx i₁) - X (rightIdx i₁) : MvPolynomial (Fin n) R) = r₃)
    (hs₁_r₃ : rename (simpleSwap i₁) r₃ = X (leftIdx i₂) - X (rightIdx i₂))
    (f : MvPolynomial (Fin n) R) :
    r₃ * ((X (leftIdx i₂) - X (rightIdx i₂)) *
        ((X (leftIdx i₁) - X (rightIdx i₁)) *
          dividedDiff R i₁ (dividedDiff R i₂ (dividedDiff R i₁ f)))) =
      f - rename (simpleSwap i₁) f - rename (simpleSwap i₂) f +
        rename (simpleSwap i₁) (rename (simpleSwap i₂) f) +
        rename (simpleSwap i₂) (rename (simpleSwap i₁) f) -
        rename (simpleSwap i₁) (rename (simpleSwap i₂) (rename (simpleSwap i₁) f)) := by
  set r₁ : MvPolynomial (Fin n) R := X (leftIdx i₁) - X (rightIdx i₁)
  set r₂ : MvPolynomial (Fin n) R := X (leftIdx i₂) - X (rightIdx i₂)
  have hm₁ (g : MvPolynomial (Fin n) R) : r₁ * dividedDiff R i₁ g = g - rename (simpleSwap i₁) g :=
    mul_sub_dividedDiff R i₁ g
  have hm₂ (g : MvPolynomial (Fin n) R) : r₂ * dividedDiff R i₂ g = g - rename (simpleSwap i₂) g :=
    mul_sub_dividedDiff R i₂ g
  have hs₁_r₂ : rename (simpleSwap i₁) r₂ = r₃ := by
    rw [← hs₁_r₃, rename_simpleSwap_rename_simpleSwap]
  have hs₁_prod : rename (simpleSwap i₁) (r₂ * r₃) = r₂ * r₃ := by
    rw [map_mul, hs₁_r₂, hs₁_r₃, mul_comm]
  have hinner : (r₂ * r₃) * dividedDiff R i₂ (dividedDiff R i₁ f) =
      r₃ * dividedDiff R i₁ f -
        (rename (simpleSwap i₂) f - rename (simpleSwap i₂) (rename (simpleSwap i₁) f)) := by
    calc
      (r₂ * r₃) * dividedDiff R i₂ (dividedDiff R i₁ f)
        = r₃ * (r₂ * dividedDiff R i₂ (dividedDiff R i₁ f)) := by ring
      _ = r₃ * dividedDiff R i₁ f - rename (simpleSwap i₂) (r₁ * dividedDiff R i₁ f) := by
            rw [hm₂, map_mul, hs₂_r₁]
            ring
      _ = r₃ * dividedDiff R i₁ f -
            (rename (simpleSwap i₂) f - rename (simpleSwap i₂) (rename (simpleSwap i₁) f)) := by
            rw [hm₁, map_sub]
  have hstep : rename (simpleSwap i₁) ((r₂ * r₃) * dividedDiff R i₂ (dividedDiff R i₁ f)) =
      r₂ * dividedDiff R i₁ f -
        (rename (simpleSwap i₁) (rename (simpleSwap i₂) f) -
          rename (simpleSwap i₁) (rename (simpleSwap i₂) (rename (simpleSwap i₁) f))) := by
    rw [hinner, map_sub, map_sub, map_mul, hs₁_r₃, rename_simpleSwap_dividedDiff]
  calc
    r₃ * (r₂ * (r₁ * dividedDiff R i₁ (dividedDiff R i₂ (dividedDiff R i₁ f))))
      = (r₂ * r₃) * (r₁ * dividedDiff R i₁ (dividedDiff R i₂ (dividedDiff R i₁ f))) := by ring
    _ = (r₂ * r₃) * dividedDiff R i₂ (dividedDiff R i₁ f) -
          rename (simpleSwap i₁) ((r₂ * r₃) * dividedDiff R i₂ (dividedDiff R i₁ f)) := by
          rw [hm₁, mul_sub, map_mul, hs₁_prod]
    _ = r₁ * dividedDiff R i₁ f -
          (rename (simpleSwap i₂) f - rename (simpleSwap i₂) (rename (simpleSwap i₁) f)) +
          (rename (simpleSwap i₁) (rename (simpleSwap i₂) f) -
            rename (simpleSwap i₁) (rename (simpleSwap i₂) (rename (simpleSwap i₁) f))) := by
          rw [hstep, hinner, hr₃]
          ring
    _ = f - rename (simpleSwap i₁) f - rename (simpleSwap i₂) f +
          rename (simpleSwap i₁) (rename (simpleSwap i₂) f) +
          rename (simpleSwap i₂) (rename (simpleSwap i₁) f) -
          rename (simpleSwap i₁) (rename (simpleSwap i₂) (rename (simpleSwap i₁) f)) := by
          rw [hm₁]
          ring

/-- Coxeter braid relation `∂_i ∘ ∂_{i+1} ∘ ∂_i = ∂_{i+1} ∘ ∂_i ∘ ∂_{i+1}` for adjacent
divided-difference operators over any commutative ring `R`. -/
theorem dividedDiff_braid {R : Type*} [CommRing R] {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j) :
    dividedDiff R i * dividedDiff R j * dividedDiff R i =
      dividedDiff R j * dividedDiff R i * dividedDiff R j := by
  obtain ⟨hbj, hab_j, hbc, hac⟩ := adjacent_indices h
  have hr₃_ij : (X (leftIdx i) - X (rightIdx j) : MvPolynomial (Fin n) R) =
      (X (leftIdx i) - X (rightIdx i)) + (X (leftIdx j) - X (rightIdx j)) := by
    rw [← hbj]
    ring
  have hr₃_ji : (X (leftIdx i) - X (rightIdx j) : MvPolynomial (Fin n) R) =
      (X (leftIdx j) - X (rightIdx j)) + (X (leftIdx i) - X (rightIdx i)) := by
    rw [← hbj]
    ring
  have hs₂_r₁ : rename (simpleSwap j) (X (leftIdx i) - X (rightIdx i) : MvPolynomial (Fin n) R) =
      X (leftIdx i) - X (rightIdx j) := by
    rw [map_sub, rename_X, rename_X, simpleSwap_apply_of_ne j hab_j hac, hbj, simpleSwap_leftIdx]
  have hs₁_r₃ : rename (simpleSwap i) (X (leftIdx i) - X (rightIdx j) : MvPolynomial (Fin n) R) =
      X (leftIdx j) - X (rightIdx j) := by
    rw [map_sub, rename_X, rename_X, simpleSwap_leftIdx,
      simpleSwap_apply_of_ne i hac.symm hbc.symm, hbj]
  have hs₁_r₂ : rename (simpleSwap i) (X (leftIdx j) - X (rightIdx j) : MvPolynomial (Fin n) R) =
      X (leftIdx i) - X (rightIdx j) := by
    rw [← hs₁_r₃, rename_simpleSwap_rename_simpleSwap]
  have hs₂_r₃ : rename (simpleSwap j) (X (leftIdx i) - X (rightIdx j) : MvPolynomial (Fin n) R) =
      X (leftIdx i) - X (rightIdx i) := by
    rw [← hs₂_r₁, rename_simpleSwap_rename_simpleSwap]
  refine LinearMap.ext fun f ↦ eq_of_mul_X_sub_X_eq (leftIdx_ne_rightIdx i) <|
    eq_of_mul_X_sub_X_eq (leftIdx_ne_rightIdx j) <| eq_of_mul_X_sub_X_eq hac ?_
  change (X (leftIdx i) - X (rightIdx j)) * ((X (leftIdx j) - X (rightIdx j)) *
      ((X (leftIdx i) - X (rightIdx i)) *
        dividedDiff R i (dividedDiff R j (dividedDiff R i f)))) =
    (X (leftIdx i) - X (rightIdx j)) * ((X (leftIdx j) - X (rightIdx j)) *
      ((X (leftIdx i) - X (rightIdx i)) *
        dividedDiff R j (dividedDiff R i (dividedDiff R j f))))
  have hbraid_f : rename (simpleSwap i) (rename (simpleSwap j) (rename (simpleSwap i) f)) =
      rename (simpleSwap j) (rename (simpleSwap i) (rename (simpleSwap j) f)) := by
    rw [rename_rename, rename_rename, rename_rename, rename_rename]
    have hperm : (((simpleSwap i : Fin n → Fin n) ∘ simpleSwap j) ∘ simpleSwap i) =
        ((simpleSwap j ∘ simpleSwap i) ∘ simpleSwap j) :=
      funext fun k ↦ by
        simpa only [Equiv.Perm.coe_mul, Function.comp_apply] using
          Equiv.Perm.ext_iff.mp (simpleSwap_braid h) k
    rw [hperm]
  have hlhs := dividedDiff_triple_mul i j (X (leftIdx i) - X (rightIdx j)) hr₃_ij hs₂_r₁ hs₁_r₃ f
  have hrhs := dividedDiff_triple_mul j i (X (leftIdx i) - X (rightIdx j)) hr₃_ji hs₁_r₂ hs₂_r₃ f
  rw [mul_left_comm (X (leftIdx j) - X (rightIdx j)) (X (leftIdx i) - X (rightIdx i))
    (dividedDiff R j (dividedDiff R i (dividedDiff R j f))), hlhs, hrhs, hbraid_f]
  ring

end DividedDiff

/-! ### 3. Isobaric Demazure operators and two-variable Schur recursion -/

section IsobaricDemazure

/-- The isobaric Demazure operator `π_i(f) = ∂_i(X_{i₀} * f)` on `MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def isobaricDemazure (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    Module.End R (MvPolynomial (Fin n) R) :=
  (dividedDiff R i).comp (LinearMap.mulLeft R (X (leftIdx i)))

theorem isobaricDemazure_apply (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    isobaricDemazure R i f = dividedDiff R i (X (leftIdx i) * f) := rfl

/-- Characterizing polynomial identity `(X i₀ - X i₁) * π_i(f) = X i₀ * f - X i₁ * s_i(f)`. -/
theorem mul_sub_isobaricDemazure (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    (X (leftIdx i) - X (rightIdx i)) * isobaricDemazure R i f =
      X (leftIdx i) * f - X (rightIdx i) * rename (simpleSwap i) f := by
  rw [isobaricDemazure_apply, mul_sub_dividedDiff, map_mul, rename_X, simpleSwap_leftIdx]

/-- Expansion of `isobaricDemazure` as `π_i(f) = f + X_{i₁} * ∂_i(f)`. -/
theorem isobaricDemazure_eq_add_mul_dividedDiff (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    isobaricDemazure R i f = f + X (rightIdx i) * dividedDiff R i f := by
  rw [isobaricDemazure_apply, dividedDiff_mul, dividedDiff_X_leftIdx, one_mul, rename_X,
    simpleSwap_leftIdx]

/-- Expansion of `isobaricDemazure` as `π_i(f) = s_i(f) + X_{i₀} * ∂_i(f)`. -/
theorem isobaricDemazure_eq_rename_add_mul_dividedDiff (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    isobaricDemazure R i f = rename (simpleSwap i) f + X (leftIdx i) * dividedDiff R i f := by
  rw [isobaricDemazure_eq_add_mul_dividedDiff]
  linear_combination -(mul_sub_dividedDiff R i f)

@[simp] theorem isobaricDemazure_one (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    isobaricDemazure R i 1 = 1 := by
  rw [isobaricDemazure_eq_add_mul_dividedDiff, dividedDiff_one, mul_zero, add_zero]

/-- Any `s_i`-invariant polynomial is fixed by `isobaricDemazure R i`. -/
theorem isobaricDemazure_of_swap_eq {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n - 1))
    {f : MvPolynomial (Fin n) R} (hf : rename (simpleSwap i) f = f) :
    isobaricDemazure R i f = f := by
  rw [isobaricDemazure_eq_add_mul_dividedDiff, (dividedDiff_symm_zero i f).mp hf, mul_zero,
    add_zero]

/-- Fixed-point characterization of `isobaricDemazure`: `π_i(f) = f ↔ s_i(f) = f`. -/
theorem isobaricDemazure_eq_self_iff {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) : isobaricDemazure R i f = f ↔ rename (simpleSwap i) f = f := by
  constructor
  · intro h
    have heq := isobaricDemazure_eq_add_mul_dividedDiff R i f
    rw [h] at heq
    have hdiff : X (rightIdx i) * dividedDiff R i f = 0 := by linear_combination -heq
    exact (dividedDiff_symm_zero i f).mpr
      (mul_X_eq_zero_of_ne (leftIdx_ne_rightIdx i).symm hdiff)
  · exact isobaricDemazure_of_swap_eq i

/-- Every Schur polynomial `diagramSchurPoly n R μ` is fixed by `isobaricDemazure`. -/
@[simp] theorem isobaricDemazure_diagramSchurPoly (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (μ : YoungDiagram) :
    isobaricDemazure R i (TauCeti.diagramSchurPoly n R μ) = TauCeti.diagramSchurPoly n R μ :=
  isobaricDemazure_of_swap_eq i (rename_simpleSwap_diagramSchurPoly R i μ)

@[simp] theorem rename_simpleSwap_isobaricDemazure (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    rename (simpleSwap i) (isobaricDemazure R i f) = isobaricDemazure R i f := by
  rw [isobaricDemazure_apply, rename_simpleSwap_dividedDiff]

/-- Left reflection absorption `s_i ∘ π_i = π_i` in `Module.End R (...)`. -/
theorem simpleReflect_comp_isobaricDemazure (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    simpleReflectLinear R i * isobaricDemazure R i = isobaricDemazure R i :=
  LinearMap.ext fun f ↦ rename_simpleSwap_isobaricDemazure R i f

/-- Idempotence `π_i ∘ π_i = π_i` in `Module.End R (...)`. -/
theorem isobaricDemazure_idempotent (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    isobaricDemazure R i * isobaricDemazure R i = isobaricDemazure R i :=
  LinearMap.ext fun f ↦ isobaricDemazure_of_swap_eq i (rename_simpleSwap_isobaricDemazure R i f)

/-- Right reflection identity `π_i ∘ s_i = 1 + s_i - π_i` in `Module.End R (...)`. -/
theorem isobaricDemazure_comp_simpleReflect (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    isobaricDemazure R i * simpleReflectLinear R i =
      1 + simpleReflectLinear R i - isobaricDemazure R i := by
  refine LinearMap.ext fun f ↦ eq_of_mul_X_sub_X_eq (leftIdx_ne_rightIdx i) ?_
  change (X (leftIdx i) - X (rightIdx i)) * isobaricDemazure R i (rename (simpleSwap i) f) =
    (X (leftIdx i) - X (rightIdx i)) * (f + rename (simpleSwap i) f - isobaricDemazure R i f)
  rw [mul_sub_isobaricDemazure, rename_simpleSwap_rename_simpleSwap, mul_sub,
    mul_sub_isobaricDemazure]
  ring

/-- Distant isobaric Demazure operators commute when `(i : ℕ) + 2 ≤ j`. -/
theorem isobaricDemazure_comm {R : Type*} [CommRing R] {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j) :
    isobaricDemazure R i * isobaricDemazure R j = isobaricDemazure R j * isobaricDemazure R i := by
  obtain ⟨⟨hi₀j₀, hi₀j₁⟩, ⟨hi₁j₀, _⟩⟩ := disjoint_indices h
  have hsj_Xi : rename (simpleSwap j) (X (leftIdx i) : MvPolynomial (Fin n) R) =
      X (leftIdx i) := by rw [rename_X, simpleSwap_apply_of_ne j hi₀j₀ hi₀j₁]
  have hsi_Xj : rename (simpleSwap i) (X (leftIdx j) : MvPolynomial (Fin n) R) =
      X (leftIdx j) := by rw [rename_X, simpleSwap_apply_of_ne i hi₀j₀.symm hi₁j₀.symm]
  refine LinearMap.ext fun f ↦ ?_
  change isobaricDemazure R i (isobaricDemazure R j f) =
    isobaricDemazure R j (isobaricDemazure R i f)
  rw [isobaricDemazure_apply, isobaricDemazure_apply, ← dividedDiff_mul_of_swap_eq j hsj_Xi,
    isobaricDemazure_apply, isobaricDemazure_apply, ← dividedDiff_mul_of_swap_eq i hsi_Xj,
    mul_left_comm (X (leftIdx i)) (X (leftIdx j)) f]
  exact LinearMap.congr_fun (dividedDiff_comm h) (X (leftIdx j) * (X (leftIdx i) * f))

/-- Coxeter braid relation `π_i ∘ π_{i+1} ∘ π_i = π_{i+1} ∘ π_i ∘ π_{i+1}` for adjacent isobaric
Demazure operators over any commutative ring `R`. -/
theorem isobaricDemazure_braid {R : Type*} [CommRing R] {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j) :
    isobaricDemazure R i * isobaricDemazure R j * isobaricDemazure R i =
      isobaricDemazure R j * isobaricDemazure R i * isobaricDemazure R j := by
  obtain ⟨hbj, hab, _, hac⟩ := adjacent_indices h
  have hs₁_ab : rename (simpleSwap i)
      (X (leftIdx i) * X (rightIdx i) : MvPolynomial (Fin n) R) =
      X (leftIdx i) * X (rightIdx i) := by
    rw [map_mul, rename_X, rename_X, simpleSwap_leftIdx, simpleSwap_rightIdx, mul_comm]
  have hs₂_a : rename (simpleSwap j) (X (leftIdx i) : MvPolynomial (Fin n) R) = X (leftIdx i) := by
    rw [rename_X, simpleSwap_apply_of_ne j hab hac]
  have hs₂_a_sq : rename (simpleSwap j)
      (X (leftIdx i) ^ 2 : MvPolynomial (Fin n) R) = X (leftIdx i) ^ 2 := by
    rw [map_pow, hs₂_a]
  refine LinearMap.ext fun f ↦ ?_
  change isobaricDemazure R i (isobaricDemazure R j (isobaricDemazure R i f)) =
    isobaricDemazure R j (isobaricDemazure R i (isobaricDemazure R j f))
  have hlhs : dividedDiff R i (dividedDiff R j (dividedDiff R i
      (X (leftIdx i) ^ 2 * X (rightIdx i) * f))) =
      isobaricDemazure R i (isobaricDemazure R j (isobaricDemazure R i f)) := by
    have h1 : X (leftIdx i) ^ 2 * X (rightIdx i) * f =
        (X (leftIdx i) * X (rightIdx i)) * (X (leftIdx i) * f) := by ring
    rw [h1, dividedDiff_mul_of_swap_eq i hs₁_ab, ← isobaricDemazure_apply,
      mul_assoc (X (leftIdx i)) (X (rightIdx i)), hbj, dividedDiff_mul_of_swap_eq j hs₂_a,
      ← isobaricDemazure_apply, ← isobaricDemazure_apply]
  have hrhs : dividedDiff R j (dividedDiff R i (dividedDiff R j
      (X (leftIdx i) ^ 2 * X (rightIdx i) * f))) =
      isobaricDemazure R j (isobaricDemazure R i (isobaricDemazure R j f)) := by
    have h1 : X (leftIdx i) ^ 2 * X (rightIdx i) * f =
        X (leftIdx i) ^ 2 * (X (leftIdx j) * f) := by
      rw [← hbj]
      ring
    rw [h1, dividedDiff_mul_of_swap_eq j hs₂_a_sq, ← isobaricDemazure_apply]
    have h2 : X (leftIdx i) ^ 2 * isobaricDemazure R j f =
        X (leftIdx i) * (X (leftIdx i) * isobaricDemazure R j f) := by ring
    rw [h2, dividedDiff_mul, dividedDiff_X_leftIdx, one_mul, rename_X, simpleSwap_leftIdx]
    change dividedDiff R j (X (leftIdx i) * isobaricDemazure R j f +
      X (rightIdx i) * isobaricDemazure R i (isobaricDemazure R j f)) = _
    rw [map_add, dividedDiff_mul_of_swap_eq j hs₂_a,
      (dividedDiff_symm_zero j _).mp (rename_simpleSwap_isobaricDemazure R j f),
      mul_zero, zero_add, hbj, ← isobaricDemazure_apply]
  rw [← hlhs, ← hrhs]
  exact LinearMap.congr_fun (dividedDiff_braid h) (X (leftIdx i) ^ 2 * X (rightIdx i) * f)

private theorem mul_sub_isobaricDemazure_fin_two (R : Type*) [CommRing R] (a b : ℕ) :
    (X (leftIdx (0 : Fin (2 - 1))) - X (rightIdx (0 : Fin (2 - 1)))) *
        isobaricDemazure R (0 : Fin (2 - 1)) (X 0 ^ a * X 1 ^ b) =
      (X 0 : MvPolynomial (Fin 2) R) ^ (a + 1) * X 1 ^ b - X 0 ^ b * X 1 ^ (a + 1) := by
  let i₀ : Fin (2 - 1) := 0
  rw [mul_sub_isobaricDemazure, show leftIdx i₀ = (0 : Fin 2) from rfl,
    show rightIdx i₀ = (1 : Fin 2) from rfl, map_mul, map_pow, map_pow, rename_X, rename_X,
    show simpleSwap i₀ (0 : Fin 2) = 1 from simpleSwap_leftIdx i₀,
    show simpleSwap i₀ (1 : Fin 2) = 0 from simpleSwap_rightIdx i₀]
  ring

/-- Action of `isobaricDemazure` on a two-variable dominant monomial `X 0 ^ a * X 1 ^ b` (`b ≤ a`):
`π_0(X_0^a X_1^b) = ∑_{k=0}^{a-b} X_0^{a-k} X_1^{b+k}`. -/
theorem isobaricDemazure_fin_two_monomial (R : Type*) [CommRing R] {a b : ℕ} (hab : b ≤ a) :
    isobaricDemazure R (0 : Fin (2 - 1)) (X 0 ^ a * X 1 ^ b) =
      ∑ k ∈ Finset.range (a - b + 1), X 0 ^ (a - k) * X 1 ^ (b + k) := by
  let i₀ : Fin (2 - 1) := 0
  apply eq_of_mul_X_sub_X_eq (leftIdx_ne_rightIdx i₀)
  have hsum : ∑ k ∈ Finset.range (a - b + 1),
      (X 0 : MvPolynomial (Fin 2) R) ^ (a - k) * X 1 ^ (b + k) =
      ∑ k ∈ Finset.range (a + 1 - b), 1 * X 1 ^ (b + k) * X 0 ^ (a + 1 - 1 - k) := by
    refine Finset.sum_congr (congrArg Finset.range (by omega)) fun k _ ↦ ?_
    rw [Nat.add_sub_cancel]
    ring
  rw [mul_sub_isobaricDemazure_fin_two, show leftIdx i₀ = (0 : Fin 2) from rfl,
    show rightIdx i₀ = (1 : Fin 2) from rfl, hsum]
  linear_combination geom_sum_monomial_aux (1 : MvPolynomial (Fin 2) R) (X 1) (X 0)
    (show b ≤ a + 1 by omega)

/-- Two-variable Demazure–Schur formula: for every Young diagram `μ` with at most `2` rows,
`isobaricDemazure` maps `X 0 ^ μ.rowLen 0 * X 1 ^ μ.rowLen 1` to `diagramSchurPoly 2 R μ`. -/
theorem isobaricDemazure_fin_two_eq_diagramSchurPoly (R : Type*) [CommRing R] (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ 2) :
    isobaricDemazure R (0 : Fin (2 - 1)) (X 0 ^ μ.rowLen 0 * X 1 ^ μ.rowLen 1) =
      TauCeti.diagramSchurPoly 2 R μ := by
  let i₀ : Fin (2 - 1) := 0
  have hl : leftIdx i₀ = (0 : Fin 2) := rfl
  have hr : rightIdx i₀ = (1 : Fin 2) := rfl
  apply eq_of_mul_X_sub_X_eq (leftIdx_ne_rightIdx i₀)
  have halt_van : TauCeti.alternant (Fin 2) R (fun j ↦ 2 - 1 - (j : ℕ)) =
      (X 0 : MvPolynomial (Fin 2) R) - X 1 := by
    rw [TauCeti.alternant_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, pow_zero,
      mul_one, one_mul]
    ring
  have halt_beta : TauCeti.alternant (Fin 2) R (fun j ↦ μ.betaNumber 2 j) =
      (X 0 : MvPolynomial (Fin 2) R) ^ (μ.rowLen 0 + 1) * X 1 ^ μ.rowLen 1 -
        X 0 ^ μ.rowLen 1 * X 1 ^ (μ.rowLen 0 + 1) := by
    rw [TauCeti.alternant_def, Matrix.det_fin_two]
    simp only [Matrix.of_apply, YoungDiagram.betaNumber_def, Fin.val_zero, Fin.val_one,
      Nat.sub_zero, Nat.sub_self, add_zero]
  have hjacobi := TauCeti.diagramSchurPoly_mul_alternant (R := R) 2 μ hμ
  rw [halt_van, halt_beta] at hjacobi
  rw [mul_sub_isobaricDemazure_fin_two, hl, hr,
    mul_comm (X 0 - X 1) (TauCeti.diagramSchurPoly 2 R μ), hjacobi]

end IsobaricDemazure

/-! ### 4. Demazure–Lusztig operators and the type-`A` Hecke representation -/

section DemazureLusztig

/-- Unnormalized Demazure–Lusztig operator `T_i(q) = (q - 1) • π_i + s_i` on
`MvPolynomial (Fin n) R` over any commutative ring `R`. -/
@[expose]
noncomputable def demazureLusztig {R : Type*} [CommRing R] (q : R) {n : ℕ} (i : Fin (n - 1)) :
    Module.End R (MvPolynomial (Fin n) R) :=
  (q - 1) • isobaricDemazure R i + simpleReflectLinear R i

theorem demazureLusztig_apply {R : Type*} [CommRing R] (q : R) {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    demazureLusztig q i f = (q - 1) • isobaricDemazure R i f + rename (simpleSwap i) f := rfl

/-- Lusztig's divided-difference formula `T_i(q)(f) = q • f - (X_{i₀} - q X_{i₁}) * ∂_i(f)`. -/
theorem demazureLusztig_eq_smul_sub_mul_dividedDiff {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    demazureLusztig q i f =
      q • f - (X (leftIdx i) - C q * X (rightIdx i)) * dividedDiff R i f := by
  have hs : rename (simpleSwap i) f =
      f - (X (leftIdx i) - X (rightIdx i)) * dividedDiff R i f := by
    linear_combination mul_sub_dividedDiff R i f
  rw [demazureLusztig_apply, isobaricDemazure_eq_add_mul_dividedDiff, hs]
  simp only [Algebra.smul_def, map_sub, map_one, algebraMap_eq]
  ring

/-- Specialization at `q = 1`: `demazureLusztig 1 i` recovers `simpleReflectLinear R i`. -/
@[simp] theorem demazureLusztig_one (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    demazureLusztig (1 : R) i = simpleReflectLinear R i := by
  simp only [demazureLusztig, sub_self, zero_smul, zero_add]

/-- `0`-Hecke specialization at `q = 0`: `demazureLusztig 0 i = s_i - π_i`. -/
@[simp] theorem demazureLusztig_zero (R : Type*) [CommRing R] {n : ℕ} (i : Fin (n - 1)) :
    demazureLusztig (0 : R) i = simpleReflectLinear R i - isobaricDemazure R i := by
  simp only [demazureLusztig, zero_sub, neg_one_smul]
  abel

private noncomputable def deformedDividedDiff {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (i : Fin (n - 1)) : Module.End R (MvPolynomial (Fin n) R) :=
  (LinearMap.mulLeft R (X (leftIdx i) - C q * X (rightIdx i))).comp (dividedDiff R i)

private theorem demazureLusztig_eq_sub_deformed {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (i : Fin (n - 1)) : demazureLusztig q i = q • 1 - deformedDividedDiff q i :=
  LinearMap.ext fun f ↦ demazureLusztig_eq_smul_sub_mul_dividedDiff q i f

private theorem dividedDiff_root_deformed {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (i : Fin (n - 1)) : dividedDiff R i (X (leftIdx i) - C q * X (rightIdx i)) = 1 + C q := by
  symm
  apply eq_dividedDiff_of_mul_sub_eq i
  rw [map_sub, map_mul, rename_C, rename_X, rename_X, simpleSwap_leftIdx, simpleSwap_rightIdx]
  ring

private theorem deformedDividedDiff_sq {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (i : Fin (n - 1)) :
    deformedDividedDiff q i * deformedDividedDiff q i = (1 + q) • deformedDividedDiff q i := by
  refine LinearMap.ext fun f ↦ ?_
  change (X (leftIdx i) - C q * X (rightIdx i)) *
      dividedDiff R i ((X (leftIdx i) - C q * X (rightIdx i)) * dividedDiff R i f) =
    (1 + q) • ((X (leftIdx i) - C q * X (rightIdx i)) * dividedDiff R i f)
  rw [mul_comm (X (leftIdx i) - C q * X (rightIdx i)) (dividedDiff R i f),
    dividedDiff_mul_of_swap_eq i (rename_simpleSwap_dividedDiff R i f), dividedDiff_root_deformed]
  simp only [Algebra.smul_def, map_add, map_one, algebraMap_eq]
  ring

/-- Quadratic Hecke relation `T_i(q)² = (q - 1) • T_i(q) + q • 1`. -/
theorem demazureLusztig_mul_self {R : Type*} [CommRing R] (q : R) {n : ℕ} (i : Fin (n - 1)) :
    demazureLusztig q i * demazureLusztig q i = (q - 1) • demazureLusztig q i + q • 1 := by
  rw [demazureLusztig_eq_sub_deformed]
  set D := deformedDividedDiff q i
  have hsq : D * D = (1 + q) • D := deformedDividedDiff_sq q i
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, hsq,
    smul_sub, sub_smul, add_smul, one_smul]
  abel

/-- Spherical `q`-eigenspace characterization: `T_i(q)(f) = q • f ↔ s_i(f) = f`, unconditionally
over every commutative ring `R` and scalar `q : R`. -/
theorem demazureLusztig_eq_smul_iff {R : Type*} [CommRing R] (q : R) {n : ℕ} (i : Fin (n - 1))
    (f : MvPolynomial (Fin n) R) :
    demazureLusztig q i f = q • f ↔ rename (simpleSwap i) f = f := by
  rw [demazureLusztig_eq_smul_sub_mul_dividedDiff]
  constructor
  · intro h
    have hzero : (X (leftIdx i) - C q * X (rightIdx i)) * dividedDiff R i f = 0 := by
      linear_combination -h
    exact (dividedDiff_symm_zero i f).mpr
      (mul_X_sub_C_mul_X_eq_zero (leftIdx_ne_rightIdx i) q hzero)
  · intro hf
    rw [(dividedDiff_symm_zero i f).mp hf, mul_zero, sub_zero]

theorem demazureLusztig_of_swap_eq {R : Type*} [CommRing R] (q : R) {n : ℕ} (i : Fin (n - 1))
    {f : MvPolynomial (Fin n) R} (hf : rename (simpleSwap i) f = f) :
    demazureLusztig q i f = q • f :=
  (demazureLusztig_eq_smul_iff q i f).mpr hf

/-- Every Schur polynomial `diagramSchurPoly n R μ` is a `q`-eigenfunction of `demazureLusztig`. -/
@[simp] theorem demazureLusztig_diagramSchurPoly {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (i : Fin (n - 1)) (μ : YoungDiagram) :
    demazureLusztig q i (TauCeti.diagramSchurPoly n R μ) =
      q • TauCeti.diagramSchurPoly n R μ :=
  demazureLusztig_of_swap_eq q i (rename_simpleSwap_diagramSchurPoly R i μ)

/-- Distant Demazure–Lusztig operators commute when `(i : ℕ) + 2 ≤ j`. -/
theorem demazureLusztig_comm {R : Type*} [CommRing R] (q : R) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j) :
    demazureLusztig q i * demazureLusztig q j = demazureLusztig q j * demazureLusztig q i := by
  obtain ⟨⟨hi₀j₀, hi₀j₁⟩, ⟨hi₁j₀, hi₁j₁⟩⟩ := disjoint_indices h
  let A_i : MvPolynomial (Fin n) R := X (leftIdx i) - C q * X (rightIdx i)
  let A_j : MvPolynomial (Fin n) R := X (leftIdx j) - C q * X (rightIdx j)
  have hsj_Ai : rename (simpleSwap j) A_i = A_i := by
    simp only [A_i, map_sub, map_mul, rename_C, rename_X,
      simpleSwap_apply_of_ne j hi₀j₀ hi₀j₁, simpleSwap_apply_of_ne j hi₁j₀ hi₁j₁]
  have hsi_Aj : rename (simpleSwap i) A_j = A_j := by
    simp only [A_j, map_sub, map_mul, rename_C, rename_X,
      simpleSwap_apply_of_ne i hi₀j₀.symm hi₁j₀.symm,
      simpleSwap_apply_of_ne i hi₀j₁.symm hi₁j₁.symm]
  have hDcomm : deformedDividedDiff q i * deformedDividedDiff q j =
      deformedDividedDiff q j * deformedDividedDiff q i := by
    refine LinearMap.ext fun f ↦ ?_
    change A_i * dividedDiff R i (A_j * dividedDiff R j f) =
      A_j * dividedDiff R j (A_i * dividedDiff R i f)
    rw [dividedDiff_mul_of_swap_eq i hsi_Aj, dividedDiff_mul_of_swap_eq j hsj_Ai]
    have hcd := LinearMap.congr_fun (dividedDiff_comm (R := R) h) f
    change dividedDiff R i (dividedDiff R j f) = dividedDiff R j (dividedDiff R i f) at hcd
    rw [hcd]
    ring
  rw [demazureLusztig_eq_sub_deformed q i, demazureLusztig_eq_sub_deformed q j]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
    smul_sub, hDcomm]
  abel

/-- Braid relation `T_i(q) * T_{i+1}(q) * T_i(q) = T_{i+1}(q) * T_i(q) * T_{i+1}(q)` for adjacent
Demazure–Lusztig operators over any commutative ring `R`. -/
theorem demazureLusztig_braid {R : Type*} [CommRing R] (q : R) {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j) :
    demazureLusztig q i * demazureLusztig q j * demazureLusztig q i =
      demazureLusztig q j * demazureLusztig q i * demazureLusztig q j := by
  obtain ⟨hbj, hab, hbc, hac⟩ := adjacent_indices h
  let A₁ : MvPolynomial (Fin n) R := X (leftIdx i) - C q * X (rightIdx i)
  let A₂ : MvPolynomial (Fin n) R := X (leftIdx j) - C q * X (rightIdx j)
  let A₁₃ : MvPolynomial (Fin n) R := X (leftIdx i) - C q * X (rightIdx j)
  have hA₂_eq : A₂ = X (rightIdx i) - C q * X (rightIdx j) := by
    dsimp only [A₂]
    rw [← hbj]
  have hs₁_c : simpleSwap i (rightIdx j) = rightIdx j := simpleSwap_apply_of_ne i hac.symm hbc.symm
  have hs₂_a : simpleSwap j (leftIdx i) = leftIdx i := simpleSwap_apply_of_ne j hab hac
  have hs₂_b : simpleSwap j (rightIdx i) = rightIdx j := by rw [hbj, simpleSwap_leftIdx]
  have hs₂_A₁ : rename (simpleSwap j) A₁ = A₁₃ := by
    simp only [A₁, A₁₃, map_sub, map_mul, rename_C, rename_X, hs₂_a, hs₂_b]
  have hs₁_A₂ : rename (simpleSwap i) A₂ = A₁₃ := by
    rw [hA₂_eq]
    simp only [A₁₃, map_sub, map_mul, rename_C, rename_X, simpleSwap_rightIdx, hs₁_c]
  have hd₂_A₁ : dividedDiff R j A₁ = -C q := by
    symm
    apply eq_dividedDiff_of_mul_sub_eq j
    rw [← hbj, hs₂_A₁]
    dsimp only [A₁, A₁₃]
    ring
  have hd₁_A₂ : dividedDiff R i A₂ = -1 := by
    symm
    apply eq_dividedDiff_of_mul_sub_eq i
    rw [hs₁_A₂, hA₂_eq]
    dsimp only [A₁₃]
    ring
  have hs₁_prod : rename (simpleSwap i) (A₂ * A₁₃) = A₂ * A₁₃ := by
    have hs₁_A₁₃ : rename (simpleSwap i) A₁₃ = A₂ := by
      rw [← hs₁_A₂, rename_simpleSwap_rename_simpleSwap]
    rw [map_mul, hs₁_A₂, hs₁_A₁₃, mul_comm]
  have hs₂_prod : rename (simpleSwap j) (A₁ * A₁₃) = A₁ * A₁₃ := by
    have hs₂_A₁₃ : rename (simpleSwap j) A₁₃ = A₁ := by
      rw [← hs₂_A₁, rename_simpleSwap_rename_simpleSwap]
    rw [map_mul, hs₂_A₁, hs₂_A₁₃, mul_comm]
  set D₁ := deformedDividedDiff q i
  set D₂ := deformedDividedDiff q j
  have hTL : D₁ * D₂ * D₁ = D₂ * D₁ * D₂ - q • D₂ + q • D₁ := by
    refine LinearMap.ext fun f ↦ ?_
    have hstep₁ : D₁ (D₂ (D₁ f)) - q • D₁ f =
        A₁ * A₂ * A₁₃ * dividedDiff R i (dividedDiff R j (dividedDiff R i f)) := by
      set g := dividedDiff R i f
      have hsg : rename (simpleSwap i) g = g := rename_simpleSwap_dividedDiff R i f
      change A₁ * dividedDiff R i (A₂ * dividedDiff R j (A₁ * g)) - q • (A₁ * g) = _
      rw [dividedDiff_mul R j A₁ g, hd₂_A₁, hs₂_A₁]
      have hexp₁ : A₂ * (-C q * g + A₁₃ * dividedDiff R j g) =
          g * (-C q * A₂) + (A₂ * A₁₃) * dividedDiff R j g := by ring
      rw [hexp₁, map_add, dividedDiff_mul_of_swap_eq i hsg, dividedDiff_mul_of_swap_eq i hs₁_prod]
      have hc_inv : rename (simpleSwap i) (-C q : MvPolynomial (Fin n) R) = -C q := by
        rw [map_neg, rename_C]
      rw [dividedDiff_mul_of_swap_eq i hc_inv, hd₁_A₂]
      simp only [Algebra.smul_def, algebraMap_eq]
      ring
    have hstep₂ : D₂ (D₁ (D₂ f)) - q • D₂ f =
        A₁ * A₂ * A₁₃ * dividedDiff R j (dividedDiff R i (dividedDiff R j f)) := by
      set g := dividedDiff R j f
      have hsg : rename (simpleSwap j) g = g := rename_simpleSwap_dividedDiff R j f
      change A₂ * dividedDiff R j (A₁ * dividedDiff R i (A₂ * g)) - q • (A₂ * g) = _
      rw [dividedDiff_mul R i A₂ g, hd₁_A₂, hs₁_A₂]
      have hexp₂ : A₁ * (-1 * g + A₁₃ * dividedDiff R i g) =
          g * (-A₁) + (A₁ * A₁₃) * dividedDiff R i g := by ring
      rw [hexp₂, map_add, dividedDiff_mul_of_swap_eq j hsg, dividedDiff_mul_of_swap_eq j hs₂_prod,
        map_neg, hd₂_A₁, neg_neg]
      simp only [Algebra.smul_def, algebraMap_eq]
      ring
    have hbr := LinearMap.congr_fun (dividedDiff_braid (R := R) h) f
    change dividedDiff R i (dividedDiff R j (dividedDiff R i f)) =
      dividedDiff R j (dividedDiff R i (dividedDiff R j f)) at hbr
    change D₁ (D₂ (D₁ f)) = D₂ (D₁ (D₂ f)) - q • D₂ f + q • D₁ f
    exact eq_add_of_sub_eq (by rw [hstep₁, hstep₂, hbr])
  have hsq₁ : D₁ * D₁ = (1 + q) • D₁ := deformedDividedDiff_sq q i
  have hsq₂ : D₂ * D₂ = (1 + q) • D₂ := deformedDividedDiff_sq q j
  rw [demazureLusztig_eq_sub_deformed q i, demazureLusztig_eq_sub_deformed q j]
  have hexp_lhs : (q • (1 : Module.End R _) - D₁) * (q • 1 - D₂) * (q • 1 - D₁) =
      (q * (q * q)) • 1 - (q * q) • (D₁ + D₂) + q • (D₁ * D₂ + D₂ * D₁) -
        (D₁ * D₂ * D₁ - q • D₁) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
      hsq₁, smul_add, smul_sub, add_smul, one_smul]
    abel
  have hexp_rhs : (q • (1 : Module.End R _) - D₂) * (q • 1 - D₁) * (q • 1 - D₂) =
      (q * (q * q)) • 1 - (q * q) • (D₁ + D₂) + q • (D₁ * D₂ + D₂ * D₁) -
        (D₂ * D₁ * D₂ - q • D₂) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
      hsq₂, smul_add, smul_sub, add_smul, one_smul]
    abel
  rw [hexp_lhs, hexp_rhs, hTL]
  abel

/-- Normalized Demazure–Lusztig operator `q₀⁻¹ • demazureLusztig (q₀ ^ 2) i` matching the
quadratic relation `T_i² = (q₀ - q₀⁻¹) • T_i + 1` of `TauCeti.TypeAHeckeAlgebra R q₀ n`. -/
@[expose] noncomputable def normalizedDemazureLusztig {R : Type*} [CommRing R] (q₀ : Rˣ) {n : ℕ}
    (i : Fin (n - 1)) : Module.End R (MvPolynomial (Fin n) R) :=
  (↑q₀⁻¹ : R) • demazureLusztig ((q₀ : R) ^ 2) i

theorem normalizedDemazureLusztig_apply {R : Type*} [CommRing R] (q₀ : Rˣ) {n : ℕ}
    (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    normalizedDemazureLusztig q₀ i f = (↑q₀⁻¹ : R) • demazureLusztig ((q₀ : R) ^ 2) i f := rfl

/-- Quadratic relation `T̃_i(q₀)² = (q₀ - q₀⁻¹) • T̃_i(q₀) + 1`. -/
theorem normalizedDemazureLusztig_mul_self {R : Type*} [CommRing R] (q₀ : Rˣ) {n : ℕ}
    (i : Fin (n - 1)) :
    normalizedDemazureLusztig q₀ i * normalizedDemazureLusztig q₀ i =
      ((q₀ : R) - ↑q₀⁻¹) • normalizedDemazureLusztig q₀ i + 1 := by
  have hinv : (q₀ : R) * ↑q₀⁻¹ = 1 := q₀.mul_inv
  rw [normalizedDemazureLusztig, smul_mul_smul, demazureLusztig_mul_self, smul_add, smul_smul,
    smul_smul]
  have hc₁ : ((↑q₀⁻¹ : R) * ↑q₀⁻¹) * ((q₀ : R) ^ 2 - 1) = ((q₀ : R) - ↑q₀⁻¹) * (↑q₀⁻¹ : R) := by
    linear_combination ((q₀ : R) * ↑q₀⁻¹) * hinv
  have hc₂ : ((↑q₀⁻¹ : R) * ↑q₀⁻¹) * (q₀ : R) ^ 2 = 1 := by
    linear_combination ((q₀ : R) * ↑q₀⁻¹ + 1) * hinv
  rw [hc₁, hc₂, one_smul, ← smul_smul]

theorem normalizedDemazureLusztig_comm {R : Type*} [CommRing R] (q₀ : Rˣ) {n : ℕ}
    {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    normalizedDemazureLusztig q₀ i * normalizedDemazureLusztig q₀ j =
      normalizedDemazureLusztig q₀ j * normalizedDemazureLusztig q₀ i := by
  rw [normalizedDemazureLusztig, normalizedDemazureLusztig, smul_mul_smul, smul_mul_smul,
    demazureLusztig_comm ((q₀ : R) ^ 2) h]

theorem normalizedDemazureLusztig_braid {R : Type*} [CommRing R] (q₀ : Rˣ) {n : ℕ}
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    normalizedDemazureLusztig q₀ i * normalizedDemazureLusztig q₀ j *
        normalizedDemazureLusztig q₀ i =
      normalizedDemazureLusztig q₀ j * normalizedDemazureLusztig q₀ i *
        normalizedDemazureLusztig q₀ j := by
  simp only [normalizedDemazureLusztig, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [demazureLusztig_braid ((q₀ : R) ^ 2) h]

/-- Universal `R`-algebra representation of `TauCeti.TypeAHeckeAlgebra R q₀ n` on
`MvPolynomial (Fin n) R` via normalized Demazure–Lusztig operators. -/
@[expose] noncomputable def heckePolynomialRep (R : Type*) [CommRing R] (q₀ : Rˣ) (n : ℕ) :
    TauCeti.TypeAHeckeAlgebra R q₀ n →ₐ[R] Module.End R (MvPolynomial (Fin n) R) :=
  TauCeti.TypeAHeckeAlgebra.lift (fun i ↦ normalizedDemazureLusztig q₀ i)
    (fun i ↦ normalizedDemazureLusztig_mul_self q₀ i)
    (fun h ↦ normalizedDemazureLusztig_braid q₀ h)
    (fun h ↦ normalizedDemazureLusztig_comm q₀ h)

/-- `heckePolynomialRep` maps each generator `T q₀ i` to `normalizedDemazureLusztig q₀ i`. -/
@[simp] theorem heckePolynomialRep_T (R : Type*) [CommRing R] (q₀ : Rˣ) (n : ℕ)
    (i : Fin (n - 1)) :
    heckePolynomialRep R q₀ n (TauCeti.TypeAHeckeAlgebra.T q₀ i) =
      normalizedDemazureLusztig q₀ i :=
  TauCeti.TypeAHeckeAlgebra.lift_T _ _ _ _ i

/-- Spherical eigenspace characterization for `heckePolynomialRep`:
`heckePolynomialRep R q₀ n (T q₀ i) f = q₀ • f ↔ s_i(f) = f`. -/
theorem heckePolynomialRep_T_eq_smul_iff (R : Type*) [CommRing R] (q₀ : Rˣ) {n : ℕ}
    (i : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    heckePolynomialRep R q₀ n (TauCeti.TypeAHeckeAlgebra.T q₀ i) f = (q₀ : R) • f ↔
      rename (simpleSwap i) f = f := by
  rw [heckePolynomialRep_T, normalizedDemazureLusztig_apply,
    ← demazureLusztig_eq_smul_iff ((q₀ : R) ^ 2) i f]
  constructor
  · intro h
    have hmul := congrArg ((q₀ : R) • ·) h
    rw [smul_smul, q₀.mul_inv, one_smul, smul_smul, ← sq] at hmul
    exact hmul
  · intro h
    rw [h, smul_smul]
    have hc : (↑q₀⁻¹ : R) * (q₀ : R) ^ 2 = (q₀ : R) := by
      linear_combination (q₀ : R) * q₀.inv_mul
    rw [hc]

/-- Spherical Schur eigenfunction theorem for `diagramSchurPoly`. -/
theorem heckePolynomialRep_T_diagramSchurPoly (R : Type*) [CommRing R] (q₀ : Rˣ) (n : ℕ)
    (i : Fin (n - 1)) (μ : YoungDiagram) :
    heckePolynomialRep R q₀ n (TauCeti.TypeAHeckeAlgebra.T q₀ i)
        (TauCeti.diagramSchurPoly n R μ) =
      (q₀ : R) • TauCeti.diagramSchurPoly n R μ :=
  (heckePolynomialRep_T_eq_smul_iff R q₀ i _).mpr (rename_simpleSwap_diagramSchurPoly R i μ)

/-- Spherical Schur eigenfunction theorem for partition-indexed `schurPoly` on `Fin n`. -/
theorem heckePolynomialRep_T_schurPoly (R : Type*) [CommRing R] (q₀ : Rˣ) (n : ℕ) {m : ℕ}
    (i : Fin (n - 1)) (μ : m.Partition) :
    heckePolynomialRep R q₀ n (TauCeti.TypeAHeckeAlgebra.T q₀ i)
        (TauCeti.schurPoly (Fin n) R μ) =
      (q₀ : R) • TauCeti.schurPoly (Fin n) R μ :=
  (heckePolynomialRep_T_eq_smul_iff R q₀ i _).mpr
    (TauCeti.schurPoly_isSymmetric μ (simpleSwap i))

end DemazureLusztig

/-! ### 5. Concrete witnesses and sharpness counterexamples over `ℤ` -/

section SharpnessAndWitnesses

private theorem single_one_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    Finsupp.single a 1 ≠ Finsupp.single b 1 := by
  intro hs
  have hv := Finsupp.ext_iff.mp hs b
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h.symm] at hv
  omega

/-- Sharpness of the reflection twist in the Leibniz rule over `ℤ`:
`∂_0(X_0^2) = X_0 + X_1 ≠ 2 X_0`, so the untwisted derivation formula fails. -/
theorem dividedDiff_untwisted_leibniz_counterexample :
    dividedDiff ℤ (0 : Fin (2 - 1)) ((X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) = X 0 + X 1 ∧
      dividedDiff ℤ (0 : Fin (2 - 1)) ((X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) ≠
        (2 : ℤ) • (X 0 : MvPolynomial (Fin 2) ℤ) := by
  let i₀ : Fin (2 - 1) := 0
  have hval : dividedDiff ℤ i₀ ((X 0 : MvPolynomial (Fin 2) ℤ) ^ 2) = X 0 + X 1 := by
    symm
    apply eq_dividedDiff_of_mul_sub_eq i₀
    change (X 0 - X 1) * (X 0 + X 1) = X 0 ^ 2 - rename (simpleSwap i₀) (X 0 ^ 2)
    rw [map_pow, rename_X, show simpleSwap i₀ (0 : Fin 2) = 1 from simpleSwap_leftIdx i₀]
    ring
  refine ⟨hval, fun heq ↦ ?_⟩
  rw [hval] at heq
  have hc := congrArg (MvPolynomial.lcoeff ℤ (Finsupp.single (1 : Fin 2) 1)) heq
  simp only [map_add, map_smul, lcoeff_apply, coeff_X,
    single_one_ne (show (0 : Fin 2) ≠ 1 by simp), ↓reduceIte, smul_zero, zero_add] at hc
  omega

/-- Sharpness of symmetry in the spherical eigenvalue theorem: for every `q : ℤ`, the
non-symmetric monomial `X_0` in `ℤ[X_0, X_1]` satisfies
`T_0(q)(X_0) = C (q - 1) * X_0 + C q * X_1 ≠ q • X_0`. -/
theorem demazureLusztig_X_zero_not_eigenvector (q : ℤ) :
    demazureLusztig q (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) ℤ) =
        C (q - 1) * X 0 + C q * X 1 ∧
      demazureLusztig q (0 : Fin (2 - 1)) (X 0 : MvPolynomial (Fin 2) ℤ) ≠
        q • (X 0 : MvPolynomial (Fin 2) ℤ) := by
  let i₀ : Fin (2 - 1) := 0
  have hval : demazureLusztig q i₀ (X 0 : MvPolynomial (Fin 2) ℤ) =
      C (q - 1) * X 0 + C q * X 1 := by
    rw [demazureLusztig_eq_smul_sub_mul_dividedDiff,
      show dividedDiff ℤ i₀ (X 0 : MvPolynomial (Fin 2) ℤ) = 1 from dividedDiff_X_leftIdx ℤ i₀]
    change q • (X 0 : MvPolynomial (Fin 2) ℤ) - (X 0 - C q * X 1) * 1 = _
    simp only [Algebra.smul_def, map_sub, map_one, algebraMap_eq]
    ring
  refine ⟨hval, fun heig ↦ ?_⟩
  have hswap := (demazureLusztig_eq_smul_iff q i₀ (X 0 : MvPolynomial (Fin 2) ℤ)).mp heig
  rw [rename_X, show simpleSwap i₀ (0 : Fin 2) = 1 from simpleSwap_leftIdx i₀] at hswap
  have hc := congrArg (MvPolynomial.lcoeff ℤ (Finsupp.single (1 : Fin 2) 1)) hswap
  simp only [lcoeff_apply, coeff_X, single_one_ne (show (0 : Fin 2) ≠ 1 by simp),
    ↓reduceIte] at hc
  omega

/-- Sharpness of the separation hypothesis `i + 2 ≤ j` for commutation: on `ℤ[X_0, X_1, X_2]`,
adjacent isobaric Demazure operators `π_0` and `π_1` do not commute on `X_0`. -/
private theorem isobaricDemazure_adjacent_noncomm_witness :
    (isobaricDemazure ℤ (0 : Fin (3 - 1)) * isobaricDemazure ℤ (1 : Fin (3 - 1)))
        (X 0 : MvPolynomial (Fin 3) ℤ) ≠
      (isobaricDemazure ℤ (1 : Fin (3 - 1)) * isobaricDemazure ℤ (0 : Fin (3 - 1)))
        (X 0 : MvPolynomial (Fin 3) ℤ) := by
  let i₀ : Fin (3 - 1) := 0
  let i₁ : Fin (3 - 1) := 1
  have hπ₁_X₀ : isobaricDemazure ℤ i₁ (X 0 : MvPolynomial (Fin 3) ℤ) = X 0 := by
    apply isobaricDemazure_of_swap_eq i₁
    rw [rename_X, simpleSwap_apply_of_ne i₁ (by simp [i₁, leftIdx]) (by simp [i₁, rightIdx])]
  have hπ₀_X₀ : isobaricDemazure ℤ i₀ (X 0 : MvPolynomial (Fin 3) ℤ) = X 0 + X 1 := by
    rw [isobaricDemazure_eq_rename_add_mul_dividedDiff, rename_X,
      show simpleSwap i₀ (0 : Fin 3) = 1 from simpleSwap_leftIdx i₀,
      show dividedDiff ℤ i₀ (X 0 : MvPolynomial (Fin 3) ℤ) = 1 from dividedDiff_X_leftIdx ℤ i₀]
    change (X 1 : MvPolynomial (Fin 3) ℤ) + X 0 * 1 = X 0 + X 1
    ring
  have hπ₁_X₁ : isobaricDemazure ℤ i₁ (X 1 : MvPolynomial (Fin 3) ℤ) = X 1 + X 2 := by
    rw [isobaricDemazure_eq_rename_add_mul_dividedDiff, rename_X,
      show simpleSwap i₁ (1 : Fin 3) = 2 from simpleSwap_leftIdx i₁,
      show dividedDiff ℤ i₁ (X 1 : MvPolynomial (Fin 3) ℤ) = 1 from dividedDiff_X_leftIdx ℤ i₁]
    change (X 2 : MvPolynomial (Fin 3) ℤ) + X 1 * 1 = X 1 + X 2
    ring
  intro heq
  change isobaricDemazure ℤ i₀ (isobaricDemazure ℤ i₁ (X 0)) =
    isobaricDemazure ℤ i₁ (isobaricDemazure ℤ i₀ (X 0)) at heq
  rw [hπ₁_X₀, hπ₀_X₀, map_add, hπ₁_X₀, hπ₁_X₁] at heq
  have hc := congrArg (MvPolynomial.lcoeff ℤ (Finsupp.single (2 : Fin 3) 1)) heq
  simp only [map_add, lcoeff_apply, coeff_X, single_one_ne (show (0 : Fin 3) ≠ 2 by simp),
    single_one_ne (show (1 : Fin 3) ≠ 2 by simp), ↓reduceIte] at hc
  omega

/-- Concrete non-scalar action witness for `heckePolynomialRep` over `ℤ` at `-1 ∈ ℤˣ` on three
strands: `heckePolynomialRep ℤ (-1) 3 (T (-1) 0)` sends `X_0` to `-X_1 ≠ (-1) • X_0`. -/
private theorem heckePolynomialRep_neg_one_witness :
    heckePolynomialRep ℤ (-1 : ℤˣ) 3 (TauCeti.TypeAHeckeAlgebra.T (-1 : ℤˣ) 0)
        (X 0 : MvPolynomial (Fin 3) ℤ) = -X 1 ∧
      heckePolynomialRep ℤ (-1 : ℤˣ) 3 (TauCeti.TypeAHeckeAlgebra.T (-1 : ℤˣ) 0)
          (X 0 : MvPolynomial (Fin 3) ℤ) ≠
        ((-1 : ℤˣ) : ℤ) • (X 0 : MvPolynomial (Fin 3) ℤ) := by
  let i₀ : Fin (3 - 1) := 0
  have hval : heckePolynomialRep ℤ (-1 : ℤˣ) 3 (TauCeti.TypeAHeckeAlgebra.T (-1 : ℤˣ) i₀)
      (X 0 : MvPolynomial (Fin 3) ℤ) = -X 1 := by
    rw [heckePolynomialRep_T, normalizedDemazureLusztig_apply,
      show ((-1 : ℤˣ) : ℤ) ^ 2 = 1 by norm_num, show (↑(-1 : ℤˣ)⁻¹ : ℤ) = -1 by norm_num,
      demazureLusztig_one, simpleReflectLinear_apply, rename_X,
      show simpleSwap i₀ (0 : Fin 3) = 1 from simpleSwap_leftIdx i₀, neg_one_smul]
  refine ⟨hval, fun heq ↦ ?_⟩
  rw [hval] at heq
  have hc := congrArg (MvPolynomial.lcoeff ℤ (Finsupp.single (1 : Fin 3) 1)) heq
  simp only [Units.val_neg, Units.val_one, neg_one_smul, map_neg, lcoeff_apply, coeff_X,
    single_one_ne (show (0 : Fin 3) ≠ 1 by simp), ↓reduceIte, neg_zero] at hc
  omega

end SharpnessAndWitnesses

end PaperLib.Automorphic.DemazureLusztigOperator
