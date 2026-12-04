module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.RingTheory.Polynomial.Binomial.Basis
import TauCeti.RingTheory.Polynomial.Binomial.Filtration

/-!
# Integer-Valued Polynomials, Pólya's Binomial Basis, and Non-Noetherian Structure

This module formalizes the ring `Int(ℤ)` of integer-valued rational polynomials, Pólya's
binomial `ℤ`-basis theorem via forward-difference Newton interpolation, and basic ring-theoretic
obstructions (`¬ IsNoetherianRing`, `¬ IsBezout`, `¬ UniqueFactorizationMonoid`, and fraction
field `RatFunc ℚ`) under standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.Polynomial.intValuedSubring`: the `ℤ`-subalgebra `Int(ℤ) ⊆ ℚ[X]` of
  rational polynomials taking integer values on `ℤ`.
* `PaperLib.NumberTheory.Polynomial.intValuedEval`: evaluation homomorphism
  `ev_n : intValuedSubring →ₐ[ℤ] ℤ` at `n : ℤ`.
* `PaperLib.NumberTheory.Polynomial.ofIntPoly`: canonical inclusion `ℤ[X] →ₐ[ℤ] intValuedSubring`.
* `PaperLib.NumberTheory.Polynomial.fwdDiffPoly`: forward-difference `ℚ`-linear endomorphism
  `Δ f(X) = f(X + 1) - f(X)` on `ℚ[X]`.
* `PaperLib.NumberTheory.Polynomial.intValuedBinomialBasis`: Pólya's free `ℤ`-module basis of
  `intValuedSubring` by binomial polynomials `Ring.choose X k`.
* `PaperLib.NumberTheory.Polynomial.intValuedDegreeLE`: bounded-degree `ℤ`-submodules of
  `intValuedSubring`.

## Main results

* `PaperLib.NumberTheory.Polynomial.intValued_binomialPoly_zBasis` and
  `PaperLib.NumberTheory.Polynomial.intValued_existsUnique_binomial_expansion`: Pólya's free
  `ℤ`-module basis theorem with Newton forward-difference coordinates at `0`.
* `PaperLib.NumberTheory.Polynomial.finrank_intValuedDegreeLE`,
  `PaperLib.NumberTheory.Polynomial.two_smul_ringChoose_X_two`, and
  `PaperLib.NumberTheory.Polynomial.X_sq_binomial_expansion`: every bounded-degree stage
  `intValuedDegreeLE d` is finite and free of `ℤ`-rank `d + 1`, with explicit degree-`2`
  binomial expansions.
* `PaperLib.NumberTheory.Polynomial.exists_pos_clear_denom`,
  `PaperLib.NumberTheory.Polynomial.exists_pos_clear_denom_finset`, and
  `PaperLib.NumberTheory.Polynomial.intValued_modEq_of_denom`: denominator clearing and `p`-adic
  local constancy.
* `PaperLib.NumberTheory.Polynomial.not_isNoetherianRing_intValuedSubring`,
  `PaperLib.NumberTheory.Polynomial.not_isBezout_intValuedSubring`,
  `PaperLib.NumberTheory.Polynomial.not_uniqueFactorizationMonoid_intValuedSubring`, and
  `PaperLib.NumberTheory.Polynomial.isFractionRing_intValuedSubring`: structural obstructions and
  fraction field `RatFunc ℚ`.

## Implementation notes

The subalgebra `intValuedSubring : Subalgebra ℤ ℚ[X]` is built directly over `ℚ[X]` and anchored
on the `TauCeti` binomial-polynomial basis infrastructure
`TauCeti.RingTheory.Polynomial.Binomial.Basis` and
`TauCeti.RingTheory.Polynomial.Binomial.Filtration`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. IV,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [H. Matsumura, *Commutative Ring Theory*][matsumura_1987] (1987), Cambridge University Press,
  Ch. 1 & Ch. 4, doi:10.1017/CBO9781139171762, ISBN 9781139171762.
* G. Pólya, *Über ganzwertige Polynome in algebraischen Zahlkörpern*,
  J. Reine Angew. Math. 149 (1919), 97–116.
* P.-J. Cahen and J.-L. Chabert, *Integer-Valued Polynomials*, Math. Surveys Monogr. 48,
  Amer. Math. Soc., Providence, RI, 1997.

## Tags

integer-valued polynomials, Polya basis, binomial polynomials, non-Noetherian, Bezout domain
-/

public section

open Polynomial
open scoped BigOperators Nat

namespace PaperLib.NumberTheory.Polynomial

/-! ### Section 1: The ring `Int(ℤ)` of integer-valued polynomials -/

/-- The subalgebra `Int(ℤ) ⊆ ℚ[X]` of rational polynomials taking integer values on `ℤ`. -/
def intValuedSubring : Subalgebra ℤ ℚ[X] where
  carrier := {f : ℚ[X] | ∀ n : ℤ, ∃ k : ℤ, f.eval (n : ℚ) = (k : ℚ)}
  mul_mem' hf hg n := by
    obtain ⟨a, ha⟩ := hf n; obtain ⟨b, hb⟩ := hg n; exact ⟨a * b, by simp [ha, hb]⟩
  one_mem' _ := ⟨1, by simp⟩
  add_mem' hf hg n := by
    obtain ⟨a, ha⟩ := hf n; obtain ⟨b, hb⟩ := hg n; exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' _ := ⟨0, by simp⟩
  algebraMap_mem' a _ := ⟨a, by simp⟩

theorem intValuedSubring_def :
    (intValuedSubring : Set ℚ[X]) =
      {f : ℚ[X] | ∀ n : ℤ, ∃ k : ℤ, f.eval (n : ℚ) = (k : ℚ)} := by
  rfl

theorem mem_intValuedSubring_iff {f : ℚ[X]} :
    f ∈ intValuedSubring ↔ ∀ n : ℤ, ∃ k : ℤ, f.eval (n : ℚ) = (k : ℚ) := Iff.rfl

/-- Evaluation of an integer-valued polynomial at an integer `n : ℤ`. -/
noncomputable def intValuedEval (n : ℤ) : intValuedSubring →ₐ[ℤ] ℤ where
  toFun f := Classical.choose (f.2 n)
  map_one' := Int.cast_injective (α := ℚ) <| by
    rw [← Classical.choose_spec ((1 : intValuedSubring).2 n)]; simp
  map_mul' f g := Int.cast_injective (α := ℚ) <| by
    push_cast; rw [← Classical.choose_spec ((f * g).2 n), ← Classical.choose_spec (f.2 n),
      ← Classical.choose_spec (g.2 n)]; simp
  map_zero' := Int.cast_injective (α := ℚ) <| by
    rw [← Classical.choose_spec ((0 : intValuedSubring).2 n)]; simp
  map_add' f g := Int.cast_injective (α := ℚ) <| by
    push_cast; rw [← Classical.choose_spec ((f + g).2 n), ← Classical.choose_spec (f.2 n),
      ← Classical.choose_spec (g.2 n)]; simp
  commutes' c := Int.cast_injective (α := ℚ) <| by
    rw [← Classical.choose_spec ((algebraMap ℤ intValuedSubring c).2 n)]
    change (C (c : ℚ)).eval (n : ℚ) = (c : ℚ)
    simp

@[simp]
theorem intCast_intValuedEval (n : ℤ) (f : intValuedSubring) :
    (intValuedEval n f : ℚ) = (f : ℚ[X]).eval (n : ℚ) := (Classical.choose_spec (f.2 n)).symm

theorem intValuedEval_eq_iff (n : ℤ) (f : intValuedSubring) (k : ℤ) :
    intValuedEval n f = k ↔ (f : ℚ[X]).eval (n : ℚ) = (k : ℚ) := by
  rw [← Int.cast_inj (α := ℚ), intCast_intValuedEval]

/-- Evaluating `p.map (Int.castRingHom ℚ)` at `n : ℤ` gives `(p.eval n : ℚ)`. -/
theorem eval_map_intCast (p : ℤ[X]) (n : ℤ) :
    (p.map (Int.castRingHom ℚ)).eval (n : ℚ) = ((p.eval n : ℤ) : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

/-- Every polynomial with integer coefficients lies in `intValuedSubring`. -/
theorem map_intCast_mem_intValuedSubring (p : ℤ[X]) :
    p.map (Int.castRingHom ℚ) ∈ intValuedSubring := fun n ↦ ⟨p.eval n, eval_map_intCast p n⟩

/-- The canonical inclusion `ℤ[X] →ₐ[ℤ] intValuedSubring`. -/
noncomputable def ofIntPoly : ℤ[X] →ₐ[ℤ] intValuedSubring :=
  (Polynomial.mapAlgHom (Algebra.ofId ℤ ℚ)).codRestrict intValuedSubring
    (fun p ↦ by
      simp [RingHom.eq_intCast' (algebraMap ℤ ℚ), map_intCast_mem_intValuedSubring p])

@[simp]
theorem coe_ofIntPoly (p : ℤ[X]) : (ofIntPoly p : ℚ[X]) = p.map (Int.castRingHom ℚ) := by
  ext n
  change (p.map (algebraMap ℤ ℚ)).coeff n = (p.map (Int.castRingHom ℚ)).coeff n
  rw [RingHom.eq_intCast' (algebraMap ℤ ℚ)]

@[simp]
theorem intValuedEval_ofIntPoly (n : ℤ) (p : ℤ[X]) :
    intValuedEval n (ofIntPoly p) = p.eval n := by
  rw [intValuedEval_eq_iff, coe_ofIntPoly, eval_map_intCast]

theorem X_mem_intValuedSubring : (X : ℚ[X]) ∈ intValuedSubring := fun n ↦ ⟨n, by simp⟩

theorem C_intCast_mem_intValuedSubring (a : ℤ) : C (a : ℚ) ∈ intValuedSubring :=
  fun _ ↦ ⟨a, by simp⟩

/-- `intValuedSubring` is closed under polynomial composition. -/
theorem comp_mem_intValuedSubring {f g : ℚ[X]}
    (hf : f ∈ intValuedSubring) (hg : g ∈ intValuedSubring) : f.comp g ∈ intValuedSubring := by
  intro n; obtain ⟨m, hm⟩ := hg n; obtain ⟨k, hk⟩ := hf m
  exact ⟨k, by rw [Polynomial.eval_comp, hm, hk]⟩

private noncomputable abbrev tcBinomialRing : BinomialRing ℚ[X] :=
  @instBinomialRingOfModuleNNRat ℚ[X] _ TauCeti.moduleNNRat _

private theorem ringChoose_unique (b₁ b₂ : BinomialRing ℚ[X]) (r : ℚ[X]) (k : ℕ) :
    @Ring.choose ℚ[X] _ _ b₁ r k = @Ring.choose ℚ[X] _ _ b₂ r k := by
  have h1 := @Ring.descPochhammer_eq_factorial_smul_choose ℚ[X] _ _ b₁ _ r k
  have h2 := @Ring.descPochhammer_eq_factorial_smul_choose ℚ[X] _ _ b₂ _ r k
  have h3 : (k ! : ℕ) • @Ring.choose ℚ[X] _ _ b₁ r k = (k ! : ℕ) • @Ring.choose ℚ[X] _ _ b₂ r k :=
    h1.symm.trans h2
  exact (nsmul_right_inj (Nat.factorial_ne_zero k)).mp h3

/-- Evaluating `Ring.choose X k` at `n : ℤ` yields `(Ring.choose n k : ℚ)`. -/
theorem eval_intCast_ringChoose_X (k : ℕ) (n : ℤ) :
    (Ring.choose (X : ℚ[X]) k).eval (n : ℚ) = ((Ring.choose n k : ℤ) : ℚ) := by
  have h1 := Ring.map_choose (Polynomial.evalRingHom (n : ℚ)) (X : ℚ[X]) k
  have h2 := Ring.map_choose (Int.castRingHom ℚ) n k
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, eq_intCast] at h1 h2
  exact h1.trans h2.symm

/-- Every binomial polynomial `Ring.choose X k` lies in `intValuedSubring`. -/
theorem ringChoose_X_mem_intValuedSubring (k : ℕ) :
    Ring.choose (X : ℚ[X]) k ∈ intValuedSubring :=
  fun n ↦ ⟨Ring.choose n k, eval_intCast_ringChoose_X k n⟩

@[simp]
theorem intValuedEval_ringChoose_X (n : ℤ) (k : ℕ) :
    intValuedEval n ⟨Ring.choose (X : ℚ[X]) k, ringChoose_X_mem_intValuedSubring k⟩ =
      Ring.choose n k := by
  rw [intValuedEval_eq_iff]; exact eval_intCast_ringChoose_X k n

/-- Example: `X(X - 1)/2` lies in `intValuedSubring`. -/
theorem ringChoose_X_two_mem_intValuedSubring :
    Ring.choose (X : ℚ[X]) 2 ∈ intValuedSubring := ringChoose_X_mem_intValuedSubring 2

/-- Counterexample: the constant `1/2` does not lie in `intValuedSubring`. -/
theorem C_inv_two_notMem_intValuedSubring : C (2⁻¹ : ℚ) ∉ intValuedSubring := by
  intro h; obtain ⟨k, hk⟩ := h 0; simp only [Polynomial.eval_C] at hk
  have : (1 : ℤ) = 2 * k := Int.cast_injective (α := ℚ) (by push_cast; linarith)
  omega

/-! ### Section 2: Pólya's binomial polynomial `ℤ`-basis -/

/-- Forward-difference operator `Δ f(X) = f(X + 1) - f(X)` on `ℚ[X]`. -/
noncomputable def fwdDiffPoly : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun f := f.comp (X + 1) - f
  map_add' f g := by rw [Polynomial.add_comp]; ring
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp]; ring

@[simp]
theorem fwdDiffPoly_apply (f : ℚ[X]) : fwdDiffPoly f = f.comp (X + 1) - f := by
  rfl

private theorem iterate_fwdDiffPoly_mem_intValuedSubring (k : ℕ) {f : ℚ[X]}
    (hf : f ∈ intValuedSubring) : fwdDiffPoly^[k] f ∈ intValuedSubring := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact intValuedSubring.sub_mem (comp_mem_intValuedSubring ih
      (intValuedSubring.add_mem X_mem_intValuedSubring intValuedSubring.one_mem)) ih

private theorem fwdDiffPoly_ringChoose_X_succ (n : ℕ) :
    fwdDiffPoly (Ring.choose (X : ℚ[X]) (n + 1)) = Ring.choose (X : ℚ[X]) n := by
  let ψ : ℚ[X] →+* ℚ[X] := (Polynomial.aeval (X + 1 : ℚ[X])).toRingHom
  have hψ : ∀ p : ℚ[X], ψ p = p.comp (X + 1) := fun p ↦ by
    change Polynomial.aeval (X + 1 : ℚ[X]) p = p.comp (X + 1)
    rw [Polynomial.aeval_def, Polynomial.comp]; rfl
  have hcomp : (Ring.choose (X : ℚ[X]) (n + 1)).comp (X + 1) =
      Ring.choose (X + 1 : ℚ[X]) (n + 1) := by
    simpa [hψ, Polynomial.X_comp] using Ring.map_choose ψ (X : ℚ[X]) (n + 1)
  rw [fwdDiffPoly_apply, hcomp, Ring.choose_succ_succ]; ring

private theorem iterate_fwdDiffPoly_ringChoose_X (k n : ℕ) :
    fwdDiffPoly^[k] (Ring.choose (X : ℚ[X]) n) =
      if k ≤ n then Ring.choose (X : ℚ[X]) (n - k) else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero =>
      have hz : ∀ m, fwdDiffPoly^[m] (0 : ℚ[X]) = 0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ihm => simp [Function.iterate_succ_apply', ihm]
      simp [hz]
    | succ n => rw [fwdDiffPoly_ringChoose_X_succ, ih n]; simp

/-- Evaluating `Ring.choose X m` at `0` gives `1` if `m = 0` and `0` otherwise. -/
theorem eval_zero_ringChoose_X (m : ℕ) :
    (Ring.choose (X : ℚ[X]) m).eval 0 = if m = 0 then 1 else 0 := by
  have h := eval_intCast_ringChoose_X m 0
  rw [Int.cast_zero] at h; rw [h, Ring.choose_zero_ite]; split_ifs <;> simp

private theorem iterate_fwdDiffPoly_eq_pow (n : ℕ) (f : ℚ[X]) :
    fwdDiffPoly^[n] f = (fwdDiffPoly ^ n) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, ih]

private theorem binomialPolynomialBasis_repr_eq_fwdDiff (f : ℚ[X]) (n : ℕ) :
    (TauCeti.binomialPolynomialBasis ℚ).repr f n = (fwdDiffPoly^[n] f).eval 0 := by
  let ev0 : ℚ[X] →ₗ[ℚ] ℚ := (Polynomial.aeval (0 : ℚ)).toLinearMap
  have hev0 : ∀ p : ℚ[X], ev0 p = p.eval 0 := fun p ↦ by simp [ev0]
  conv_rhs => rw [← (TauCeti.binomialPolynomialBasis ℚ).linearCombination_repr f]
  rw [iterate_fwdDiffPoly_eq_pow, ← hev0, ← LinearMap.comp_apply, Finsupp.linearCombination_apply,
    map_finsuppSum, Finsupp.sum_eq_single n]
  · simp only [LinearMap.comp_apply, hev0, ← iterate_fwdDiffPoly_eq_pow,
      TauCeti.binomialPolynomialBasis_apply, map_smul, smul_eq_mul]
    rw [ringChoose_unique _ inferInstance, iterate_fwdDiffPoly_ringChoose_X]; simp
  · intro k _ hkn
    simp only [LinearMap.comp_apply, hev0, ← iterate_fwdDiffPoly_eq_pow,
      TauCeti.binomialPolynomialBasis_apply, map_smul, smul_eq_mul]
    rw [ringChoose_unique _ inferInstance, iterate_fwdDiffPoly_ringChoose_X]
    by_cases hnk : n ≤ k
    · simp [hnk, eval_zero_ringChoose_X, show k - n ≠ 0 by omega]
    · simp [hnk]
  · simp

private theorem mem_intValuedSubring_iff_mem_ringChooseSpan (f : ℚ[X]) :
    f ∈ intValuedSubring ↔ f ∈ @TauCeti.ringChooseSpan ℚ[X] _ _ tcBinomialRing X := by
  constructor
  · intro hf; let b := TauCeti.binomialPolynomialBasis ℚ
    have hcoeff : ∀ n : ℕ, ∃ z : ℤ, b.repr f n = (z : ℚ) := fun n ↦ by
      rw [binomialPolynomialBasis_repr_eq_fwdDiff]
      obtain ⟨z, hz⟩ := iterate_fwdDiffPoly_mem_intValuedSubring n hf 0
      exact ⟨z, by simpa using hz⟩
    choose z hz using hcoeff
    let a : ℕ →₀ ℤ :=
      { support := (b.repr f).support
        toFun := fun n ↦ if n ∈ (b.repr f).support then z n else 0
        mem_support_toFun := fun n ↦ by
          by_cases hn : n ∈ (b.repr f).support
          · simp only [hn, ↓reduceIte, ne_eq, true_iff]
            exact fun hzn ↦ (Finsupp.mem_support_iff.mp hn) (by rw [hz n, hzn, Int.cast_zero])
          · simp [hn] }
    rw [TauCeti.mem_ringChooseSpan_X_iff_existsUnique ℚ]
    have hsum_a : a.sum (fun n c ↦ c • @Ring.choose ℚ[X] _ _ tcBinomialRing X n) = f := by
      have hfsum : (b.repr f).sum (fun n c ↦ c • b n) = f := by
        simpa [Finsupp.linearCombination_apply] using b.linearCombination_repr f
      rw [← hfsum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [a, Finsupp.coe_mk, hn, ↓reduceIte]; dsimp only [b]
      rw [TauCeti.binomialPolynomialBasis_apply, zsmul_eq_mul, hz n, Algebra.smul_def,
        Polynomial.algebraMap_eq, Polynomial.C_eq_intCast]
    refine ⟨a, hsum_a, fun a' ha' ↦ ?_⟩
    have hdiff : (a' - a).sum (fun n c ↦ c • @Ring.choose ℚ[X] _ _ tcBinomialRing X n) = 0 := by
      rw [Finsupp.sum_sub_index (fun _ _ _ ↦ sub_smul _ _ _), ha', hsum_a, sub_self]
    exact sub_eq_zero.mp ((linearIndependent_iff.mp (TauCeti.linearIndependent_ringChoose_X_int
      (K := ℚ))) (a' - a) (by simpa [Finsupp.linearCombination_apply] using hdiff))
  · intro hf
    obtain ⟨a, ha, _⟩ := (TauCeti.mem_ringChooseSpan_X_iff_existsUnique ℚ f).mp hf
    rw [← ha, Finsupp.sum]
    refine intValuedSubring.sum_mem fun n _ ↦ ?_
    rw [ringChoose_unique _ inferInstance]
    exact intValuedSubring.zsmul_mem (ringChoose_X_mem_intValuedSubring n) (a n)

/-- Pólya's binomial `ℤ`-module basis of `intValuedSubring` given by `Ring.choose X k`. -/
noncomputable def intValuedBinomialBasis : Module.Basis ℕ ℤ intValuedSubring :=
  (TauCeti.ringChooseSpanBasisX ℚ).map
    { toFun := fun f ↦ ⟨f.1, (mem_intValuedSubring_iff_mem_ringChooseSpan f.1).mpr f.2⟩
      invFun := fun f ↦ ⟨f.1, (mem_intValuedSubring_iff_mem_ringChooseSpan f.1).mp f.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem coe_intValuedBinomialBasis (n : ℕ) :
    (intValuedBinomialBasis n : ℚ[X]) = Ring.choose X n := by
  change (TauCeti.ringChooseSpanBasisX ℚ n : ℚ[X]) = Ring.choose X n
  rw [TauCeti.coe_ringChooseSpanBasisX_apply]; exact ringChoose_unique _ inferInstance X n

/-- Forward-difference Newton coordinate formula for the binomial basis of `intValuedSubring`. -/
theorem intCast_intValuedBinomialBasis_repr (f : intValuedSubring) (n : ℕ) :
    (intValuedBinomialBasis.repr f n : ℚ) = (fwdDiffPoly^[n] (f : ℚ[X])).eval 0 := by
  rw [← binomialPolynomialBasis_repr_eq_fwdDiff]
  have hsum : ((intValuedBinomialBasis.repr f).sum
      (fun j z ↦ z • intValuedBinomialBasis j) : intValuedSubring) = f := by
    simpa [Finsupp.linearCombination_apply] using
      intValuedBinomialBasis.linearCombination_repr f
  have hval : (intValuedBinomialBasis.repr f).sum
      (fun j z ↦ z • @Ring.choose ℚ[X] _ _ tcBinomialRing X j) = (f : ℚ[X]) := by
    have hv := congr_arg intValuedSubring.val hsum
    rw [Finsupp.sum, map_sum] at hv; rw [Finsupp.sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hv
    rw [Subalgebra.val_apply, SetLike.val_smul, coe_intValuedBinomialBasis,
      ringChoose_unique tcBinomialRing inferInstance]
  have hrepr := TauCeti.binomialPolynomialBasis_repr_sum_zsmul (K := ℚ)
    (intValuedBinomialBasis.repr f) n
  rw [hval] at hrepr; exact hrepr.symm

/-- Pólya's theorem: the binomial polynomials `Ring.choose X n` form a free `ℤ`-module basis of
`intValuedSubring` whose coordinates are given by iterated forward differences at `0`. -/
theorem intValued_binomialPoly_zBasis :
    ∃ b : Module.Basis ℕ ℤ intValuedSubring,
      (∀ n : ℕ, (b n : ℚ[X]) = Ring.choose X n) ∧
      (∀ (f : intValuedSubring) (n : ℕ),
        (b.repr f n : ℚ) = (fwdDiffPoly^[n] (f : ℚ[X])).eval 0) :=
  ⟨intValuedBinomialBasis, coe_intValuedBinomialBasis, intCast_intValuedBinomialBasis_repr⟩

/-- Uniqueness of the `ℤ`-linear expansion of an integer-valued polynomial in the binomial basis. -/
theorem intValued_existsUnique_binomial_expansion (f : intValuedSubring) :
    ∃! a : ℕ →₀ ℤ, a.sum (fun n z ↦ z • Ring.choose (X : ℚ[X]) n) = (f : ℚ[X]) := by
  have h := (TauCeti.mem_ringChooseSpan_X_iff_existsUnique ℚ (f : ℚ[X])).mp
    ((mem_intValuedSubring_iff_mem_ringChooseSpan (f : ℚ[X])).mp f.2)
  have hconv : ∀ b : ℕ →₀ ℤ, b.sum (fun n z ↦ z • Ring.choose (X : ℚ[X]) n) =
      b.sum (fun n z ↦ z • @Ring.choose ℚ[X] _ _ tcBinomialRing X n) := fun b ↦
    Finsupp.sum_congr fun n _ ↦ by rw [ringChoose_unique inferInstance tcBinomialRing]
  exact h.imp fun a ha ↦ ⟨(hconv a).trans ha.1, fun b hb ↦ ha.2 b ((hconv b).symm.trans hb)⟩

/-- The `ℤ`-submodule of `intValuedSubring` consisting of polynomials of degree at most `d`. -/
def intValuedDegreeLE (d : ℕ) : Submodule ℤ intValuedSubring where
  carrier := {f : intValuedSubring | (f : ℚ[X]).degree ≤ d}
  add_mem' hf hg := le_trans (Polynomial.degree_add_le _ _) (max_le hf hg)
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    change ((c : ℤ) • (f : ℚ[X])).degree ≤ d; rw [zsmul_eq_mul]
    calc ((c : ℚ[X]) * (f : ℚ[X])).degree
        ≤ (c : ℚ[X]).degree + (f : ℚ[X]).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (d : WithBot ℕ) :=
          add_le_add (by rw [← Polynomial.C_eq_intCast]; exact Polynomial.degree_C_le) hf
      _ = d := zero_add _

/-- Definitional unfolding of `intValuedDegreeLE`. -/
theorem intValuedDegreeLE_def (d : ℕ) :
    (intValuedDegreeLE d : Set intValuedSubring) =
      {f : intValuedSubring | (f : ℚ[X]).degree ≤ d} := by
  rfl

@[simp]
theorem mem_intValuedDegreeLE_iff (d : ℕ) (f : intValuedSubring) :
    f ∈ intValuedDegreeLE d ↔ (f : ℚ[X]).degree ≤ d := Iff.rfl

/-- `intValuedDegreeLE` is monotone in the degree bound `d`. -/
@[gcongr]
theorem intValuedDegreeLE_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    intValuedDegreeLE d₁ ≤ intValuedDegreeLE d₂ := fun _ hf ↦
  le_trans hf (WithBot.coe_le_coe.mpr h)

private noncomputable def intValuedDegreeLEEquiv (d : ℕ) :
    intValuedDegreeLE d ≃ₗ[ℤ] TauCeti.ringChooseDegreeLE ℚ d where
  toFun f := ⟨(f.1 : ℚ[X]), (TauCeti.mem_ringChooseDegreeLE_iff ℚ _ d).mpr
    ⟨(mem_intValuedSubring_iff_mem_ringChooseSpan _).mp f.1.2, f.2⟩⟩
  invFun g := ⟨⟨g.1, (mem_intValuedSubring_iff_mem_ringChooseSpan g.1).mpr
    ((TauCeti.mem_ringChooseDegreeLE_iff ℚ g.1 d).mp g.2).1⟩,
    ((TauCeti.mem_ringChooseDegreeLE_iff ℚ g.1 d).mp g.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def intValuedDegreeLEBasis (d : ℕ) :
    Module.Basis (Fin (d + 1)) ℤ (intValuedDegreeLE d) :=
  (TauCeti.ringChooseDegreeLEBasis ℚ d).map (intValuedDegreeLEEquiv d).symm

/-- Every bounded-degree stage `intValuedDegreeLE d` is a finite `ℤ`-module. -/
instance instModuleFiniteIntValuedDegreeLE (d : ℕ) :
    Module.Finite ℤ (intValuedDegreeLE d) :=
  Module.Finite.of_basis (intValuedDegreeLEBasis d)

/-- Every bounded-degree stage `intValuedDegreeLE d` is a free `ℤ`-module. -/
instance instModuleFreeIntValuedDegreeLE (d : ℕ) :
    Module.Free ℤ (intValuedDegreeLE d) :=
  Module.Free.of_basis (intValuedDegreeLEBasis d)

/-- The `ℤ`-module of integer-valued polynomials of degree `≤ d` has rank `d + 1`. -/
theorem finrank_intValuedDegreeLE (d : ℕ) :
    Module.finrank ℤ (intValuedDegreeLE d) = d + 1 := by
  rw [(intValuedDegreeLEEquiv d).finrank_eq, TauCeti.finrank_ringChooseDegreeLE]

/-- Identity `2 • Ring.choose (X : ℚ[X]) 2 = X * (X - 1)`. -/
theorem two_smul_ringChoose_X_two :
    (2 : ℤ) • Ring.choose (X : ℚ[X]) 2 = X * (X - 1) := by
  have h2 : (2 : ℕ) • Ring.choose (X : ℚ[X]) 2 = (descPochhammer ℤ 2).smeval (X : ℚ[X]) := by
    simpa [Nat.factorial_two] using
      (Ring.descPochhammer_eq_factorial_smul_choose (X : ℚ[X]) 2).symm
  have hdesc : (descPochhammer ℤ 2).smeval (X : ℚ[X]) = X * (X - 1) := by
    rw [descPochhammer_succ_right, descPochhammer_succ_right, descPochhammer_zero]
    simp [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X]
  simpa [zsmul_eq_mul, nsmul_eq_mul] using h2.trans hdesc

/-- Explicit binomial basis identity `X^2 = 2 • C(X, 2) + C(X, 1)`. -/
theorem X_sq_binomial_expansion :
    (X ^ 2 : ℚ[X]) =
      (2 : ℤ) • Ring.choose (X : ℚ[X]) 2 + (1 : ℤ) • Ring.choose (X : ℚ[X]) 1 := by
  rw [Ring.choose_one_right, one_zsmul, two_smul_ringChoose_X_two]; ring

/-! ### Section 3: Non-Noetherianness, Prüfer invertibility, Skolem, and 2-generator structure -/

/-- Any rational polynomial can be cleared by a positive natural denominator. -/
theorem exists_pos_clear_denom (f : ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∃ p : ℤ[X], C (D : ℚ) * f = p.map (Int.castRingHom ℚ) := by
  classical
  let D : ℕ := ∏ i ∈ f.support, (f.coeff i).den
  have hmul : ∀ i : ℕ, ∃ z : ℤ, (D : ℚ) * f.coeff i = (z : ℚ) := fun i ↦ by
    by_cases hi : i ∈ f.support
    · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j ↦ (f.coeff j).den) hi
      refine ⟨(q : ℤ) * (f.coeff i).num, ?_⟩
      dsimp only [D]; rw [hq]; push_cast
      rw [mul_comm ((f.coeff i).den : ℚ), mul_assoc, mul_comm ((f.coeff i).den : ℚ),
        Rat.mul_den_eq_num]
    · exact ⟨0, by rw [Polynomial.notMem_support_iff.mp hi, mul_zero, Int.cast_zero]⟩
  choose z hz using hmul
  refine ⟨D, Finset.prod_pos fun i _ ↦ (f.coeff i).pos,
    ∑ i ∈ f.support, Polynomial.monomial i (z i), ?_⟩
  ext i; rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, hz i]
  have hp : (∑ j ∈ f.support, Polynomial.monomial j (z j)).coeff i =
      ∑ j ∈ f.support, (Polynomial.monomial j (z j)).coeff i := by simp
  rw [hp]; simp only [Polynomial.coeff_monomial]
  by_cases hi : i ∈ f.support
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (fun hni ↦ (hni hi).elim)]; simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]]
    have hz0 : z i = 0 := Int.cast_injective (α := ℚ)
      (by rw [← hz i, Polynomial.notMem_support_iff.mp hi, mul_zero, Int.cast_zero])
    simp [hz0]

/-- Any finite family of rational polynomials shares a positive natural denominator. -/
theorem exists_pos_clear_denom_finset {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∀ i ∈ s, ∃ p : ℤ[X], C (D : ℚ) * f i = p.map (Int.castRingHom ℚ) := by
  classical
  choose d hd p hp using fun i ↦ exists_pos_clear_denom (f i)
  refine ⟨∏ i ∈ s, d i, Finset.prod_pos fun i _ ↦ hd i, fun i hi ↦ ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d hi
  refine ⟨C (q : ℤ) * p i, ?_⟩
  rw [hq, Nat.cast_mul, map_mul, Polynomial.map_mul, Polynomial.map_C]
  simp only [Int.coe_castRingHom, Int.cast_natCast]; rw [mul_comm (C (d i : ℚ)), mul_assoc, hp i]

/-- Evaluation identity for a denominator-cleared rational polynomial. -/
theorem eval_denom_eq {D : ℕ} {f : ℚ[X]} {p : ℤ[X]}
    (h : C (D : ℚ) * f = p.map (Int.castRingHom ℚ)) (n : ℤ) :
    (D : ℚ) * f.eval (n : ℚ) = ((p.eval n : ℤ) : ℚ) := by
  have hev := congr_arg (Polynomial.eval (n : ℚ)) h
  simpa [eval_map_intCast] using hev

/-- Evaluation of an integer-valued polynomial is locally constant modulo `p ^ e`. -/
theorem intValued_modEq_of_denom {f : intValuedSubring} {D : ℕ} (hD : 0 < D)
    {fInt : ℤ[X]} (hf : C (D : ℚ) * (f : ℚ[X]) = fInt.map (Int.castRingHom ℚ))
    {p e : ℕ} (hp : p.Prime) {n c : ℤ} (hnc : (p : ℤ) ^ (e + padicValNat p D) ∣ n - c) :
    intValuedEval n f ≡ intValuedEval c f [ZMOD (p : ℤ) ^ e] := by
  have : Fact p.Prime := ⟨hp⟩
  let r := padicValNat p D
  have hD_eq : ∀ z : ℤ, (D : ℤ) * intValuedEval z f = fInt.eval z := fun z ↦
    Int.cast_injective (α := ℚ)
      (by push_cast; rw [intCast_intValuedEval]; exact eval_denom_eq hf z)
  have hmod_D : (p : ℤ) ^ (e + r) ∣ (D : ℤ) * (intValuedEval c f - intValuedEval n f) := by
    rw [mul_sub, hD_eq c, hD_eq n]
    have hcn : (p : ℤ) ^ (e + r) ∣ c - n := by simpa [neg_sub] using dvd_neg.mpr hnc
    exact hcn.trans (sub_dvd_eval_sub c n fInt)
  have hpr_dvd : p ^ r ∣ D := by
    dsimp only [r]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p D
  have hDs : (D : ℤ) = (p : ℤ) ^ r * ((D / p ^ r : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hpr_dvd).symm
  rw [hDs, add_comm e r, pow_add, mul_assoc] at hmod_D; obtain ⟨q, hq⟩ := hmod_D
  have hdvd' : (p : ℤ) ^ e ∣ ((D / p ^ r : ℕ) : ℤ) * (intValuedEval c f - intValuedEval n f) :=
    ⟨q, mul_left_cancel₀ (pow_ne_zero r (Int.natCast_ne_zero.mpr hp.ne_zero)) (by linarith)⟩
  have hnd : ¬ (p ∣ D / p ^ r) := fun ⟨u, hu⟩ ↦ by
    have hD1 : p ^ (r + 1) ∣ D := ⟨u, by rw [← Nat.mul_div_cancel' hpr_dvd, hu, pow_succ]; ring⟩
    dsimp only [r] at hD1; rw [Nat.padicValNat_def] at hD1
    exact pow_succ_multiplicity_not_dvd hD.ne' hD1
  have hcop : IsCoprime ((p : ℤ) ^ e) ((D / p ^ r : ℕ) : ℤ) := by
    exact_mod_cast ((hp.coprime_iff_not_dvd.mpr hnd).pow_left e).isCoprime
  exact Int.modEq_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left hdvd')

/-- `intValuedSubring` is not a Noetherian ring: the kernel of evaluation at `0` is not finitely
generated. -/
theorem not_isNoetherianRing_intValuedSubring : ¬ IsNoetherianRing intValuedSubring := by
  intro hN
  let M : Ideal intValuedSubring := RingHom.ker (intValuedEval 0)
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg intValuedSubring).mp hN M
  obtain ⟨D, hD, hclear⟩ := exists_pos_clear_denom_finset s (fun g ↦ (g : ℚ[X]))
  obtain ⟨p, hpD, hp⟩ := Nat.exists_infinite_primes (D + 1)
  have hpad : padicValNat p D = 0 := by
    have hnd : ¬ (p ∣ D) := fun hd ↦ Nat.not_lt_of_ge (Nat.le_of_dvd hD hd) (by omega)
    by_contra hpos
    have h1 : p ∣ p ^ padicValNat p D := by simpa using pow_dvd_pow p (Nat.pos_of_ne_zero hpos)
    have hpr : p ^ padicValNat p D ∣ D := by
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p D
    exact hnd (h1.trans hpr)
  have hle : M ≤ (Ideal.span {(p : ℤ)}).comap (intValuedEval (p : ℤ)) := by
    rw [← hs, Ideal.span_le]; intro g hg
    obtain ⟨gInt, hgInt⟩ := hclear g hg
    have hg0 : intValuedEval 0 g = 0 := show g ∈ M by rw [← hs]; exact Ideal.subset_span hg
    have hmod := intValued_modEq_of_denom hD hgInt hp (e := 1) (n := (p : ℤ)) (c := 0)
      (by simp [hpad])
    rw [hg0] at hmod
    exact Ideal.mem_span_singleton.mpr (Int.modEq_zero_iff_dvd.mp (by simpa using hmod))
  let f : intValuedSubring := ⟨Ring.choose (X : ℚ[X]) p, ringChoose_X_mem_intValuedSubring p⟩
  have hfM : f ∈ M := by
    change intValuedEval 0 f = 0; rw [intValuedEval_eq_iff]
    change (Ring.choose (X : ℚ[X]) p).eval (0 : ℚ) = 0
    rw [eval_zero_ringChoose_X]; simp [hp.ne_zero]
  have hfp : intValuedEval (p : ℤ) f = 1 := by
    rw [intValuedEval_eq_iff]; change (Ring.choose (X : ℚ[X]) p).eval ((p : ℤ) : ℚ) = 1
    rw [eval_intCast_ringChoose_X]; norm_cast
    rw [show (p : ℤ) = ((p : ℕ) : ℤ) from rfl, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  have hdvd : (p : ℤ) ∣ 1 := by simpa [hfp] using Ideal.mem_span_singleton.mp (hle hfM)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)

private theorem isUnit_of_natDegree_zero_eval {f : intValuedSubring}
    (hdeg : (f : ℚ[X]).natDegree = 0) {n : ℤ} (hu : IsUnit (intValuedEval n f)) : IsUnit f := by
  have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hev : (f : ℚ[X]) = C ((intValuedEval n f : ℤ) : ℚ) := by
    have := congr_arg (Polynomial.eval (n : ℚ)) hc
    simp only [Polynomial.eval_C] at this; rw [intCast_intValuedEval, this]; exact hc
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · rw [show f = 1 from Subtype.ext (by rw [hev, h1]; simp)]; exact isUnit_one
  · rw [show f = -1 from Subtype.ext (by rw [hev, hm1]; simp)]; exact isUnit_one.neg

/-- `intValuedSubring` is not a Bézout domain: the ideal `(2, X)` is not principal. -/
theorem not_isBezout_intValuedSubring : ¬ IsBezout intValuedSubring := by
  intro hB; let xEl : intValuedSubring := ⟨X, X_mem_intValuedSubring⟩
  obtain ⟨d, hd⟩ := IsBezout.isPrincipal_of_FG (Ideal.span ({2, xEl} : Set intValuedSubring))
    (Submodule.fg_span (Set.toFinite _))
  rw [Ideal.submodule_span_eq] at hd
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
    (show (2 : intValuedSubring) ∈ Ideal.span {d} by rw [← hd]; exact Ideal.subset_span (by simp))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
    (show xEl ∈ Ideal.span {d} by rw [← hd]; exact Ideal.subset_span (by simp))
  have hdeg : (d : ℚ[X]).natDegree = 0 := by
    have hmul : (2 : ℚ[X]) = (d : ℚ[X]) * (q : ℚ[X]) := congr_arg Subtype.val hq
    have := congr_arg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_mul (fun h ↦ by simp [h] at hmul) (fun h ↦ by simp [h] at hmul),
      Polynomial.natDegree_ofNat 2] at this; omega
  have hdu : IsUnit d := isUnit_of_natDegree_zero_eval hdeg (n := 1)
    (isUnit_of_dvd_one ⟨intValuedEval 1 r, by
      have := congr_arg (intValuedEval 1) hr
      have hx1 : intValuedEval 1 xEl = 1 := by rw [intValuedEval_eq_iff]; simp [xEl]
      rw [map_mul, hx1] at this; exact this⟩)
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (show (1 : intValuedSubring) ∈
    Ideal.span ({2, xEl} : Set intValuedSubring) by
      rw [hd, Ideal.span_singleton_eq_top.mpr hdu]; trivial)
  have hev0 := congr_arg (intValuedEval 0) hab
  have hx0 : intValuedEval 0 xEl = 0 := by rw [intValuedEval_eq_iff]; simp [xEl]
  simp only [map_add, map_mul, map_ofNat, map_one, hx0, mul_zero, add_zero] at hev0; omega

/-- `intValuedSubring` is not a unique factorization domain: `2` is irreducible yet not prime. -/
theorem not_uniqueFactorizationMonoid_intValuedSubring :
    ¬ UniqueFactorizationMonoid intValuedSubring := by
  intro hUFD
  have hirr2 : Irreducible (2 : intValuedSubring) := by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have h2 := Int.isUnit_iff.mp (hu.map (intValuedEval 0))
      rw [map_ofNat] at h2; omega
    · have hmul : (2 : ℚ[X]) = (a : ℚ[X]) * (b : ℚ[X]) := congr_arg Subtype.val hab
      have hdsum := congr_arg Polynomial.natDegree hmul
      rw [Polynomial.natDegree_mul (fun h ↦ by simp [h] at hmul) (fun h ↦ by simp [h] at hmul),
        Polynomial.natDegree_ofNat 2] at hdsum
      have h2eq : (2 : ℤ) = intValuedEval 0 a * intValuedEval 0 b := by
        simpa [map_ofNat] using congr_arg (intValuedEval 0) hab
      rcases Int.prime_two.irreducible.isUnit_or_isUnit h2eq with hua | hub
      · exact Or.inl (isUnit_of_natDegree_zero_eval (by omega) hua)
      · exact Or.inr (isUnit_of_natDegree_zero_eval (by omega) hub)
  let xEl : intValuedSubring := ⟨X, X_mem_intValuedSubring⟩
  have hdvd : (2 : intValuedSubring) ∣ xEl * (xEl - 1) := by
    refine ⟨⟨Ring.choose (X : ℚ[X]) 2, ringChoose_X_mem_intValuedSubring 2⟩, Subtype.ext ?_⟩
    have h2 : (2 : ℚ[X]) * Ring.choose (X : ℚ[X]) 2 = X * (X - 1) := by
      simpa [zsmul_eq_mul] using two_smul_ringChoose_X_two
    change (X : ℚ[X]) * (X - 1) = (2 : ℚ[X]) * Ring.choose (X : ℚ[X]) 2
    exact h2.symm
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr2).dvd_or_dvd hdvd with
    ⟨q, hq⟩ | ⟨q, hq⟩
  · have := congr_arg (intValuedEval 1) hq
    have hx1 : intValuedEval 1 xEl = 1 := by rw [intValuedEval_eq_iff]; simp [xEl]
    simp only [map_mul, map_ofNat, hx1] at this; omega
  · have := congr_arg (intValuedEval 0) hq
    have hx0 : intValuedEval 0 xEl = 0 := by rw [intValuedEval_eq_iff]; simp [xEl]
    simp only [map_sub, map_mul, map_ofNat, map_one, hx0, zero_sub] at this; omega

/-- `RatFunc ℚ` is a field of fractions of `intValuedSubring`. -/
theorem isFractionRing_intValuedSubring : IsFractionRing intValuedSubring (RatFunc ℚ) := by
  have hinj : Function.Injective (algebraMap intValuedSubring (RatFunc ℚ)) :=
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp Subtype.val_injective
  refine ⟨fun y ↦ IsUnit.mk0 _ ((map_ne_zero_iff (algebraMap ℚ[X] (RatFunc ℚ))
    (IsFractionRing.injective ℚ[X]
      (RatFunc ℚ))).mpr fun h0 ↦ nonZeroDivisors.ne_zero y.2 (Subtype.ext h0)),
    fun x ↦ ?_, fun {x y} hxy ↦ ⟨1, by simp [hinj hxy]⟩⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors ℚ[X]) x
  obtain ⟨D, hD, hclear⟩ := exists_pos_clear_denom_finset ({0, 1} : Finset (Fin 2))
    (fun i ↦ if i = 0 then a else b.1)
  obtain ⟨pa, hpa⟩ := hclear 0 (by simp); obtain ⟨pb, hpb⟩ := hclear 1 (by simp)
  simp only [↓reduceIte, one_ne_zero] at hpa hpb
  have hDb_ne : (ofIntPoly pb : intValuedSubring) ≠ 0 := fun h0 ↦
    mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hD.ne'))
      (nonZeroDivisors.ne_zero b.2) (hpb.trans (congr_arg Subtype.val h0))
  refine ⟨⟨ofIntPoly pa, ⟨ofIntPoly pb, mem_nonZeroDivisors_of_ne_zero hDb_ne⟩⟩, ?_⟩
  change x * algebraMap ℚ[X] (RatFunc ℚ) (pb.map (Int.castRingHom ℚ)) =
    algebraMap ℚ[X] (RatFunc ℚ) (pa.map (Int.castRingHom ℚ))
  rw [← hpb, ← hpa, map_mul, map_mul, mul_left_comm, hab]

end PaperLib.NumberTheory.Polynomial
