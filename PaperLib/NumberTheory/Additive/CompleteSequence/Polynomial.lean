module

public import PaperLib.NumberTheory.Additive.CompleteSequence.Basic
public import PaperLib.RingTheory.Polynomial.IntValued
public import Mathlib.Algebra.GCDMonoid.Finset

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Integer-Valued Polynomial Sequences and Graham's Criterion

Given an integer-valued polynomial `f : Polynomial.intValued ℤ ℚ`, this module studies the
integer evaluation sequence `z ↦ f(z)`, its binomial-basis content
`PaperLib.Polynomial.intValuedGcd f`, its modular periodicity and finite prefix residue-covering
properties, polynomial asymptotic growth and discrete binomial telescoping sums, and **Graham's
Completeness Theorem (1964)** characterizing when `(f(j₀ + k))_{k ≥ 0}` forms a complete sequence
of natural numbers.

## Main declarations

- `PaperLib.Polynomial.evalInt`, `PaperLib.Polynomial.evalInt_def`,
  `PaperLib.Polynomial.ratCast_evalInt`: integer evaluation `z ↦ f(z) ∈ ℤ` of an integer-valued
  polynomial `f : intValued ℤ ℚ`, together with ring-homomorphism preservation lemmas
  (`evalInt_zero`, `evalInt_one`, `evalInt_add`, `evalInt_sub`, `evalInt_mul`, `evalInt_neg`,
  `evalInt_zsmul`, `evalInt_natCast`).
- `PaperLib.Polynomial.compXAddInt`, `PaperLib.Polynomial.compXAddInt_def`,
  `PaperLib.Polynomial.coe_compXAddInt`, `PaperLib.Polynomial.evalInt_compXAddInt`: variable
  translation `f(X + a)` on `intValued ℤ ℚ`.
- `PaperLib.Polynomial.intValuedGcd`, `PaperLib.Polynomial.intValuedGcd_def`,
  `PaperLib.Polynomial.dvd_intValuedGcd_iff`, `PaperLib.Polynomial.intValuedGcd_eq_zero_iff`,
  `PaperLib.Polynomial.intValuedGcd_eq_one_iff`, `PaperLib.Polynomial.intValuedGcd_compXAddInt`:
  greatest common divisor of integer values of `f` defined via its Pólya binomial-basis
  coordinates.
- `PaperLib.Polynomial.exists_pos_mul_evalInt_eq_eval`,
  `PaperLib.Polynomial.exists_pos_period_evalInt_modEq`,
  `PaperLib.Polynomial.dvd_intValuedGcd_iff_forall_ge`,
  `PaperLib.Polynomial.exists_finset_mod_eq_of_intValuedGcd_eq_one`: denominator clearing, modular
  periodicity, tail-gcd invariance, and finite prefix subset-sum covering modulo `G`.
- `PaperLib.Polynomial.exists_int_forall_ge_le_eval`,
  `PaperLib.Polynomial.exists_int_forall_ge_eval_pos`,
  `PaperLib.Polynomial.natDegree_comp_X_add_C_sub`,
  `PaperLib.Polynomial.leadingCoeff_comp_X_add_C_sub`,
  `PaperLib.Polynomial.natDegree_two_mul_comp_sub_comp`,
  `PaperLib.Polynomial.leadingCoeff_two_mul_comp_sub_comp`,
  `PaperLib.Polynomial.tendsto_evalInt_atTop`,
  `PaperLib.Polynomial.exists_nat_strictMonoOn_evalInt`: asymptotic growth, shift-difference
  degree/leading-coefficient formulas, and eventual strict monotonicity.
- `PaperLib.Polynomial.discreteIndefSum`, `PaperLib.Polynomial.discreteIndefSum_def`,
  `PaperLib.Polynomial.eval_zero_discreteIndefSum`,
  `PaperLib.Polynomial.stepFwdDiff_one_discreteIndefSum`,
  `PaperLib.Polynomial.sum_range_eval_eq_eval_discreteIndefSum`,
  `PaperLib.Polynomial.natDegree_discreteIndefSum`,
  `PaperLib.Polynomial.leadingCoeff_discreteIndefSum`: discrete indefinite sum in Pólya's binomial
  basis.
- `PaperLib.Polynomial.polyNatSeq`, `PaperLib.Polynomial.polyNatSeq_def`,
  `PaperLib.Polynomial.polyNatSeq_apply`, `PaperLib.Polynomial.IsDistinctValueCompleteFrom`,
  `PaperLib.Polynomial.isDistinctValueCompleteFrom_def`,
  `PaperLib.Polynomial.isDistinctValueCompleteFrom_iff_exists`,
  `PaperLib.Polynomial.isCompleteSeq_polyNatSeq_iff`,
  `PaperLib.Polynomial.isDistinctValueCompleteFrom_iff`: Graham's completeness criteria for
  index-based and distinct-value polynomial subset sums.
- `PaperLib.Polynomial.shiftedMonomialIntValued`, `PaperLib.Polynomial.shiftedBinomialIntValued`,
  `PaperLib.Polynomial.oblongIntValued`,
  `PaperLib.Polynomial.isCompleteSeq_polyNatSeq_shiftedMonomialIntValued`,
  `PaperLib.Polynomial.isDistinctValueCompleteFrom_shiftedMonomialIntValued`,
  `PaperLib.Polynomial.isCompleteSeq_polyNatSeq_shiftedBinomialIntValued`,
  `PaperLib.Polynomial.isDistinctValueCompleteFrom_shiftedBinomialIntValued`,
  `PaperLib.Polynomial.not_isCompleteSeq_polyNatSeq_oblongIntValued`: canonical positive families
  and hypothesis-sharpness counterexample.

## References

- R. L. Graham, *Complete sequences of polynomial values*, Duke Math. J. **31** (1964), no. 2,
  `doi:10.1215/s0012-7094-64-03126-6`.
- J. L. Brown, *Note on Complete Sequences of Integers*, Amer. Math. Monthly **68** (1961),
  no. 6, 557, `doi:10.2307/2311150`.
- J. Folkman, *On the Representation of Integers as Sums of Distinct Terms from a Fixed
  Sequence*, Canad. J. Math. **18** (1966), 643–655, `doi:10.4153/cjm-1966-065-2`.
- H. Halberstam and K. F. Roth, *Sequences*, Springer, 1983, ISBN `978-0-387-90801-4`,
  `doi:10.1007/978-1-4613-8227-0`.
- M. B. Nathanson, *Additive Number Theory*, Springer, 1996, ISBN `9781441928481`,
  `doi:10.1007/978-1-4757-3845-2`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

attribute [local instance] TauCeti.moduleNNRat
attribute [local instance] BinomialRing.toHasUniqueDiv

/-! ### 1. Integer Evaluation, Translation, and Binomial Content -/

/-- Integer evaluation `f(z) ∈ ℤ` of an integer-valued polynomial `f : intValued ℤ ℚ` at `z : ℤ`. -/
@[expose] noncomputable def evalInt (f : intValued ℤ ℚ) (z : ℤ) : ℤ :=
  intValuedEvalAlgHom Int.cast_injective z f

/-- Definitional unfolding of `PaperLib.Polynomial.evalInt`. -/
theorem evalInt_def (f : intValued ℤ ℚ) (z : ℤ) :
    evalInt f z = intValuedEvalAlgHom Int.cast_injective z f := rfl

/-- Casting `evalInt f z` to `ℚ` recovers polynomial evaluation `(f : ℚ[X]).eval (z : ℚ)`. -/
@[simp, grind =] theorem ratCast_evalInt (f : intValued ℤ ℚ) (z : ℤ) :
    (evalInt f z : ℚ) = (f : ℚ[X]).eval (z : ℚ) := by
  simpa only [evalInt_def, eq_intCast] using
    algebraMap_intValuedEvalAlgHom Int.cast_injective z f

@[simp] theorem evalInt_zero (z : ℤ) : evalInt 0 z = 0 :=
  map_zero (intValuedEvalAlgHom Int.cast_injective z)

@[simp] theorem evalInt_one (z : ℤ) : evalInt 1 z = 1 :=
  map_one (intValuedEvalAlgHom Int.cast_injective z)

@[simp] theorem evalInt_add (f g : intValued ℤ ℚ) (z : ℤ) :
    evalInt (f + g) z = evalInt f z + evalInt g z :=
  map_add (intValuedEvalAlgHom Int.cast_injective z) f g

@[simp] theorem evalInt_sub (f g : intValued ℤ ℚ) (z : ℤ) :
    evalInt (f - g) z = evalInt f z - evalInt g z :=
  map_sub (intValuedEvalAlgHom Int.cast_injective z) f g

@[simp] theorem evalInt_mul (f g : intValued ℤ ℚ) (z : ℤ) :
    evalInt (f * g) z = evalInt f z * evalInt g z :=
  map_mul (intValuedEvalAlgHom Int.cast_injective z) f g

@[simp] theorem evalInt_neg (f : intValued ℤ ℚ) (z : ℤ) :
    evalInt (-f) z = -evalInt f z :=
  map_neg (intValuedEvalAlgHom Int.cast_injective z) f

/-- Evaluating `c • f` at `z : ℤ` multiplies `evalInt f z` by `c`. -/
theorem evalInt_zsmul (c : ℤ) (f : intValued ℤ ℚ) (z : ℤ) :
    evalInt (c • f) z = c * evalInt f z := by
  rw [evalInt_def, map_zsmul, zsmul_eq_mul, Int.cast_id, ← evalInt_def]

@[simp] theorem evalInt_natCast (n : ℕ) (z : ℤ) : evalInt (n : intValued ℤ ℚ) z = n :=
  map_natCast (intValuedEvalAlgHom Int.cast_injective z) n

/-- Translating the indeterminate of `f : intValued ℤ ℚ` by an integer shift `a : ℤ`. -/
@[expose] noncomputable def compXAddInt (f : intValued ℤ ℚ) (a : ℤ) : intValued ℤ ℚ :=
  ⟨(f : ℚ[X]).comp (X + C (a : ℚ)), comp_X_add_C_algebraMap_mem_intValued f.2 a⟩

/-- Definitional unfolding of `PaperLib.Polynomial.compXAddInt`. -/
theorem compXAddInt_def (f : intValued ℤ ℚ) (a : ℤ) :
    compXAddInt f a =
      ⟨(f : ℚ[X]).comp (X + C (a : ℚ)), comp_X_add_C_algebraMap_mem_intValued f.2 a⟩ := rfl

@[simp] theorem coe_compXAddInt (f : intValued ℤ ℚ) (a : ℤ) :
    ((compXAddInt f a : intValued ℤ ℚ) : ℚ[X]) = (f : ℚ[X]).comp (X + C (a : ℚ)) := rfl

@[simp, grind =] theorem evalInt_compXAddInt (f : intValued ℤ ℚ) (a z : ℤ) :
    evalInt (compXAddInt f a) z = evalInt f (z + a) := by
  apply Int.cast_injective (α := ℚ)
  rw [ratCast_evalInt, coe_compXAddInt, eval_comp, eval_add, eval_X, eval_C, ← Int.cast_add,
    ratCast_evalInt]

/-- The greatest common divisor of all integer values of `f : intValued ℤ ℚ`, defined as the `ℕ`-gcd
of the absolute values of its nonzero coordinates in Pólya's binomial `ℤ`-basis
`intValuedIntBasis ℚ`. -/
@[expose] noncomputable def intValuedGcd (f : intValued ℤ ℚ) : ℕ :=
  ((intValuedIntBasis ℚ).repr f).support.gcd (fun k ↦ ((intValuedIntBasis ℚ).repr f k).natAbs)

/-- Definitional unfolding of `PaperLib.Polynomial.intValuedGcd`. -/
theorem intValuedGcd_def (f : intValued ℤ ℚ) :
    intValuedGcd f = ((intValuedIntBasis ℚ).repr f).support.gcd
      (fun k ↦ ((intValuedIntBasis ℚ).repr f k).natAbs) := rfl

private lemma evalInt_eq_sum_repr (f : intValued ℤ ℚ) (z : ℤ) :
    evalInt f z = ∑ k ∈ ((intValuedIntBasis ℚ).repr f).support,
      (intValuedIntBasis ℚ).repr f k * Ring.choose z k := by
  conv_lhs => rw [← (intValuedIntBasis ℚ).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, evalInt_def,
    map_sum (intValuedEvalAlgHom Int.cast_injective z)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← evalInt_def, evalInt_zsmul]
  congr 1
  apply Int.cast_injective (α := ℚ)
  rw [ratCast_evalInt, coe_intValuedIntBasis_apply, eval_intCast_ringChoose_X]

private lemma intValuedIntBasis_repr_apply_eq_sum_evalInt (f : intValued ℤ ℚ) (k : ℕ) :
    (intValuedIntBasis ℚ).repr f k = ∑ j ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * evalInt f (j : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  rw [intCast_intValuedIntBasis_repr_apply, eval_zero_iterate_stepFwdDiff_one, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Int.cast_natCast j, ← ratCast_evalInt, zsmul_eq_mul]
  push_cast; ring

/-- A natural number `d` divides `intValuedGcd f` (in `ℤ`, equivalently in `ℕ`) if and only if
`(d : ℤ)` divides `evalInt f z` for every integer `z : ℤ`. -/
theorem dvd_intValuedGcd_iff (f : intValued ℤ ℚ) (d : ℕ) :
    (d : ℤ) ∣ (intValuedGcd f : ℤ) ↔ ∀ z : ℤ, (d : ℤ) ∣ evalInt f z := by
  rw [Int.ofNat_dvd, intValuedGcd_def, Finset.dvd_gcd_iff]
  refine ⟨fun hd z ↦ ?_, fun hd k _ ↦ ?_⟩
  · rw [evalInt_eq_sum_repr]
    exact Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_left (Int.ofNat_dvd_left.mpr (hd k hk)) _
  · rw [← Int.ofNat_dvd_left, intValuedIntBasis_repr_apply_eq_sum_evalInt]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hd (j : ℤ)) _

@[simp] theorem intValuedGcd_eq_zero_iff (f : intValued ℤ ℚ) : intValuedGcd f = 0 ↔ f = 0 := by
  rw [intValuedGcd_def, Finset.gcd_eq_zero_iff]
  refine ⟨fun h ↦ (intValuedIntBasis ℚ).repr.injective ?_, by rintro rfl; simp⟩
  rw [map_zero]; ext k
  by_contra hk
  exact hk (Int.natAbs_eq_zero.mp (h k (Finsupp.mem_support_iff.mpr hk)))

/-- `intValuedGcd f = 1` iff no rational prime `p` divides `evalInt f z` for all `z : ℤ`. -/
theorem intValuedGcd_eq_one_iff (f : intValued ℤ ℚ) :
    intValuedGcd f = 1 ↔ ∀ p : ℕ, p.Prime → ∃ z : ℤ, ¬ (p : ℤ) ∣ evalInt f z := by
  constructor
  · intro h1 p hp
    by_contra! hall
    have hdvd := (dvd_intValuedGcd_iff f p).mpr hall
    rw [h1] at hdvd
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hdvd)
  · intro hno
    by_contra hne1
    by_cases h0 : intValuedGcd f = 0
    · obtain ⟨z, hz⟩ := hno 2 Nat.prime_two
      exact hz (by simp [(intValuedGcd_eq_zero_iff f).mp h0])
    · obtain ⟨z, hz⟩ := hno (intValuedGcd f).minFac (Nat.minFac_prime hne1)
      exact hz ((dvd_intValuedGcd_iff f _).mp (Int.ofNat_dvd.mpr (Nat.minFac_dvd _)) z)

@[simp] theorem intValuedGcd_compXAddInt (f : intValued ℤ ℚ) (a : ℤ) :
    intValuedGcd (compXAddInt f a) = intValuedGcd f := by
  apply Nat.dvd_antisymm <;> rw [← Int.ofNat_dvd, dvd_intValuedGcd_iff] <;> intro z
  · simpa only [evalInt_compXAddInt, sub_add_cancel] using
      (dvd_intValuedGcd_iff (compXAddInt f a) (intValuedGcd (compXAddInt f a))).mp dvd_rfl (z - a)
  · rw [evalInt_compXAddInt]
    exact (dvd_intValuedGcd_iff f (intValuedGcd f)).mp dvd_rfl (z + a)

/-- Clearing denominators of an integer-valued polynomial: there exist `D > 0` and `Q : ℤ[X]` such
that `D * evalInt f z = Q.eval z` for every `z : ℤ`. -/
theorem exists_pos_mul_evalInt_eq_eval (f : intValued ℤ ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ Q : ℤ[X], ∀ z : ℤ, (D : ℤ) * evalInt f z = Q.eval z := by
  let n := (f : ℚ[X]).natDegree
  refine ⟨n.factorial, Nat.factorial_pos n, ∑ k ∈ Finset.range (n + 1),
    C ((intValuedIntBasis ℚ).repr f k * ((n.factorial / k.factorial : ℕ) : ℤ)) *
      descPochhammer ℤ k, ?_⟩
  have hmap : (∑ k ∈ Finset.range (n + 1),
      C ((intValuedIntBasis ℚ).repr f k * ((n.factorial / k.factorial : ℕ) : ℤ)) *
        descPochhammer ℤ k).map (Int.castRingHom ℚ) = (n.factorial : ℚ) • (f : ℚ[X]) := by
    conv_rhs => rw [eq_sum_range_natDegree_ringChoose_X ℚ (f : ℚ[X])]
    rw [_root_.Polynomial.map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hdvd := Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hfacQ : (n.factorial : ℚ) = ((n.factorial / k.factorial : ℕ) : ℚ) * (k.factorial : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    rw [← intCast_intValuedIntBasis_repr_apply, _root_.Polynomial.map_mul,
      _root_.Polynomial.map_C, eq_intCast, descPochhammer_map, smul_comm (n.factorial : ℚ), hfacQ,
      mul_smul, TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer ℚ k, smul_smul,
      smul_eq_C_mul, Int.cast_mul, Int.cast_natCast, mul_comm]
  intro z
  apply Int.cast_injective (α := ℚ)
  have heval := congrArg (fun p : ℚ[X] ↦ p.eval (z : ℚ)) hmap
  rw [eval_map, ← eq_intCast (Int.castRingHom ℚ) z, eval₂_at_apply, eq_intCast, eval_smul,
    smul_eq_mul, eq_intCast (Int.castRingHom ℚ) z, ← ratCast_evalInt] at heval
  simpa only [Int.cast_mul, Int.cast_natCast] using heval.symm

private lemma int_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : (∑ i ∈ s, f i) ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma int_eval_modEq {Q : ℤ[X]} {m a b : ℤ} (h : a ≡ b [ZMOD m]) :
    Q.eval a ≡ Q.eval b [ZMOD m] := by
  induction Q using _root_.Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial k c => simpa only [eval_monomial] using (Int.ModEq.refl c).mul (h.pow k)

/-- Modular periodicity of integer-valued polynomials: for every `m > 0`, `z ↦ evalInt f z` is
periodic modulo `m` with some positive integer period `P > 0`. -/
theorem exists_pos_period_evalInt_modEq (f : intValued ℤ ℚ) {m : ℕ} (hm : 0 < m) :
    ∃ P : ℕ, 0 < P ∧ ∀ z t : ℤ, evalInt f (z + t * (P : ℤ)) ≡ evalInt f z [ZMOD (m : ℤ)] := by
  obtain ⟨D, hD, Q, hQ⟩ := exists_pos_mul_evalInt_eq_eval f
  refine ⟨m * D, Nat.mul_pos hm hD, fun z t ↦ ?_⟩
  have hQmod : Q.eval (z + t * ((m * D : ℕ) : ℤ)) ≡ Q.eval z [ZMOD ((m * D : ℕ) : ℤ)] :=
    int_eval_modEq (Int.modEq_iff_dvd.mpr ⟨-t, by ring⟩)
  rw [← hQ, ← hQ, Int.modEq_iff_dvd] at hQmod
  obtain ⟨k, hk⟩ := hQmod
  refine Int.modEq_iff_dvd.mpr ⟨k, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hD.ne') ?_⟩
  calc
    (D : ℤ) * (evalInt f z - evalInt f (z + t * ((m * D : ℕ) : ℤ)))
      = ((m * D : ℕ) : ℤ) * k := by linarith
    _ = (D : ℤ) * ((m : ℤ) * k) := by push_cast; ring

/-- Tail-gcd invariance: `(d : ℤ)` divides `intValuedGcd f` if and only if it divides `evalInt f j`
for all natural indices `j ≥ j₀`. -/
theorem dvd_intValuedGcd_iff_forall_ge (f : intValued ℤ ℚ) (j₀ d : ℕ) :
    (d : ℤ) ∣ (intValuedGcd f : ℤ) ↔ ∀ j : ℕ, j₀ ≤ j → (d : ℤ) ∣ evalInt f j := by
  refine ⟨fun hd j _ ↦ (dvd_intValuedGcd_iff f d).mp hd (j : ℤ), fun htail ↦ ?_⟩
  rw [← intValuedGcd_compXAddInt f (j₀ : ℤ), intValuedGcd_def, Int.ofNat_dvd, Finset.dvd_gcd_iff]
  intro k _
  rw [← Int.ofNat_dvd_left, intValuedIntBasis_repr_apply_eq_sum_evalInt]
  refine Finset.dvd_sum fun m _ ↦ dvd_mul_of_dvd_right ?_ _
  rw [evalInt_compXAddInt, ← Nat.cast_add]
  exact htail (m + j₀) (Nat.le_add_left j₀ m)

/-- Finite prefix residue covering: if `intValuedGcd f = 1` and `G > 0`, then there exists an upper
bound `M₀ ≥ j₀` such that every residue class modulo `G` is achieved as `∑ i ∈ F, evalInt f i` for
some finite subset `F` supported in `[j₀, M₀)`. -/
theorem exists_finset_mod_eq_of_intValuedGcd_eq_one {f : intValued ℤ ℚ}
    (hgcd : intValuedGcd f = 1) (j₀ : ℕ) {G : ℕ} (hG : 0 < G) :
    ∃ M₀ : ℕ, j₀ ≤ M₀ ∧ ∀ r : ℤ, ∃ F : Finset ℕ,
      (∀ i ∈ F, j₀ ≤ i ∧ i < M₀) ∧ (∑ i ∈ F, evalInt f i) ≡ r [ZMOD (G : ℤ)] := by
  classical
  obtain ⟨P, hP, hper⟩ := exists_pos_period_evalInt_modEq f hG
  let M₀ : ℕ := j₀ + G * P
  refine ⟨M₀, Nat.le_add_right j₀ _, ?_⟩
  let v : Fin P → ℤ := fun b ↦ evalInt f ((j₀ + b.val : ℕ) : ℤ)
  have hrealize : ∀ k : Fin P → ℤ, ∃ F : Finset ℕ,
      (∀ i ∈ F, j₀ ≤ i ∧ i < M₀) ∧
        (∑ i ∈ F, evalInt f i) ≡ ∑ b : Fin P, k b * v b [ZMOD (G : ℤ)] := by
    intro k
    have hGZ : (0 : ℤ) < (G : ℤ) := Nat.cast_pos.mpr hG
    let c : Fin P → ℕ := fun b ↦ (k b % (G : ℤ)).toNat
    have hc_lt : ∀ b, c b < G := fun b ↦
      (Int.toNat_lt (Int.emod_nonneg _ hGZ.ne')).mpr (Int.emod_lt_of_pos _ hGZ)
    have hc_mod : ∀ b, (c b : ℤ) ≡ k b [ZMOD (G : ℤ)] := fun b ↦ by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hGZ.ne')]; exact Int.mod_modEq (k b) (G : ℤ)
    let block : Fin P → Finset ℕ := fun b ↦ (Finset.range (c b)).image (j₀ + b.val + · * P)
    have hdisj : ((Finset.univ : Finset (Fin P)) : Set (Fin P)).PairwiseDisjoint block := by
      intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨s₂, _, hxeq⟩ := Finset.mem_image.mp hx₂
      refine hne (Fin.ext ?_)
      have h1 : (b₁.val + s₁ * P) % P = b₁.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b₁.isLt]
      have h2 : (b₂.val + s₂ * P) % P = b₂.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b₂.isLt]
      rw [← h1, show b₁.val + s₁ * P = b₂.val + s₂ * P by omega, h2]
    refine ⟨Finset.univ.biUnion block, fun i hi ↦ ?_, ?_⟩
    · obtain ⟨b, _, hib⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hib
      have hsp := Nat.mul_le_mul_right P ((Finset.mem_range.mp hs).trans (hc_lt b))
      exact ⟨by omega, by change j₀ + b.val + s * P < j₀ + G * P; have := b.isLt; nlinarith⟩
    · rw [Finset.sum_biUnion hdisj]
      refine int_modEq_sum _ fun b _ ↦ ?_
      rw [Finset.sum_image fun s₁ _ s₂ _ heq ↦ Nat.eq_of_mul_eq_mul_right hP (by omega)]
      have h1 : (∑ s ∈ Finset.range (c b), evalInt f ((j₀ + b.val + s * P : ℕ) : ℤ)) ≡
          ∑ _s ∈ Finset.range (c b), v b [ZMOD (G : ℤ)] :=
        int_modEq_sum _ fun s _ ↦ by
          simpa only [v, Nat.cast_add, Nat.cast_mul] using hper ((j₀ + b.val : ℕ) : ℤ) (s : ℤ)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      exact h1.trans ((hc_mod b).mul_right (v b))
  let B : Set ℤ := {x | ∃ (q : ℤ) (k : Fin P → ℤ), x = q * (G : ℤ) + ∑ b, k b * v b}
  have hB_sub : ∀ {x y}, x ∈ B → y ∈ B → x - y ∈ B := by
    rintro x y ⟨q₁, k₁, rfl⟩ ⟨q₂, k₂, rfl⟩
    refine ⟨q₁ - q₂, fun b ↦ k₁ b - k₂ b, ?_⟩
    simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  have hB_mul : ∀ (m : ℤ) {x}, x ∈ B → m * x ∈ B := by
    rintro m x ⟨q, k, rfl⟩
    refine ⟨m * q, fun b ↦ m * k b, ?_⟩
    rw [mul_add, ← mul_assoc, Finset.mul_sum]
    exact congrArg ((m * q * (G : ℤ)) + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have heval_mem : ∀ z : ℤ, evalInt f z ∈ B := fun z ↦ by
    have hPZ : (0 : ℤ) < (P : ℤ) := Nat.cast_pos.mpr hP
    let rem := (z - (j₀ : ℤ)) % (P : ℤ)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg _ hPZ.ne'
    let b₀ : Fin P := ⟨rem.toNat, (Int.toNat_lt hrem0).mpr (Int.emod_lt_of_pos _ hPZ)⟩
    have hz : z = ((j₀ + b₀.val : ℕ) : ℤ) + ((z - (j₀ : ℤ)) / (P : ℤ)) * (P : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv (z - (j₀ : ℤ)) (P : ℤ)
      push_cast; rw [Int.toNat_of_nonneg hrem0]; linarith
    have hper_b := hper ((j₀ + b₀.val : ℕ) : ℤ) ((z - (j₀ : ℤ)) / (P : ℤ))
    rw [← hz] at hper_b
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hper_b.symm
    refine ⟨q, fun b ↦ if b = b₀ then 1 else 0, ?_⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ B := ⟨G, hG, 1, 0, by simp⟩
  let d : ℕ := Nat.find hex
  have hd_spec : 0 < d ∧ (d : ℤ) ∈ B := Nat.find_spec hex
  have hd_dvd_B : ∀ x ∈ B, (d : ℤ) ∣ x := fun x hx ↦ by
    have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd_spec.1
    let rem := x % (d : ℤ)
    have hrem_mem : rem ∈ B := by
      have hdiv := Int.emod_add_mul_ediv x (d : ℤ)
      rw [show rem = x - (x / (d : ℤ)) * (d : ℤ) by linarith]
      exact hB_sub hx (hB_mul _ hd_spec.2)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg x hdZ.ne'
    by_cases hr0 : rem = 0
    · exact Int.dvd_of_emod_eq_zero hr0
    · refine False.elim (Nat.find_min hex ((Int.toNat_lt hrem0).mpr (Int.emod_lt_of_pos x hdZ))
        ⟨Int.pos_iff_toNat_pos.mp (lt_of_le_of_ne hrem0 (Ne.symm hr0)), ?_⟩)
      rwa [Int.toNat_of_nonneg hrem0]
  have hd_dvd_gcd : (d : ℤ) ∣ (intValuedGcd f : ℤ) :=
    (dvd_intValuedGcd_iff f d).mpr fun z ↦ hd_dvd_B (evalInt f z) (heval_mem z)
  rw [hgcd] at hd_dvd_gcd
  have hd1 : d = 1 := Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd_dvd_gcd)
  intro r
  obtain ⟨q, k, hr⟩ := hB_mul r (by simpa only [hd1, Nat.cast_one] using hd_spec.2)
  rw [mul_one] at hr
  obtain ⟨F, hF_bounds, hF_mod⟩ := hrealize k
  exact ⟨F, hF_bounds, hF_mod.trans (Int.modEq_iff_dvd.mpr ⟨q, by linarith⟩)⟩

/-! ### 2. Polynomial Asymptotic Growth, Shift Differences, and Binomial Telescoping -/

private lemma exists_int_ge_rat (q : ℚ) : ∃ N : ℤ, q ≤ (N : ℚ) := by
  let m : ℤ := q.num.natAbs
  refine ⟨m, ?_⟩
  have hden : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have h1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast Nat.succ_le_of_lt q.den_pos
  have hnum : (q.num : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show q.num ≤ m by omega)
  have h0 : (0 : ℚ) ≤ (m : ℚ) := by positivity
  rw [(Rat.num_div_den q).symm, div_le_iff₀ hden]
  nlinarith

/-- Any nonconstant rational polynomial with positive leading coefficient eventually exceeds any
prescribed rational bound `B` on integer inputs. -/
theorem exists_int_forall_ge_le_eval {p : ℚ[X]} (hd : 1 ≤ p.natDegree)
    (hlc : 0 < p.leadingCoeff) (B : ℚ) :
    ∃ N : ℤ, ∀ z : ℤ, N ≤ z → B ≤ p.eval (z : ℚ) := by
  let S : ℚ := ∑ i ∈ Finset.range p.natDegree, |p.coeff i|
  obtain ⟨N₀, hN₀⟩ := exists_int_ge_rat ((S + max B 0 + 1) / p.leadingCoeff)
  refine ⟨max 1 N₀, fun z hz ↦ ?_⟩
  have hz1 : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (le_max_left 1 N₀).trans hz
  have hzN : (N₀ : ℚ) ≤ (z : ℚ) := by exact_mod_cast (le_max_right 1 N₀).trans hz
  have hcx : S + max B 0 + 1 ≤ p.leadingCoeff * (z : ℚ) := by
    linarith [(div_le_iff₀ hlc).mp (hN₀.trans hzN)]
  rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree]
  have hpow1 : (1 : ℚ) ≤ (z : ℚ) ^ (p.natDegree - 1) := one_le_pow₀ hz1
  have htail : -(S * (z : ℚ) ^ (p.natDegree - 1)) ≤
      ∑ i ∈ Finset.range p.natDegree, p.coeff i * (z : ℚ) ^ i := by
    have hsum : ∑ i ∈ Finset.range p.natDegree, -(|p.coeff i| * (z : ℚ) ^ (p.natDegree - 1)) ≤
        ∑ i ∈ Finset.range p.natDegree, p.coeff i * (z : ℚ) ^ i :=
      Finset.sum_le_sum fun i hi ↦ by
        have hpow_le := pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
        have hpow0 : (0 : ℚ) ≤ (z : ℚ) ^ i := by positivity
        nlinarith [neg_abs_le (p.coeff i), abs_nonneg (p.coeff i)]
    rwa [Finset.sum_neg_distrib, ← Finset.sum_mul] at hsum
  have hxn : (z : ℚ) ^ p.natDegree = (z : ℚ) * (z : ℚ) ^ (p.natDegree - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  rw [hxn]
  have hB : B ≤ max B 0 := le_max_left B 0
  have hB0 : 0 ≤ max B 0 + 1 := by positivity
  nlinarith

/-- Any rational polynomial with positive leading coefficient is strictly positive on all
sufficiently large integer inputs. -/
theorem exists_int_forall_ge_eval_pos {p : ℚ[X]} (hlc : 0 < p.leadingCoeff) :
    ∃ N : ℤ, ∀ z : ℤ, N ≤ z → 0 < p.eval (z : ℚ) := by
  by_cases hd : 1 ≤ p.natDegree
  · obtain ⟨N, hN⟩ := exists_int_forall_ge_le_eval hd hlc 1
    exact ⟨N, fun z hz ↦ lt_of_lt_of_le zero_lt_one (hN z hz)⟩
  · have hd0 : p.natDegree = 0 := by omega
    refine ⟨0, fun z _ ↦ ?_⟩
    rw [eq_C_of_natDegree_eq_zero hd0, eval_C]
    rwa [leadingCoeff, hd0] at hlc

private lemma coeff_comp_X_add_C (p : ℚ[X]) (a : ℚ) (m : ℕ) :
    (p.comp (X + C a)).coeff m =
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (a ^ (k - m) * (k.choose m : ℚ)) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow p]
  rw [sum_comp, ← lcoeff_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [lcoeff_apply, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_X_add_C_pow]

private lemma coeff_comp_X_add_C_of_gt {p : ℚ[X]} (a : ℚ) {m : ℕ} (hm : p.natDegree < m) :
    (p.comp (X + C a)).coeff m = 0 := by
  rw [coeff_comp_X_add_C]
  exact Finset.sum_eq_zero fun k hk ↦ by
    simp [Nat.choose_eq_zero_of_lt ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans_lt hm)]

private lemma coeff_comp_X_add_C_natDegree (p : ℚ[X]) (a : ℚ) :
    (p.comp (X + C a)).coeff p.natDegree = p.leadingCoeff := by
  rw [coeff_comp_X_add_C, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, mul_one, coeff_natDegree]
  rw [Finset.sum_eq_zero fun k hk ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)],
    zero_add]

private lemma coeff_comp_X_add_C_sub_pred {p : ℚ[X]} (hd : 1 ≤ p.natDegree) (a : ℚ) :
    (p.comp (X + C a) - p).coeff (p.natDegree - 1) = p.natDegree * a * p.leadingCoeff := by
  let d := p.natDegree - 1
  have hn : p.natDegree = d + 1 := (Nat.sub_add_cancel hd).symm
  change (p.comp (X + C a) - p).coeff d = p.natDegree * a * p.leadingCoeff
  rw [coeff_sub, coeff_comp_X_add_C, hn, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero fun k hk ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)],
    zero_add, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, Nat.add_sub_cancel_left,
    pow_one, Nat.choose_succ_self_right, ← hn, coeff_natDegree]
  ring

/-- Shifting a polynomial `p : ℚ[X]` of degree `d ≥ 1` by a nonzero constant `a` and subtracting `p`
lowers the degree to `d - 1`. -/
theorem natDegree_comp_X_add_C_sub {p : ℚ[X]} {a : ℚ} (hd : 1 ≤ p.natDegree) (ha : a ≠ 0) :
    (p.comp (X + C a) - p).natDegree = p.natDegree - 1 := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hd
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_) ?_
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with heq | hgt
    · rw [show m = p.natDegree by omega, coeff_sub, coeff_comp_X_add_C_natDegree,
        coeff_natDegree, sub_self]
    · have hmn : p.natDegree < m := by omega
      rw [coeff_sub, coeff_comp_X_add_C_of_gt a hmn, coeff_eq_zero_of_natDegree_lt hmn, sub_zero]
  · rw [coeff_comp_X_add_C_sub_pred hd a]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ha)
      (leadingCoeff_ne_zero.mpr hp0)

/-- The leading coefficient of `p(X + a) - p(X)` for `deg p ≥ 1` and `a ≠ 0` equals
`(deg p) * a * lc(p)`. -/
theorem leadingCoeff_comp_X_add_C_sub {p : ℚ[X]} {a : ℚ} (hd : 1 ≤ p.natDegree) (ha : a ≠ 0) :
    (p.comp (X + C a) - p).leadingCoeff = p.natDegree * a * p.leadingCoeff := by
  rw [leadingCoeff, natDegree_comp_X_add_C_sub hd ha, coeff_comp_X_add_C_sub_pred hd a]

/-- For any `p : ℚ[X]` and shifts `a, b : ℚ`, `2 * p(X + a) - p(X + b)` has the same `natDegree`
as `p`. -/
theorem natDegree_two_mul_comp_sub_comp (p : ℚ[X]) (a b : ℚ) :
    (2 * p.comp (X + C a) - p.comp (X + C b)).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_) ?_
    · rw [coeff_sub, ← C_ofNat, coeff_C_mul, coeff_comp_X_add_C_of_gt a hm,
        coeff_comp_X_add_C_of_gt b hm]; ring
    · rw [coeff_sub, ← C_ofNat, coeff_C_mul, coeff_comp_X_add_C_natDegree,
        coeff_comp_X_add_C_natDegree, two_mul, add_sub_cancel_right]
      exact leadingCoeff_ne_zero.mpr hp

/-- For any `p : ℚ[X]` and shifts `a, b : ℚ`, `2 * p(X + a) - p(X + b)` has the same leading
coefficient as `p`. -/
theorem leadingCoeff_two_mul_comp_sub_comp (p : ℚ[X]) (a b : ℚ) :
    (2 * p.comp (X + C a) - p.comp (X + C b)).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff, natDegree_two_mul_comp_sub_comp, coeff_sub, ← C_ofNat, coeff_C_mul,
    coeff_comp_X_add_C_natDegree, coeff_comp_X_add_C_natDegree]; ring

/-- If `f : intValued ℤ ℚ` has `deg f ≥ 1` and `lc(f) > 0`, then `n ↦ evalInt f n` tends to `+∞`. -/
theorem tendsto_evalInt_atTop {f : intValued ℤ ℚ} (hd : 1 ≤ (f : ℚ[X]).natDegree)
    (hlc : 0 < (f : ℚ[X]).leadingCoeff) :
    Filter.Tendsto (fun n : ℕ ↦ evalInt f n) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_int_forall_ge_le_eval hd hlc (b : ℚ)
  refine ⟨N.toNat, fun n hn ↦ ?_⟩
  have hQ := hN (n : ℤ) ((Int.self_le_toNat N).trans (by exact_mod_cast hn))
  rw [← ratCast_evalInt] at hQ
  exact_mod_cast hQ

/-- If `f : intValued ℤ ℚ` has `deg f ≥ 1` and `lc(f) > 0`, then there exists `M : ℕ` on `[M, ∞)`
where `evalInt f` is both strictly positive and strictly increasing. -/
theorem exists_nat_strictMonoOn_evalInt {f : intValued ℤ ℚ} (hd : 1 ≤ (f : ℚ[X]).natDegree)
    (hlc : 0 < (f : ℚ[X]).leadingCoeff) :
    ∃ M : ℕ, (∀ z : ℤ, (M : ℤ) ≤ z → 0 < evalInt f z) ∧
      StrictMonoOn (evalInt f) (Set.Ici (M : ℤ)) := by
  obtain ⟨N₁, hN₁⟩ := exists_int_forall_ge_eval_pos hlc
  have hlc_diff : 0 < ((f : ℚ[X]).comp (X + C 1) - (f : ℚ[X])).leadingCoeff := by
    rw [leadingCoeff_comp_X_add_C_sub hd one_ne_zero]
    have hd_pos : (0 : ℚ) < ((f : ℚ[X]).natDegree : ℚ) := by exact_mod_cast hd
    positivity
  obtain ⟨N₂, hN₂⟩ := exists_int_forall_ge_eval_pos hlc_diff
  let M : ℕ := (max N₁ N₂).toNat
  have hM₁ : N₁ ≤ (M : ℤ) := (le_max_left N₁ N₂).trans (Int.self_le_toNat _)
  have hM₂ : N₂ ≤ (M : ℤ) := (le_max_right N₁ N₂).trans (Int.self_le_toNat _)
  have hstep : ∀ z : ℤ, (M : ℤ) ≤ z → evalInt f z < evalInt f (z + 1) := fun z hz ↦ by
    have hpos := hN₂ z (hM₂.trans hz)
    rw [eval_sub, eval_comp, eval_add, eval_X, eval_C, ← Int.cast_one, ← Int.cast_add,
      ← ratCast_evalInt, ← ratCast_evalInt, sub_pos] at hpos
    exact_mod_cast hpos
  refine ⟨M, fun z hz ↦ ?_, fun x hx y _ hxy ↦ ?_⟩
  · have hpos := hN₁ z (hM₁.trans hz); rw [← ratCast_evalInt] at hpos; exact_mod_cast hpos
  · obtain ⟨k, rfl⟩ := Int.le.dest (Int.add_one_le_iff.mpr hxy)
    have hstep_nat : ∀ m : ℕ, evalInt f x < evalInt f (x + 1 + (m : ℤ)) := fun m ↦ by
      induction m with
      | zero => simpa only [Nat.cast_zero, add_zero] using hstep x hx
      | succ m ih =>
        have hlt := ih.trans (hstep _ (by have := Set.mem_Ici.mp hx; omega))
        rwa [show x + 1 + (m : ℤ) + 1 = x + 1 + ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hlt
    exact hstep_nat k

/-- The discrete indefinite sum of `q : ℚ[X]` with basepoint `0`, constructed via Pólya's binomial
basis so that `Q(0) = 0` and `Q(X + 1) - Q(X) = q(X)`. -/
@[expose] noncomputable def discreteIndefSum (q : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (q.natDegree + 1),
    (((stepFwdDiff ℚ 1)^[k] q).eval 0) • Ring.choose (X : ℚ[X]) (k + 1)

/-- Definitional unfolding of `PaperLib.Polynomial.discreteIndefSum`. -/
theorem discreteIndefSum_def (q : ℚ[X]) :
    discreteIndefSum q = ∑ k ∈ Finset.range (q.natDegree + 1),
      (((stepFwdDiff ℚ 1)^[k] q).eval 0) • Ring.choose (X : ℚ[X]) (k + 1) := rfl

@[simp] theorem eval_zero_discreteIndefSum (q : ℚ[X]) : (discreteIndefSum q).eval 0 = 0 := by
  rw [discreteIndefSum_def, ← coe_evalRingHom, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [eval_zero_ringChoose_X]

@[simp] theorem stepFwdDiff_one_discreteIndefSum (q : ℚ[X]) :
    stepFwdDiff ℚ 1 (discreteIndefSum q) = q := by
  rw [discreteIndefSum_def, map_sum]
  simp_rw [map_smul, stepFwdDiff_one_ringChoose_X_succ]
  exact (eq_sum_range_natDegree_ringChoose_X ℚ q).symm

/-- Telescoping summation identity: `∑ j < L, q(j) = (discreteIndefSum q)(L)` for every `L : ℕ`. -/
theorem sum_range_eval_eq_eval_discreteIndefSum (q : ℚ[X]) (L : ℕ) :
    ∑ j ∈ Finset.range L, q.eval (j : ℚ) = (discreteIndefSum q).eval (L : ℚ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    have hdiff := congrArg (fun p : ℚ[X] ↦ p.eval (L : ℚ)) (stepFwdDiff_one_discreteIndefSum q)
    rw [stepFwdDiff_one_apply, eval_sub, eval_comp, eval_add, eval_X, eval_one] at hdiff
    rw [← hdiff, Nat.cast_succ]; ring

/-- For any nonzero `q : ℚ[X]`, `discreteIndefSum q` has degree `q.natDegree + 1`. -/
theorem natDegree_discreteIndefSum {q : ℚ[X]} (hq : q ≠ 0) :
    (discreteIndefSum q).natDegree = q.natDegree + 1 := by
  have hdQ : 1 ≤ (discreteIndefSum q).natDegree := by
    by_contra! hlt
    have hstep := stepFwdDiff_one_discreteIndefSum q
    rw [eq_C_of_natDegree_eq_zero (p := discreteIndefSum q) (by omega), stepFwdDiff_C] at hstep
    exact hq hstep.symm
  have hstep := stepFwdDiff_one_discreteIndefSum q
  rw [stepFwdDiff_one_apply, ← C_1] at hstep
  have hdeg := congrArg natDegree hstep
  rw [natDegree_comp_X_add_C_sub hdQ one_ne_zero] at hdeg
  omega

/-- For any nonzero `q : ℚ[X]`, `lc(discreteIndefSum q) = lc(q) / (deg q + 1)`. -/
theorem leadingCoeff_discreteIndefSum {q : ℚ[X]} (hq : q ≠ 0) :
    (discreteIndefSum q).leadingCoeff = q.leadingCoeff / (q.natDegree + 1 : ℚ) := by
  have hdQ : 1 ≤ (discreteIndefSum q).natDegree := by rw [natDegree_discreteIndefSum hq]; omega
  have hstep := stepFwdDiff_one_discreteIndefSum q
  rw [stepFwdDiff_one_apply, ← C_1] at hstep
  have hlc := congrArg leadingCoeff hstep
  rw [leadingCoeff_comp_X_add_C_sub hdQ one_ne_zero, natDegree_discreteIndefSum hq,
    Nat.cast_add, Nat.cast_one, mul_one] at hlc
  exact eq_div_of_mul_eq (by positivity) (by linarith)

/-! ### 3. Graham's Completeness Theorem (1964) -/

/-- The natural-number sequence `k ↦ (evalInt f (j₀ + k)).toNat` obtained by evaluating
`f : intValued ℤ ℚ` from starting index `j₀ : ℕ` and truncating negative values to `0`. -/
@[expose] noncomputable def polyNatSeq (f : intValued ℤ ℚ) (j₀ : ℕ) : ℕ → ℕ :=
  fun k ↦ (evalInt f (j₀ + k)).toNat

/-- Definitional unfolding of `PaperLib.Polynomial.polyNatSeq`. -/
theorem polyNatSeq_def (f : intValued ℤ ℚ) (j₀ : ℕ) :
    polyNatSeq f j₀ = fun k : ℕ ↦ (evalInt f (j₀ + k)).toNat := rfl

@[grind =] theorem polyNatSeq_apply (f : intValued ℤ ℚ) (j₀ k : ℕ) :
    polyNatSeq f j₀ k = (evalInt f (j₀ + k)).toNat := rfl

/-- Distinct-value completeness of `f : intValued ℤ ℚ` from index `j₀`: every sufficiently large
natural number `n` can be written as the sum of a finite set `V : Finset ℤ` of *distinct* values
of `j ↦ evalInt f j` (`j ≥ j₀`). -/
@[expose] def IsDistinctValueCompleteFrom (f : intValued ℤ ℚ) (j₀ : ℕ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∃ V : Finset ℤ,
    (∀ v ∈ V, ∃ j : ℕ, j₀ ≤ j ∧ evalInt f j = v) ∧ ∑ v ∈ V, v = (n : ℤ)

/-- Definitional unfolding of `PaperLib.Polynomial.IsDistinctValueCompleteFrom`. -/
theorem isDistinctValueCompleteFrom_def (f : intValued ℤ ℚ) (j₀ : ℕ) :
    IsDistinctValueCompleteFrom f j₀ = (∀ᶠ n : ℕ in Filter.atTop, ∃ V : Finset ℤ,
      (∀ v ∈ V, ∃ j : ℕ, j₀ ≤ j ∧ evalInt f j = v) ∧ ∑ v ∈ V, v = (n : ℤ)) := rfl

theorem isDistinctValueCompleteFrom_iff_exists {f : intValued ℤ ℚ} {j₀ : ℕ} :
    IsDistinctValueCompleteFrom f j₀ ↔ ∃ N : ℕ, ∀ n ≥ N, ∃ V : Finset ℤ,
      (∀ v ∈ V, ∃ j : ℕ, j₀ ≤ j ∧ evalInt f j = v) ∧ ∑ v ∈ V, v = (n : ℤ) :=
  Filter.eventually_atTop

private lemma mem_subsetSums_polyNatSeq_of_sum_evalInt {f : intValued ℤ ℚ} {j₁ m : ℕ}
    (hnonneg : ∀ i : ℕ, j₁ ≤ i → 0 ≤ evalInt f i) {F : Finset ℕ}
    (hF : ∀ i ∈ F, j₁ ≤ i) (hsum : ∑ i ∈ F, evalInt f i = (m : ℤ)) :
    m ∈ PaperLib.Nat.subsetSums (polyNatSeq f j₁) := by
  refine PaperLib.Nat.mem_subsetSums_iff.mpr ⟨F.image (· - j₁), ?_⟩
  rw [Finset.sum_image fun x hx y hy hxy ↦ by have := hF x hx; have := hF y hy; omega]
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, ← hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 := hF i hi
  rw [polyNatSeq_apply, show (j₁ : ℤ) + ((i - j₁ : ℕ) : ℤ) = (i : ℤ) by omega,
    Int.toNat_of_nonneg (hnonneg i hi1)]

private lemma isCompleteSeq_polyNatSeq_of_natDegree_eq_one {f : intValued ℤ ℚ}
    (hd1 : (f : ℚ[X]).natDegree = 1) (hlc : 0 < (f : ℚ[X]).leadingCoeff)
    (hgcd : intValuedGcd f = 1) {j₁ : ℕ} (hpos : ∀ i : ℕ, j₁ ≤ i → 0 < evalInt f i) :
    PaperLib.Nat.IsCompleteSeq (polyNatSeq f j₁) := by
  let a₀ : ℤ := evalInt f 0
  let a₁ : ℤ := evalInt f 1 - evalInt f 0
  have hlin_poly : (f : ℚ[X]) = C ((f : ℚ[X]).coeff 1) * X + C ((f : ℚ[X]).coeff 0) :=
    eq_X_add_C_of_natDegree_le_one (le_of_eq hd1)
  have ha₀Q : (a₀ : ℚ) = (f : ℚ[X]).coeff 0 := by rw [ratCast_evalInt, hlin_poly]; simp
  have ha₁Q : (a₁ : ℚ) = (f : ℚ[X]).leadingCoeff := by
    change ((evalInt f 1 - evalInt f 0 : ℤ) : ℚ) = (f : ℚ[X]).leadingCoeff
    rw [Int.cast_sub, ratCast_evalInt, ratCast_evalInt, leadingCoeff, hd1, hlin_poly]; simp
  have heval_lin : ∀ z : ℤ, evalInt f z = a₁ * z + a₀ := fun z ↦ by
    apply Int.cast_injective (α := ℚ)
    rw [ratCast_evalInt, Int.cast_add, Int.cast_mul, ha₁Q, ha₀Q, leadingCoeff, hd1]
    conv_lhs => rw [hlin_poly]
    simp
  have ha₁_pos : 0 < a₁ := by exact_mod_cast ha₁Q ▸ hlc
  let A : ℕ := a₁.toNat
  have hA_pos : 0 < A := Int.pos_iff_toNat_pos.mp ha₁_pos
  have hA_cast : (A : ℤ) = a₁ := Int.toNat_of_nonneg ha₁_pos.le
  obtain ⟨M₀, _, hres⟩ := exists_finset_mod_eq_of_intValuedGcd_eq_one hgcd j₁ hA_pos
  let S_res : ℤ := ∑ i ∈ Finset.Ico j₁ M₀, evalInt f i
  let I₀ : Finset ℕ := Finset.Ico M₀ (M₀ + (A - 1))
  let s₀ : ℤ := ∑ t ∈ I₀, (t : ℤ)
  let B₀ : ℤ := a₀ + s₀ + ((M₀ + A : ℕ) : ℤ)
  refine PaperLib.Nat.isCompleteSeq_iff.mpr ⟨(S_res + (A : ℤ) * max B₀ 0).toNat, fun n hn ↦ ?_⟩
  have hnZ : S_res + (A : ℤ) * max B₀ 0 ≤ (n : ℤ) :=
    (Int.self_le_toNat _).trans (by exact_mod_cast hn)
  obtain ⟨F_r, hF_r_bounds, hF_r_mod⟩ := hres (n : ℤ)
  have hF_r_le : ∑ i ∈ F_r, evalInt f i ≤ S_res :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Ico.mpr (hF_r_bounds i hi))
      fun i hi _ ↦ (hpos i (Finset.mem_Ico.mp hi).1).le
  obtain ⟨B, hB_eq⟩ := Int.modEq_iff_dvd.mp hF_r_mod
  have hB_ge : B₀ ≤ B := (le_max_left B₀ 0).trans
    (le_of_mul_le_mul_left (by linarith : (A : ℤ) * max B₀ 0 ≤ (A : ℤ) * B)
      (Nat.cast_pos.mpr hA_pos))
  let u : ℕ := (B - a₀ - s₀).toNat
  have hu_geZ : ((M₀ + A : ℕ) : ℤ) ≤ B - a₀ - s₀ := by dsimp only [B₀] at hB_ge; linarith
  have hu_cast : (u : ℤ) = B - a₀ - s₀ := Int.toNat_of_nonneg (by linarith)
  have hu_ge : M₀ + A ≤ u := by exact_mod_cast hu_cast ▸ hu_geZ
  have hu_notMem : u ∉ I₀ := fun hmem ↦ by have := (Finset.mem_Ico.mp hmem).2; omega
  let H : Finset ℕ := insert u I₀
  have hH_card : H.card = A := by rw [Finset.card_insert_of_notMem hu_notMem, Nat.card_Ico]; omega
  have hH_sum : ∑ i ∈ H, evalInt f i = (A : ℤ) * B := by
    calc
      ∑ i ∈ H, evalInt f i = ∑ i ∈ H, ((A : ℤ) * (i : ℤ) + a₀) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [heval_lin, hA_cast]
      _ = (A : ℤ) * ∑ i ∈ H, (i : ℤ) + ∑ _i ∈ H, a₀ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (A : ℤ) * (B - a₀ - s₀ + s₀) + (A : ℤ) * a₀ := by
        rw [Finset.sum_const, hH_card, nsmul_eq_mul, Finset.sum_insert hu_notMem, hu_cast]
      _ = (A : ℤ) * B := by ring
  have hdisj : Disjoint F_r H := Finset.disjoint_left.mpr fun i hiF hiH ↦ by
    have := (hF_r_bounds i hiF).2
    rcases Finset.mem_insert.mp hiH with rfl | hiI₀
    · omega
    · have := (Finset.mem_Ico.mp hiI₀).1; omega
  refine mem_subsetSums_polyNatSeq_of_sum_evalInt (fun i hi ↦ (hpos i hi).le)
    (F := F_r ∪ H) (fun i hi ↦ ?_) (by rw [Finset.sum_union hdisj, hH_sum]; linarith)
  rcases Finset.mem_union.mp hi with hiF | hiH
  · exact (hF_r_bounds i hiF).1
  · rcases Finset.mem_insert.mp hiH with rfl | hiI₀
    · omega
    · have := (Finset.mem_Ico.mp hiI₀).1; omega

private lemma prefixSubsetSums_interval_of_complete {a : ℕ → ℕ} (hmono : StrictMono a)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (hcomp : ∀ m ≥ N₀, m ∈ PaperLib.Nat.subsetSums a)
    {J : ℕ} (haJ : N₀ < a J) (hJN₀ : a (J + N₀) + N₀ ≤ 2 * a J)
    (hstep : ∀ j ≥ J, a (j + 1) + N₀ ≤ 2 * a j) :
    ∀ t m : ℕ, N₀ ≤ m → m ≤ 2 * a J - 1 + ∑ s ∈ Finset.range t, a (J + N₀ + s) →
      m ∈ PaperLib.Nat.prefixSubsetSums a (J + N₀ + t) := by
  have hbound : ∀ t : ℕ,
      a (J + N₀ + t) + N₀ ≤ 2 * a J + ∑ s ∈ Finset.range t, a (J + N₀ + s) := fun t ↦ by
    induction t with
    | zero => simpa using hJN₀
    | succ t ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc (J + N₀) t 1]
      have := hstep (J + N₀ + t) (by omega); omega
  have hadd_le : ∀ k : ℕ, a J + k ≤ a (J + k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc J k 1]; have hlt := hmono (Nat.lt_add_one (J + k)); omega
  intro t
  induction t with
  | zero =>
    intro m hm_lo hm_hi
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hm_hi ⊢
    by_cases hlt : m < a (J + N₀)
    · obtain ⟨F, rfl⟩ := PaperLib.Nat.mem_subsetSums_iff.mp (hcomp m hm_lo)
      refine ⟨F, fun i hi ↦ Finset.mem_range.mpr ?_, rfl⟩
      by_contra! hge
      have h1 := hmono.monotone hge
      have h2 := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) hi
      omega
    · have haJN_lo := hadd_le N₀
      obtain ⟨F, hF⟩ := PaperLib.Nat.mem_subsetSums_iff.mp (hcomp (m - a J) (by omega))
      have hFJ : ∀ i ∈ F, i < J := fun i hi ↦ by
        by_contra! hge
        have h1 := hmono.monotone hge
        have h2 := Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) hi
        omega
      refine ⟨insert J F, fun i hi ↦ Finset.mem_range.mpr ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hiF
        · omega
        · have := hFJ i hiF; omega
      · rw [Finset.sum_insert (fun hmem ↦ (hFJ J hmem).ne rfl), hF]; omega
  | succ t ih =>
    intro m hm_lo hm_hi
    by_cases hle : m ≤ 2 * a J - 1 + ∑ s ∈ Finset.range t, a (J + N₀ + s)
    · exact PaperLib.Nat.prefixSubsetSums_mono (by omega) (ih m hm_lo hle)
    · rw [Finset.sum_range_succ] at hm_hi
      have := hbound t
      obtain ⟨F, hF_sub, hF_sum⟩ := ih (m - a (J + N₀ + t)) (by omega) (by omega)
      refine ⟨insert (J + N₀ + t) F, fun i hi ↦ Finset.mem_range.mpr ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hiF
        · omega
        · have := Finset.mem_range.mp (hF_sub hiF); omega
      · rw [Finset.sum_insert (fun hmem ↦ (Finset.mem_range.mp (hF_sub hmem)).ne rfl), hF_sum]
        omega

private lemma exists_prefixSubsetSums_linear_bound {g : intValued ℤ ℚ}
    (hg_deg : 1 ≤ (g : ℚ[X]).natDegree) (hg_lc : 0 < (g : ℚ[X]).leadingCoeff)
    (hg_pos : ∀ j : ℕ, 0 < evalInt g j) (hg_mono : StrictMono (fun j : ℕ ↦ evalInt g j))
    (hg_comp : PaperLib.Nat.IsCompleteSeq (polyNatSeq g 0)) :
    ∃ (N₀ L₀ : ℕ) (C₁ : ℤ), 1 ≤ N₀ ∧ ∀ L ≥ L₀, ∀ m : ℕ, N₀ ≤ m →
      (m : ℤ) ≤ (∑ j ∈ Finset.range L, (polyNatSeq g 0 j : ℤ)) - C₁ →
      m ∈ PaperLib.Nat.prefixSubsetSums (polyNatSeq g 0) L := by
  let a : ℕ → ℕ := polyNatSeq g 0
  have ha_cast : ∀ j : ℕ, (a j : ℤ) = evalInt g j := fun j ↦ by
    simp only [a, polyNatSeq_apply, Nat.cast_zero, zero_add, Int.toNat_of_nonneg (hg_pos j).le]
  have ha_mono : StrictMono a := fun i j hij ↦ by
    have hlt : evalInt g i < evalInt g j := hg_mono hij
    rw [← ha_cast, ← ha_cast] at hlt; exact_mod_cast hlt
  obtain ⟨N₁, hN₁⟩ := PaperLib.Nat.isCompleteSeq_iff.mp hg_comp
  let N₀ : ℕ := max N₁ 1
  have hN₀_pos : 1 ≤ N₀ := le_max_right N₁ 1
  have hN₀_comp : ∀ m ≥ N₀, m ∈ PaperLib.Nat.subsetSums a :=
    fun m hm ↦ hN₁ m ((le_max_left N₁ 1).trans hm)
  have hshift_bound : ∀ s : ℕ, ∃ Js : ℕ, ∀ j ≥ Js, a (j + s) + N₀ ≤ 2 * a j := fun s ↦ by
    let Ps : ℚ[X] := 2 * (g : ℚ[X]).comp (X + C 0) - (g : ℚ[X]).comp (X + C (s : ℚ))
    have hPs_deg : 1 ≤ Ps.natDegree := by rw [natDegree_two_mul_comp_sub_comp]; exact hg_deg
    have hPs_lc : 0 < Ps.leadingCoeff := by rwa [leadingCoeff_two_mul_comp_sub_comp]
    obtain ⟨Ns, hNs⟩ := exists_int_forall_ge_le_eval hPs_deg hPs_lc (N₀ : ℚ)
    refine ⟨Ns.toNat, fun j hj ↦ ?_⟩
    have hQ := hNs (j : ℤ) ((Int.self_le_toNat Ns).trans (by exact_mod_cast hj))
    rw [Int.cast_natCast] at hQ
    have hevalPs : Ps.eval (j : ℚ) = 2 * (a j : ℚ) - (a (j + s) : ℚ) := by
      dsimp only [Ps]
      rw [eval_sub, eval_mul, eval_ofNat, eval_comp, eval_comp, eval_add, eval_add, eval_X,
        eval_C, eval_C, add_zero, ← Nat.cast_add]
      rw [← Int.cast_natCast j, ← Int.cast_natCast (j + s), ← ratCast_evalInt, ← ratCast_evalInt,
        ← ha_cast, ← ha_cast, Int.cast_natCast, Int.cast_natCast]
    rw [hevalPs] at hQ
    exact_mod_cast (by linarith : (a (j + s) : ℚ) + (N₀ : ℚ) ≤ 2 * (a j : ℚ))
  obtain ⟨J₁, hJ₁⟩ := hshift_bound 1
  obtain ⟨J₂, hJ₂⟩ := hshift_bound N₀
  let J : ℕ := max (max J₁ J₂) (N₀ + 1)
  have haJ_gt : N₀ < a J := lt_of_lt_of_le (le_max_right (max J₁ J₂) (N₀ + 1)) (ha_mono.id_le J)
  have hpref := prefixSubsetSums_interval_of_complete ha_mono hN₀_pos hN₀_comp haJ_gt
    (hJ₂ J ((le_max_right J₁ J₂).trans (le_max_left _ _)))
    (fun j hj ↦ hJ₁ j (((le_max_left J₁ J₂).trans (le_max_left _ _)).trans hj))
  let S_init : ℤ := ∑ j ∈ Finset.range (J + N₀), (a j : ℤ)
  let C₁ : ℤ := S_init - ((2 * a J - 1 : ℕ) : ℤ)
  refine ⟨N₀, J + N₀, C₁, hN₀_pos, fun L hL m hm_lo hm_hi ↦ ?_⟩
  let t := L - (J + N₀)
  rw [show L = J + N₀ + t by omega] at hm_hi ⊢
  have hnat := congrArg (Nat.cast : ℕ → ℤ) (Finset.sum_range_add a (J + N₀) t)
  rw [Nat.cast_sum, Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hnat
  rw [hnat] at hm_hi
  refine hpref t m hm_lo ?_
  exact_mod_cast (by dsimp only [C₁] at hm_hi; linarith :
    (m : ℤ) ≤ ((2 * a J - 1 : ℕ) : ℤ) + ∑ s ∈ Finset.range t, (a (J + N₀ + s) : ℤ))

private lemma natDegree_and_leadingCoeff_comp_two_X_add_C (p : ℚ[X]) (c : ℚ) :
    (p.comp (2 * X + C c)).natDegree = p.natDegree ∧
      (p.comp (2 * X + C c)).leadingCoeff = p.leadingCoeff * (2 : ℚ) ^ p.natDegree := by
  have hlin : (2 * X + C c : ℚ[X]) = C 2 * X + C c := by rw [← C_ofNat]
  have hdeg : (2 * X + C c : ℚ[X]).natDegree = 1 := by
    rw [hlin]
    refine natDegree_eq_of_le_of_coeff_ne_zero
      ((natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le 2 X).trans natDegree_X_le) (by simp)))
      (by simp)
  have hlc : (2 * X + C c : ℚ[X]).leadingCoeff = 2 := by rw [leadingCoeff, hdeg, hlin]; simp
  exact ⟨by rw [natDegree_comp, hdeg, mul_one], by rw [leadingCoeff_comp (by omega), hlc]⟩

private lemma parity_pair_subsetSums_interval {f hK : intValued ℤ ℚ} {a : ℕ → ℕ}
    {j₁ M_res K₀ G N₀ L₀ : ℕ} {C₁ : ℤ} (hG_pos : 0 < G) (hj₁M : j₁ ≤ M_res)
    (hMK : M_res ≤ K₀)
    (hpos : ∀ i : ℕ, j₁ ≤ i → 0 < evalInt f i)
    (hres : ∀ r : ℤ, ∃ F : Finset ℕ,
      (∀ i ∈ F, j₁ ≤ i ∧ i < M_res) ∧ (∑ i ∈ F, evalInt f i) ≡ r [ZMOD (G : ℤ)])
    (hhK_eval : ∀ j : ℕ, evalInt hK j =
      evalInt f ((2 * K₀ + 2 * j + 3 : ℕ) : ℤ) - evalInt f ((2 * K₀ + 2 * j : ℕ) : ℤ))
    (hhK_a : ∀ j : ℕ, evalInt hK j = (G : ℤ) * (a j : ℤ))
    (hpref_L : ∀ L ≥ L₀, ∀ m : ℕ, N₀ ≤ m →
      (m : ℤ) ≤ (∑ j ∈ Finset.range L, (a j : ℤ)) - C₁ →
        m ∈ PaperLib.Nat.prefixSubsetSums a L)
    {L : ℕ} (hL : L₀ ≤ L) {n : ℕ}
    (hn_lo : (∑ j ∈ Finset.range L, evalInt f ((2 * K₀ + 2 * j : ℕ) : ℤ)) +
      (∑ i ∈ Finset.Ico j₁ M_res, evalInt f i) + (G : ℤ) * (N₀ : ℤ) ≤ (n : ℤ))
    (hn_hi : (n : ℤ) ≤ (∑ j ∈ Finset.range L, evalInt f ((2 * K₀ + 2 * j : ℕ) : ℤ)) +
      (∑ j ∈ Finset.range L, evalInt hK j) - (G : ℤ) * C₁) :
    n ∈ PaperLib.Nat.subsetSums (polyNatSeq f j₁) := by
  classical
  let B_base : ℤ := ∑ j ∈ Finset.range L, evalInt f ((2 * K₀ + 2 * j : ℕ) : ℤ)
  obtain ⟨F_r, hF_r_bounds, hF_r_mod⟩ := hres ((n : ℤ) - B_base)
  have hF_r_nonneg : 0 ≤ ∑ i ∈ F_r, evalInt f i :=
    Finset.sum_nonneg fun i hi ↦ (hpos i (hF_r_bounds i hi).1).le
  have hF_r_le : ∑ i ∈ F_r, evalInt f i ≤ ∑ i ∈ Finset.Ico j₁ M_res, evalInt f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Ico.mpr (hF_r_bounds i hi))
      fun i hi _ ↦ (hpos i (Finset.mem_Ico.mp hi).1).le
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hF_r_mod
  have hGsum : ∑ j ∈ Finset.range L, evalInt hK j = (G : ℤ) * ∑ j ∈ Finset.range L, (a j : ℤ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hhK_a j
  have hGZ : (0 : ℤ) < (G : ℤ) := Nat.cast_pos.mpr hG_pos
  have hq_lo : (N₀ : ℤ) ≤ q :=
    le_of_mul_le_mul_left (by linarith : (G : ℤ) * (N₀ : ℤ) ≤ (G : ℤ) * q) hGZ
  have hq_hi : q ≤ (∑ j ∈ Finset.range L, (a j : ℤ)) - C₁ :=
    le_of_mul_le_mul_left (by linarith : (G : ℤ) * q ≤ (G : ℤ) * _) hGZ
  let m : ℕ := q.toNat
  have hm_cast : (m : ℤ) = q := Int.toNat_of_nonneg (by linarith)
  obtain ⟨I, hIL, hI_sum⟩ := PaperLib.Nat.mem_prefixSubsetSums_iff.mp
    (hpref_L L hL m (by exact_mod_cast hm_cast ▸ hq_lo) (hm_cast ▸ hq_hi))
  let F_odd : Finset ℕ := I.image (2 * K₀ + 2 * · + 3)
  let F_even : Finset ℕ := (Finset.range L \ I).image (2 * K₀ + 2 * ·)
  have hdisj_oe : Disjoint F_odd F_even := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨j₁', _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j₂', _, _⟩ := Finset.mem_image.mp hx₂; omega
  have hsum_pair : ∑ i ∈ F_odd ∪ F_even, evalInt f i = B_base + (G : ℤ) * (m : ℤ) := by
    rw [Finset.sum_union hdisj_oe, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
      Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have hsdiff := Finset.sum_sdiff hIL (f := fun j ↦ evalInt f ((2 * K₀ + 2 * j : ℕ) : ℤ))
    have hIdiff : ∑ j ∈ I, evalInt f ((2 * K₀ + 2 * j + 3 : ℕ) : ℤ) =
        (∑ j ∈ I, evalInt f ((2 * K₀ + 2 * j : ℕ) : ℤ)) + ∑ j ∈ I, (G : ℤ) * (a j : ℤ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by linarith [hhK_eval j, hhK_a j]
    rw [hIdiff, ← Finset.mul_sum, ← Nat.cast_sum, hI_sum]; linarith
  have hpair_ge : ∀ x ∈ F_odd ∪ F_even, 2 * K₀ ≤ x := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hxO | hxE <;>
      { obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ‹_›; omega }
  have hdisj_res : Disjoint F_r (F_odd ∪ F_even) := Finset.disjoint_left.mpr fun x hxR hxP ↦ by
    have := (hF_r_bounds x hxR).2; have := hpair_ge x hxP; omega
  refine mem_subsetSums_polyNatSeq_of_sum_evalInt (fun i hi ↦ (hpos i hi).le)
    (F := F_r ∪ (F_odd ∪ F_even)) (fun i hi ↦ ?_)
    (by rw [Finset.sum_union hdisj_res, hsum_pair, hm_cast]; linarith)
  rcases Finset.mem_union.mp hi with hiR | hiP
  · exact (hF_r_bounds i hiR).1
  · have hpair := hpair_ge i hiP; omega

private lemma isCompleteSeq_polyNatSeq_of_natDegree_ge_two {d : ℕ} (hd2 : 2 ≤ d)
    (ih : ∀ d' : ℕ, d' < d → 1 ≤ d' → ∀ g : intValued ℤ ℚ,
      (g : ℚ[X]).natDegree = d' → 0 < (g : ℚ[X]).leadingCoeff → intValuedGcd g = 1 →
      ∀ j₀ : ℕ, PaperLib.Nat.IsCompleteSeq (polyNatSeq g j₀))
    {f : intValued ℤ ℚ} (hdf : (f : ℚ[X]).natDegree = d) (hlc : 0 < (f : ℚ[X]).leadingCoeff)
    (hgcd : intValuedGcd f = 1) {j₁ : ℕ} (hpos : ∀ i : ℕ, j₁ ≤ i → 0 < evalInt f i) :
    PaperLib.Nat.IsCompleteSeq (polyNatSeq f j₁) := by
  have hmem_2X : (2 * X : ℚ[X]) ∈ intValued ℤ ℚ :=
    (intValued ℤ ℚ).mul_mem (2 : intValued ℤ ℚ).2 X_mem_intValued
  have hmem_2X3 : (2 * X + 3 : ℚ[X]) ∈ intValued ℤ ℚ :=
    (intValued ℤ ℚ).add_mem hmem_2X (3 : intValued ℤ ℚ).2
  let h : intValued ℤ ℚ := ⟨(f : ℚ[X]).comp (2 * X + 3) - (f : ℚ[X]).comp (2 * X),
    (intValued ℤ ℚ).sub_mem (comp_mem_intValued f.2 hmem_2X3) (comp_mem_intValued f.2 hmem_2X)⟩
  have heval_h : ∀ z : ℤ, evalInt h z = evalInt f (2 * z + 3) - evalInt f (2 * z) := fun z ↦ by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sub, ratCast_evalInt, ratCast_evalInt, ratCast_evalInt]
    change ((f : ℚ[X]).comp (2 * X + 3) - (f : ℚ[X]).comp (2 * X)).eval (z : ℚ) = _
    simp only [eval_sub, eval_comp, eval_add, eval_mul, eval_X, eval_ofNat]; push_cast; rfl
  have hp2_eq : (h : ℚ[X]) =
      ((f : ℚ[X]).comp (2 * X)).comp (X + C (3 / 2 : ℚ)) - (f : ℚ[X]).comp (2 * X) := by
    change (f : ℚ[X]).comp (2 * X + 3) - (f : ℚ[X]).comp (2 * X) = _
    rw [comp_assoc]; congr 2
    rw [mul_comp, ofNat_comp, X_comp, mul_add, ← C_eq_natCast, ← C_mul]; norm_num
    rw [C_ofNat, C_ofNat]
  have hp2_deg_lc := natDegree_and_leadingCoeff_comp_two_X_add_C (f : ℚ[X]) 0
  simp only [map_zero, add_zero] at hp2_deg_lc
  have hp2_hd : 1 ≤ ((f : ℚ[X]).comp (2 * X)).natDegree := by omega
  have hh_deg : (h : ℚ[X]).natDegree = d - 1 := by
    rw [hp2_eq, natDegree_comp_X_add_C_sub hp2_hd (by norm_num), hp2_deg_lc.1, hdf]
  have hh_lc : (h : ℚ[X]).leadingCoeff =
      (3 / 2 : ℚ) * (d : ℚ) * (2 : ℚ) ^ d * (f : ℚ[X]).leadingCoeff := by
    rw [hp2_eq, leadingCoeff_comp_X_add_C_sub hp2_hd (by norm_num), hp2_deg_lc.1, hp2_deg_lc.2,
      hdf]; ring
  have hh_lc_pos : 0 < (h : ℚ[X]).leadingCoeff := by
    rw [hh_lc]; have : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hh_hd : 1 ≤ (h : ℚ[X]).natDegree := by omega
  let G : ℕ := intValuedGcd h
  have hG_pos : 0 < G := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [intValuedGcd_eq_zero_iff] at h0; simp [h0] at hh_hd
  obtain ⟨M_res, hj₁M, hres⟩ := exists_finset_mod_eq_of_intValuedGcd_eq_one hgcd j₁ hG_pos
  obtain ⟨M_h, hMh_pos, hMh_mono⟩ := exists_nat_strictMonoOn_evalInt hh_hd hh_lc_pos
  let K₀ : ℕ := max M_res M_h
  let hK : intValued ℤ ℚ := compXAddInt h (K₀ : ℤ)
  have hhK_gcd : intValuedGcd hK = G := intValuedGcd_compXAddInt h (K₀ : ℤ)
  have hhK_eval : ∀ j : ℕ, evalInt hK j =
      evalInt f ((2 * K₀ + 2 * j + 3 : ℕ) : ℤ) - evalInt f ((2 * K₀ + 2 * j : ℕ) : ℤ) := fun j ↦ by
    rw [evalInt_compXAddInt, heval_h]; congr 2 <;> push_cast <;> ring
  have hhK_pos : ∀ j : ℕ, 0 < evalInt hK j := fun j ↦ by
    rw [evalInt_compXAddInt]; exact hMh_pos _ (by have := le_max_right M_res M_h; omega)
  have hhK_mono : StrictMono (fun j : ℕ ↦ evalInt hK j) := fun i j hij ↦ by
    dsimp only; rw [evalInt_compXAddInt, evalInt_compXAddInt]
    have := le_max_right M_res M_h
    exact hMh_mono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  have hhK_deg : (hK : ℚ[X]).natDegree = d - 1 := by
    rw [coe_compXAddInt, natDegree_comp, natDegree_X_add_C, mul_one, hh_deg]
  have hhK_lc : (hK : ℚ[X]).leadingCoeff = (h : ℚ[X]).leadingCoeff := by
    rw [coe_compXAddInt, leadingCoeff_comp (by rw [natDegree_X_add_C]; omega),
      leadingCoeff_X_add_C, one_pow, mul_one]
  let g : intValued ℤ ℚ := ⟨C (G : ℚ)⁻¹ * (hK : ℚ[X]), fun z ↦ by
    obtain ⟨q, hq⟩ := (dvd_intValuedGcd_iff hK G).mp (by rw [hhK_gcd]) z
    exact ⟨q, by rw [eq_intCast, eval_mul, eval_C, eq_intCast, ← ratCast_evalInt, hq, Int.cast_mul,
      Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hG_pos.ne')]⟩⟩
  have hGg_eq : (G : intValued ℤ ℚ) * g = hK := by
    ext k; change ((G : ℚ[X]) * (C (G : ℚ)⁻¹ * (hK : ℚ[X]))).coeff k = (hK : ℚ[X]).coeff k
    rw [← C_eq_natCast, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hG_pos.ne'), C_1, one_mul]
  have heval_hK_g : ∀ z : ℤ, evalInt hK z = (G : ℤ) * evalInt g z := fun z ↦ by
    rw [← hGg_eq, evalInt_mul, evalInt_natCast]
  have hg_deg : (g : ℚ[X]).natDegree = d - 1 := by
    change (C (G : ℚ)⁻¹ * (hK : ℚ[X])).natDegree = d - 1
    rw [natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr hG_pos.ne')), hhK_deg]
  have hg_lc : 0 < (g : ℚ[X]).leadingCoeff := by
    rw [leadingCoeff, hg_deg]; change 0 < (C (G : ℚ)⁻¹ * (hK : ℚ[X])).coeff (d - 1)
    rw [coeff_C_mul, ← hhK_deg, coeff_natDegree, hhK_lc]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hG_pos)) hh_lc_pos
  have hg_gcd : intValuedGcd g = 1 := by
    apply Nat.eq_one_of_dvd_one
    have hdvd_hK : ((G * intValuedGcd g : ℕ) : ℤ) ∣ (intValuedGcd hK : ℤ) :=
      (dvd_intValuedGcd_iff hK _).mpr fun z ↦ by
        rw [Nat.cast_mul, heval_hK_g]
        exact mul_dvd_mul_left (G : ℤ) ((dvd_intValuedGcd_iff g (intValuedGcd g)).mp dvd_rfl z)
    rw [hhK_gcd, Int.ofNat_dvd] at hdvd_hK
    exact (Nat.mul_dvd_mul_iff_left hG_pos).mp (by simpa only [mul_one] using hdvd_hK)
  have hg_pos : ∀ j : ℕ, 0 < evalInt g j := fun j ↦ by
    have h1 := hhK_pos j; rw [heval_hK_g] at h1; exact pos_of_mul_pos_right h1 (by positivity)
  have hg_mono : StrictMono (fun j : ℕ ↦ evalInt g j) := fun i j hij ↦ by
    have hlt := hhK_mono hij; dsimp only at hlt ⊢; rw [heval_hK_g, heval_hK_g] at hlt
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  obtain ⟨N₀, L₀, C₁, _, hpref_L⟩ := exists_prefixSubsetSums_linear_bound
    (by omega) hg_lc hg_pos hg_mono (ih (d - 1) (by omega) (by omega) g hg_deg hg_lc hg_gcd 0)
  have hhK_a : ∀ j : ℕ, evalInt hK j = (G : ℤ) * (polyNatSeq g 0 j : ℤ) := fun j ↦ by
    rw [heval_hK_g, polyNatSeq_apply, Nat.cast_zero, zero_add, Int.toNat_of_nonneg (hg_pos j).le]
  let S_res : ℤ := ∑ i ∈ Finset.Ico j₁ M_res, evalInt f i
  let B_base : ℕ → ℤ := fun L ↦ ∑ j ∈ Finset.range L, evalInt f ((2 * K₀ + 2 * j : ℕ) : ℤ)
  let Low : ℕ → ℤ := fun L ↦ B_base L + S_res + (G : ℤ) * (N₀ : ℤ)
  let High : ℕ → ℤ := fun L ↦ B_base L + (∑ j ∈ Finset.range L, evalInt hK j) - (G : ℤ) * C₁
  let Q_sum : ℚ[X] := discreteIndefSum (hK : ℚ[X])
  let P_step : ℚ[X] := (f : ℚ[X]).comp (2 * X + C ((2 * K₀ : ℕ) : ℚ))
  have hhK_ne : (hK : ℚ[X]) ≠ 0 := by intro h0; rw [h0] at hhK_deg; simp at hhK_deg; omega
  have hQ_deg : Q_sum.natDegree = d := by rw [natDegree_discreteIndefSum hhK_ne, hhK_deg]; omega
  have hQ_lc : Q_sum.leadingCoeff = (3 / 2 : ℚ) * (2 : ℚ) ^ d * (f : ℚ[X]).leadingCoeff := by
    rw [leadingCoeff_discreteIndefSum hhK_ne, hhK_lc, hh_lc, hhK_deg,
      show ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) by exact_mod_cast Nat.sub_add_cancel (by omega)]
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd_ne]
  have hP_deg_lc := natDegree_and_leadingCoeff_comp_two_X_add_C (f : ℚ[X]) ((2 * K₀ : ℕ) : ℚ)
  have hP_deg : P_step.natDegree = d := hP_deg_lc.1.trans hdf
  have hP_lc : P_step.leadingCoeff = (2 : ℚ) ^ d * (f : ℚ[X]).leadingCoeff := by
    rw [hP_deg_lc.2, hdf, mul_comm]
  have hQP_coeff : (Q_sum - P_step).coeff d =
      (1 / 2 : ℚ) * (2 : ℚ) ^ d * (f : ℚ[X]).leadingCoeff := by
    rw [coeff_sub]
    rw [← hQ_deg, coeff_natDegree, hQ_deg]
    rw [← hP_deg, coeff_natDegree, hP_deg]
    rw [hQ_lc, hP_lc]
    ring
  have hQP_pos : 0 < (1 / 2 : ℚ) * (2 : ℚ) ^ d * (f : ℚ[X]).leadingCoeff := by positivity
  have hQP_deg : (Q_sum - P_step).natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero
      ((natDegree_sub_le Q_sum P_step).trans (max_le hQ_deg.le hP_deg.le))
      (by rw [hQP_coeff]; exact hQP_pos.ne')
  have hQP_lc : 0 < (Q_sum - P_step).leadingCoeff := by rwa [leadingCoeff, hQP_deg, hQP_coeff]
  obtain ⟨N_ov, hN_ov⟩ := exists_int_forall_ge_le_eval (by omega : 1 ≤ (Q_sum - P_step).natDegree)
    hQP_lc (((G : ℤ) * C₁ + S_res + (G : ℤ) * (N₀ : ℤ) : ℤ) : ℚ)
  let L₂ : ℕ := max L₀ N_ov.toNat
  have hoverlap : ∀ L ≥ L₂, Low (L + 1) ≤ High L := fun L hL ↦ by
    have hQL := hN_ov (L : ℤ)
      ((Int.self_le_toNat N_ov).trans (by exact_mod_cast (le_max_right _ _).trans hL))
    have hevalQ : Q_sum.eval (L : ℚ) = ((∑ j ∈ Finset.range L, evalInt hK j : ℤ) : ℚ) := by
      rw [← sum_range_eval_eq_eval_discreteIndefSum, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (ratCast_evalInt hK j).symm
    have hevalP : P_step.eval (L : ℚ) = (evalInt f ((2 * K₀ + 2 * L : ℕ) : ℤ) : ℚ) := by
      simp only [P_step, eval_comp, eval_add, eval_mul, eval_ofNat, eval_X, eval_C]
      rw [ratCast_evalInt]; congr 1; push_cast; ring
    rw [Int.cast_natCast, eval_sub, hevalQ, hevalP, ← Int.cast_sub] at hQL
    have hQLZ := Int.cast_le.mp hQL
    have hB_succ : B_base (L + 1) = B_base L + evalInt f ((2 * K₀ + 2 * L : ℕ) : ℤ) :=
      Finset.sum_range_succ _ L
    dsimp only [Low, High]; linarith
  have hcover : ∀ t n : ℕ, Low L₂ ≤ (n : ℤ) → (n : ℤ) ≤ High (L₂ + t) →
      n ∈ PaperLib.Nat.subsetSums (polyNatSeq f j₁) := fun t ↦ by
    induction t with
    | zero =>
      intro n hn_lo hn_hi
      exact parity_pair_subsetSums_interval hG_pos hj₁M (le_max_left _ _) hpos hres hhK_eval
        hhK_a hpref_L (le_max_left _ _) hn_lo hn_hi
    | succ t iht =>
      intro n hn_lo hn_hi
      by_cases hle : (n : ℤ) ≤ High (L₂ + t)
      · exact iht n hn_lo hle
      · have hov := hoverlap (L₂ + t) (by omega)
        rw [← Nat.add_assoc] at hn_hi
        exact parity_pair_subsetSums_interval hG_pos hj₁M (le_max_left _ _) hpos hres hhK_eval
          hhK_a hpref_L (by omega) (by linarith) hn_hi
  have hLow_growth : ∀ t : ℕ, Low L₂ + (t : ℤ) ≤ Low (L₂ + t) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t iht =>
      rw [← Nat.add_assoc]
      have hB_succ : B_base (L₂ + t + 1) =
          B_base (L₂ + t) + evalInt f ((2 * K₀ + 2 * (L₂ + t) : ℕ) : ℤ) := Finset.sum_range_succ _ _
      have hf_pos : 0 < evalInt f ((2 * K₀ + 2 * (L₂ + t) : ℕ) : ℤ) :=
        hpos _ (by have := le_max_left M_res M_h; omega)
      dsimp only [Low] at iht ⊢; push_cast; linarith
  refine PaperLib.Nat.isCompleteSeq_iff.mpr ⟨(Low L₂).toNat, fun n hn ↦ ?_⟩
  have hn_lo : Low L₂ ≤ (n : ℤ) := (Int.self_le_toNat _).trans (by exact_mod_cast hn)
  let t : ℕ := ((n : ℤ) - Low L₂).toNat
  have ht_cast : (t : ℤ) = (n : ℤ) - Low L₂ := Int.toNat_of_nonneg (by linarith)
  have h1 := hLow_growth (t + 1)
  rw [← Nat.add_assoc] at h1; push_cast at h1
  exact hcover t n hn_lo (by linarith [hoverlap (L₂ + t) (by omega)])

private lemma isCompleteSeq_polyNatSeq_of_pos_of_gcd_eq_one :
    ∀ d : ℕ, 1 ≤ d → ∀ f : intValued ℤ ℚ,
      (f : ℚ[X]).natDegree = d → 0 < (f : ℚ[X]).leadingCoeff → intValuedGcd f = 1 →
      ∀ j₀ : ℕ, PaperLib.Nat.IsCompleteSeq (polyNatSeq f j₀) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1 f hdf hlc hgcd j₀
    obtain ⟨M, hM_pos, _⟩ := exists_nat_strictMonoOn_evalInt (hdf ▸ hd1) hlc
    let j₁ : ℕ := max j₀ M
    have hj₁_pos : ∀ i : ℕ, j₁ ≤ i → 0 < evalInt f i :=
      fun i hi ↦ hM_pos (i : ℤ) (by have := le_max_right j₀ M; omega)
    have hcomp_j₁ : PaperLib.Nat.IsCompleteSeq (polyNatSeq f j₁) := by
      rcases eq_or_lt_of_le hd1 with rfl | hd2
      · exact isCompleteSeq_polyNatSeq_of_natDegree_eq_one hdf hlc hgcd hj₁_pos
      · exact isCompleteSeq_polyNatSeq_of_natDegree_ge_two hd2 ih hdf hlc hgcd hj₁_pos
    have hshift : (fun k ↦ polyNatSeq f j₀ (k + (j₁ - j₀))) = polyNatSeq f j₁ := by
      ext k; simp only [polyNatSeq_apply]; congr 2; have := le_max_left j₀ M; omega
    exact PaperLib.Nat.IsCompleteSeq.of_shift (m := j₁ - j₀) (hshift.symm ▸ hcomp_j₁)

/-- **Graham's Completeness Theorem (1964)**: for any integer-valued polynomial `f : intValued ℤ ℚ`
of degree at least `1` and any starting index `j₀ : ℕ`, the sequence `polyNatSeq f j₀` is complete
if and only if `(f : ℚ[X]).leadingCoeff > 0` and `intValuedGcd f = 1`. -/
theorem isCompleteSeq_polyNatSeq_iff {f : intValued ℤ ℚ} (hd : 1 ≤ (f : ℚ[X]).natDegree)
    (j₀ : ℕ) :
    PaperLib.Nat.IsCompleteSeq (polyNatSeq f j₀) ↔
      0 < (f : ℚ[X]).leadingCoeff ∧ intValuedGcd f = 1 := by
  constructor
  · intro hcomp
    obtain ⟨N₀, hN₀⟩ := PaperLib.Nat.isCompleteSeq_iff.mp hcomp
    have hf0 : (f : ℚ[X]) ≠ 0 := by intro h; simp [h] at hd
    have hlc_ne : (f : ℚ[X]).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
    refine ⟨?_, ?_⟩
    · by_contra! hle
      have hlt_lc : (f : ℚ[X]).leadingCoeff < 0 := lt_of_le_of_ne hle hlc_ne
      obtain ⟨N_neg, hN_neg⟩ := exists_int_forall_ge_eval_pos (p := -(f : ℚ[X]))
        (by rw [leadingCoeff_neg]; linarith)
      let K : ℕ := (N_neg - (j₀ : ℤ)).toNat
      have hzero_tail : ∀ k ≥ K, polyNatSeq f j₀ k = 0 := fun k hk ↦ by
        have hpos_neg := hN_neg ((j₀ : ℤ) + (k : ℤ)) (by
          have := Int.self_le_toNat (N_neg - (j₀ : ℤ))
          have : (K : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
          linarith)
        rw [eval_neg, ← ratCast_evalInt, Left.neg_pos_iff] at hpos_neg
        exact Int.toNat_of_nonpos (by exact_mod_cast hpos_neg.le)
      let S_max : ℕ := ∑ k ∈ Finset.range K, polyNatSeq f j₀ k
      obtain ⟨F, hF⟩ := PaperLib.Nat.mem_subsetSums_iff.mp
        (hN₀ (max N₀ (S_max + 1)) (le_max_left _ _))
      have hle_sum : ∑ k ∈ F, polyNatSeq f j₀ k ≤ S_max := by
        classical
        rw [← Finset.sum_subset (Finset.filter_subset (· < K) F) fun k hkF hnot ↦ by
          rw [Finset.mem_filter, not_and] at hnot
          exact hzero_tail k (Nat.le_of_not_lt (hnot hkF))]
        exact Finset.sum_le_sum_of_subset fun k hk ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      omega
    · apply Nat.eq_one_of_dvd_one
      have hdvd_term : ∀ k : ℕ, intValuedGcd f ∣ polyNatSeq f j₀ k := fun k ↦ by
        rw [polyNatSeq_apply]
        by_cases h0 : 0 ≤ evalInt f ((j₀ : ℤ) + (k : ℤ))
        · rw [← Int.ofNat_dvd, Int.toNat_of_nonneg h0]
          exact (dvd_intValuedGcd_iff f (intValuedGcd f)).mp dvd_rfl _
        · rw [Int.toNat_of_nonpos (le_of_not_ge h0)]; exact dvd_zero _
      obtain ⟨F₁, hF₁⟩ := PaperLib.Nat.mem_subsetSums_iff.mp (hN₀ N₀ le_rfl)
      obtain ⟨F₂, hF₂⟩ := PaperLib.Nat.mem_subsetSums_iff.mp (hN₀ (N₀ + 1) (Nat.le_succ N₀))
      have hd₁ : intValuedGcd f ∣ N₀ := hF₁ ▸ Finset.dvd_sum fun k _ ↦ hdvd_term k
      have hd₂ : intValuedGcd f ∣ N₀ + 1 := hF₂ ▸ Finset.dvd_sum fun k _ ↦ hdvd_term k
      simpa using Nat.dvd_sub hd₂ hd₁
  · rintro ⟨hlc, hgcd⟩
    exact isCompleteSeq_polyNatSeq_of_pos_of_gcd_eq_one (f : ℚ[X]).natDegree hd f rfl hlc hgcd j₀

/-- **Graham's Distinct-Value Completeness Criterion**: for any `f : intValued ℤ ℚ` that is
nonnegative on `{j : ℕ | j₀ ≤ j}`, `IsDistinctValueCompleteFrom f j₀` holds if and only if
`1 ≤ (f : ℚ[X]).natDegree`, `0 < (f : ℚ[X]).leadingCoeff`, and `intValuedGcd f = 1`. -/
theorem isDistinctValueCompleteFrom_iff {f : intValued ℤ ℚ} {j₀ : ℕ}
    (hnonneg : ∀ j : ℕ, j₀ ≤ j → 0 ≤ evalInt f j) :
    IsDistinctValueCompleteFrom f j₀ ↔
      1 ≤ (f : ℚ[X]).natDegree ∧ 0 < (f : ℚ[X]).leadingCoeff ∧ intValuedGcd f = 1 := by
  classical
  constructor
  · intro hdv
    obtain ⟨N₀, hN₀⟩ := isDistinctValueCompleteFrom_iff_exists.mp hdv
    have hd : 1 ≤ (f : ℚ[X]).natDegree := by
      by_contra! hlt
      have hd0 : (f : ℚ[X]).natDegree = 0 := by omega
      have hconst : ∀ j : ℕ, evalInt f j = evalInt f j₀ := fun j ↦
        Int.cast_injective (α := ℚ) (by
          rw [ratCast_evalInt, ratCast_evalInt, eq_C_of_natDegree_eq_zero hd0, eval_C, eval_C])
      let B : ℕ := max N₀ ((evalInt f j₀).toNat + 1)
      obtain ⟨V, hV_mem, hV_sum⟩ := hN₀ B (le_max_left _ _)
      have hV_sub : V ⊆ {evalInt f j₀} := fun v hv ↦ by
        obtain ⟨j, _, rfl⟩ := hV_mem v hv; exact Finset.mem_singleton.mpr (hconst j)
      have hle_sum : ∑ v ∈ V, v ≤ ∑ v ∈ ({evalInt f j₀} : Finset ℤ), v :=
        Finset.sum_le_sum_of_subset_of_nonneg hV_sub fun v hv _ ↦ by
          rw [Finset.mem_singleton.mp hv]; exact hnonneg j₀ le_rfl
      rw [hV_sum, Finset.sum_singleton] at hle_sum
      have h1 : (evalInt f j₀).toNat + 1 ≤ B := le_max_right _ _
      have h2 := Int.toNat_of_nonneg (hnonneg j₀ le_rfl)
      omega
    have hcomp : PaperLib.Nat.IsCompleteSeq (polyNatSeq f j₀) := by
      refine PaperLib.Nat.isCompleteSeq_iff.mpr ⟨N₀, fun n hn ↦ ?_⟩
      obtain ⟨V, hV_mem, hV_sum⟩ := hN₀ n hn
      let idx : ℤ → ℕ := fun v ↦ if hv : v ∈ V then Classical.choose (hV_mem v hv) else j₀
      have hidx_spec : ∀ v (hv : v ∈ V), j₀ ≤ idx v ∧ evalInt f (idx v) = v := fun v hv ↦ by
        simpa only [idx, dite_eq_left hv] using Classical.choose_spec (hV_mem v hv)
      refine mem_subsetSums_polyNatSeq_of_sum_evalInt hnonneg (F := V.image idx)
        (fun i hi ↦ by obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi; exact (hidx_spec v hv).1) ?_
      rw [Finset.sum_image fun v₁ hv₁ v₂ hv₂ heq ↦ by
        rw [← (hidx_spec v₁ hv₁).2, ← (hidx_spec v₂ hv₂).2, heq], ← hV_sum]
      exact Finset.sum_congr rfl fun v hv ↦ (hidx_spec v hv).2
    exact ⟨hd, (isCompleteSeq_polyNatSeq_iff hd j₀).mp hcomp⟩
  · rintro ⟨hd, hlc, hgcd⟩
    obtain ⟨M, hM_pos, hM_mono⟩ := exists_nat_strictMonoOn_evalInt hd hlc
    let j₁ : ℕ := max j₀ M
    obtain ⟨N₀, hN₀⟩ :=
      PaperLib.Nat.isCompleteSeq_iff.mp ((isCompleteSeq_polyNatSeq_iff hd j₁).mpr ⟨hlc, hgcd⟩)
    refine isDistinctValueCompleteFrom_iff_exists.mpr ⟨N₀, fun n hn ↦ ?_⟩
    obtain ⟨F, hF⟩ := PaperLib.Nat.mem_subsetSums_iff.mp (hN₀ n hn)
    refine ⟨F.image (fun k ↦ evalInt f ((j₁ + k : ℕ) : ℤ)), fun v hv ↦ ?_, ?_⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨j₁ + k, (le_max_left j₀ M).trans (Nat.le_add_right j₁ k), rfl⟩
    · have hinj : ∀ x ∈ F, ∀ y ∈ F,
          evalInt f ((j₁ + x : ℕ) : ℤ) = evalInt f ((j₁ + y : ℕ) : ℤ) → x = y := by
        intro x _ y _ heq
        have := le_max_right j₀ M
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hM_mono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
            (by omega : ((j₁ + x : ℕ) : ℤ) < ((j₁ + y : ℕ) : ℤ))).ne heq
        · exact (hM_mono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
            (by omega : ((j₁ + y : ℕ) : ℤ) < ((j₁ + x : ℕ) : ℤ))).ne heq.symm
      rw [Finset.sum_image hinj, ← hF, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpos_k := hM_pos ((j₁ + k : ℕ) : ℤ) (by have := le_max_right j₀ M; omega)
      rw [polyNatSeq_apply, ← Nat.cast_add, Int.toNat_of_nonneg hpos_k.le]

/-! ### 4. Canonical Families and Sharpness Witnesses -/

/-- The shifted monomial `(X + 1) ^ k` packaged as an integer-valued polynomial in
`intValued ℤ ℚ`. -/
@[expose] noncomputable def shiftedMonomialIntValued (k : ℕ) : intValued ℤ ℚ :=
  ⟨(X + 1) ^ k,
    (intValued ℤ ℚ).pow_mem ((intValued ℤ ℚ).add_mem X_mem_intValued (intValued ℤ ℚ).one_mem) k⟩

/-- Definitional unfolding of `PaperLib.Polynomial.shiftedMonomialIntValued`. -/
theorem shiftedMonomialIntValued_def (k : ℕ) :
    shiftedMonomialIntValued k = ⟨(X + 1) ^ k,
      (intValued ℤ ℚ).pow_mem
        ((intValued ℤ ℚ).add_mem X_mem_intValued (intValued ℤ ℚ).one_mem) k⟩ :=
  rfl

@[simp] theorem coe_shiftedMonomialIntValued (k : ℕ) :
    ((shiftedMonomialIntValued k : intValued ℤ ℚ) : ℚ[X]) = (X + 1) ^ k := rfl

@[simp, grind =] theorem evalInt_shiftedMonomialIntValued (k : ℕ) (z : ℤ) :
    evalInt (shiftedMonomialIntValued k) z = (z + 1) ^ k := by
  apply Int.cast_injective (α := ℚ)
  rw [ratCast_evalInt, coe_shiftedMonomialIntValued, eval_pow, eval_add, eval_X, eval_one]
  push_cast; rfl

@[simp] theorem intValuedGcd_shiftedMonomialIntValued (k : ℕ) :
    intValuedGcd (shiftedMonomialIntValued k) = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← Int.ofNat_dvd, Nat.cast_one]
  simpa using (dvd_intValuedGcd_iff (shiftedMonomialIntValued k)
    (intValuedGcd (shiftedMonomialIntValued k))).mp dvd_rfl 0

/-- For every exponent `k ≥ 1` and starting index `j₀ : ℕ`, the shifted `k`-th power sequence
`n ↦ (j₀ + n + 1) ^ k` (`polyNatSeq (shiftedMonomialIntValued k) j₀`) is complete. -/
theorem isCompleteSeq_polyNatSeq_shiftedMonomialIntValued {k : ℕ} (hk : 1 ≤ k) (j₀ : ℕ) :
    PaperLib.Nat.IsCompleteSeq (polyNatSeq (shiftedMonomialIntValued k) j₀) := by
  have hd : 1 ≤ (shiftedMonomialIntValued k : ℚ[X]).natDegree := by
    rw [coe_shiftedMonomialIntValued, ← C_1, natDegree_pow_X_add_C]; exact hk
  rw [isCompleteSeq_polyNatSeq_iff hd]
  refine ⟨?_, intValuedGcd_shiftedMonomialIntValued k⟩
  rw [coe_shiftedMonomialIntValued, ← C_1, leadingCoeff_pow_X_add_C]; exact zero_lt_one

/-- For every `k ≥ 1` and `j₀ : ℕ`, `shiftedMonomialIntValued k` is distinct-value complete from
`j₀`. -/
theorem isDistinctValueCompleteFrom_shiftedMonomialIntValued {k : ℕ} (hk : 1 ≤ k) (j₀ : ℕ) :
    IsDistinctValueCompleteFrom (shiftedMonomialIntValued k) j₀ := by
  have hd : 1 ≤ (shiftedMonomialIntValued k : ℚ[X]).natDegree := by
    rw [coe_shiftedMonomialIntValued, ← C_1, natDegree_pow_X_add_C]; exact hk
  rw [isDistinctValueCompleteFrom_iff fun j _ ↦ by
    rw [evalInt_shiftedMonomialIntValued]; positivity]
  exact ⟨hd, (isCompleteSeq_polyNatSeq_iff hd j₀).mp
    (isCompleteSeq_polyNatSeq_shiftedMonomialIntValued hk j₀)⟩

private lemma ringChoose_X_add_natCast_eq_comp (k : ℕ) :
    (Ring.choose (X : ℚ[X]) k).comp (X + C (k : ℚ)) = Ring.choose (X + C (k : ℚ)) k := by
  simpa only [coe_compRingHom_apply, X_comp, add_comp, C_comp] using
    Ring.map_choose (compRingHom (X + C (k : ℚ))) (X : ℚ[X]) k

/-- The shifted binomial polynomial `Ring.choose (X + k) k` packaged in `intValued ℤ ℚ`. -/
@[expose] noncomputable def shiftedBinomialIntValued (k : ℕ) : intValued ℤ ℚ :=
  ⟨Ring.choose (X + C (k : ℚ)) k, by
    have hcomp : (Ring.choose (X : ℚ[X]) k).comp (X + C (k : ℚ)) = Ring.choose (X + C (k : ℚ)) k :=
      by simpa only [coe_compRingHom_apply, X_comp, add_comp, C_comp] using
        Ring.map_choose (compRingHom (X + C (k : ℚ))) (X : ℚ[X]) k
    rw [← hcomp]
    simpa only [eq_intCast, Int.cast_natCast] using
      comp_X_add_C_algebraMap_mem_intValued (ringChoose_X_mem_intValued_int ℚ k) (k : ℤ)⟩

/-- Definitional unfolding of `PaperLib.Polynomial.shiftedBinomialIntValued`. -/
theorem shiftedBinomialIntValued_def (k : ℕ) :
    shiftedBinomialIntValued k = ⟨Ring.choose (X + C (k : ℚ)) k,
      (shiftedBinomialIntValued k).2⟩ := rfl

@[simp] theorem coe_shiftedBinomialIntValued (k : ℕ) :
    ((shiftedBinomialIntValued k : intValued ℤ ℚ) : ℚ[X]) = Ring.choose (X + C (k : ℚ)) k := rfl

/-- Evaluating `shiftedBinomialIntValued k` at `(z : ℤ)` gives `Ring.choose (z + k) k`. -/
theorem evalInt_shiftedBinomialIntValued (k : ℕ) (z : ℤ) :
    evalInt (shiftedBinomialIntValued k) z = Ring.choose (z + (k : ℤ)) k := by
  apply Int.cast_injective (α := ℚ)
  rw [ratCast_evalInt, coe_shiftedBinomialIntValued, ← ringChoose_X_add_natCast_eq_comp,
    eval_comp, eval_add, eval_X, eval_C, ← Int.cast_natCast k, ← Int.cast_add,
    eval_intCast_ringChoose_X]

@[simp, grind =] theorem evalInt_shiftedBinomialIntValued_natCast (k j : ℕ) :
    evalInt (shiftedBinomialIntValued k) (j : ℤ) = (Nat.choose (j + k) k : ℤ) := by
  rw [evalInt_shiftedBinomialIntValued, ← Nat.cast_add, Ring.choose_natCast]

@[simp] theorem intValuedGcd_shiftedBinomialIntValued (k : ℕ) :
    intValuedGcd (shiftedBinomialIntValued k) = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← Int.ofNat_dvd, Nat.cast_one]
  have hd := (dvd_intValuedGcd_iff (shiftedBinomialIntValued k)
    (intValuedGcd (shiftedBinomialIntValued k))).mp dvd_rfl ((0 : ℕ) : ℤ)
  rw [evalInt_shiftedBinomialIntValued_natCast, zero_add, Nat.choose_self] at hd
  simpa using hd

/-- For every `k ≥ 1` and starting index `j₀ : ℕ`, the shifted binomial sequence
`n ↦ Nat.choose (j₀ + n + k) k` (`polyNatSeq (shiftedBinomialIntValued k) j₀`) is complete. -/
theorem isCompleteSeq_polyNatSeq_shiftedBinomialIntValued {k : ℕ} (hk : 1 ≤ k) (j₀ : ℕ) :
    PaperLib.Nat.IsCompleteSeq (polyNatSeq (shiftedBinomialIntValued k) j₀) := by
  have hd : 1 ≤ (shiftedBinomialIntValued k : ℚ[X]).natDegree := by
    rw [coe_shiftedBinomialIntValued, ← ringChoose_X_add_natCast_eq_comp, natDegree_comp,
      TauCeti.natDegree_ringChoose_X, natDegree_X_add_C, mul_one]; exact hk
  rw [isCompleteSeq_polyNatSeq_iff hd]
  refine ⟨?_, intValuedGcd_shiftedBinomialIntValued k⟩
  rw [coe_shiftedBinomialIntValued, ← ringChoose_X_add_natCast_eq_comp,
    leadingCoeff_comp (by rw [natDegree_X_add_C]; omega), leadingCoeff_X_add_C, one_pow, mul_one,
    TauCeti.leadingCoeff_ringChoose_X, Algebra.algebraMap_self, RingHom.id_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))

/-- For every `k ≥ 1` and `j₀ : ℕ`, `shiftedBinomialIntValued k` is distinct-value complete from
`j₀`. -/
theorem isDistinctValueCompleteFrom_shiftedBinomialIntValued {k : ℕ} (hk : 1 ≤ k) (j₀ : ℕ) :
    IsDistinctValueCompleteFrom (shiftedBinomialIntValued k) j₀ := by
  have hd : 1 ≤ (shiftedBinomialIntValued k : ℚ[X]).natDegree := by
    rw [coe_shiftedBinomialIntValued, ← ringChoose_X_add_natCast_eq_comp, natDegree_comp,
      TauCeti.natDegree_ringChoose_X, natDegree_X_add_C, mul_one]; exact hk
  rw [isDistinctValueCompleteFrom_iff fun j _ ↦ by
    rw [evalInt_shiftedBinomialIntValued_natCast]; positivity]
  exact ⟨hd, (isCompleteSeq_polyNatSeq_iff hd j₀).mp
    (isCompleteSeq_polyNatSeq_shiftedBinomialIntValued hk j₀)⟩

/-- The oblong polynomial `X * (X + 1)` in `intValued ℤ ℚ`, serving as a sharpness counterexample
for the `intValuedGcd f = 1` hypothesis in Graham's theorem (`deg = 2`, `lc = 1`, `gcd = 2`). -/
@[expose] noncomputable def oblongIntValued : intValued ℤ ℚ :=
  ⟨X * (X + 1), (intValued ℤ ℚ).mul_mem X_mem_intValued
    ((intValued ℤ ℚ).add_mem X_mem_intValued (intValued ℤ ℚ).one_mem)⟩

/-- Definitional unfolding of `PaperLib.Polynomial.oblongIntValued`. -/
theorem oblongIntValued_def :
    oblongIntValued = ⟨X * (X + 1), (intValued ℤ ℚ).mul_mem X_mem_intValued
      ((intValued ℤ ℚ).add_mem X_mem_intValued (intValued ℤ ℚ).one_mem)⟩ := rfl

@[simp] theorem coe_oblongIntValued :
    ((oblongIntValued : intValued ℤ ℚ) : ℚ[X]) = X * (X + 1) := rfl

@[simp, grind =] theorem evalInt_oblongIntValued (z : ℤ) :
    evalInt oblongIntValued z = z * (z + 1) := by
  apply Int.cast_injective (α := ℚ)
  rw [ratCast_evalInt, coe_oblongIntValued, eval_mul, eval_add, eval_X, eval_one]
  push_cast; rfl

/-- The degree of `oblongIntValued` is `2`. -/
theorem natDegree_coe_oblongIntValued : (oblongIntValued : ℚ[X]).natDegree = 2 := by
  rw [coe_oblongIntValued, ← C_1, natDegree_mul X_ne_zero (X_add_C_ne_zero 1), natDegree_X,
    natDegree_X_add_C]

/-- The leading coefficient of `oblongIntValued` is `1`. -/
theorem leadingCoeff_coe_oblongIntValued : (oblongIntValued : ℚ[X]).leadingCoeff = 1 := by
  rw [coe_oblongIntValued, ← C_1, leadingCoeff_mul, leadingCoeff_X, leadingCoeff_X_add_C, mul_one]

@[simp] theorem intValuedGcd_oblongIntValued : intValuedGcd oblongIntValued = 2 := by
  apply Nat.dvd_antisymm
  · rw [← Int.ofNat_dvd]
    simpa using (dvd_intValuedGcd_iff oblongIntValued (intValuedGcd oblongIntValued)).mp dvd_rfl 1
  · rw [← Int.ofNat_dvd, dvd_intValuedGcd_iff]
    intro z; rw [evalInt_oblongIntValued]
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hz) _
    · refine dvd_mul_of_dvd_right ⟨(z + 1) / 2, ?_⟩ _
      have := Int.emod_add_mul_ediv (z + 1) 2; omega

/-- Sharpness witness for Graham's theorem: `X * (X + 1)` has degree `2` and leading coefficient `1`
but `intValuedGcd = 2`, so `polyNatSeq oblongIntValued j₀` is not complete for any `j₀ : ℕ` (in
particular at `j₀ = 0`). -/
theorem not_isCompleteSeq_polyNatSeq_oblongIntValued (j₀ : ℕ) :
    ¬ PaperLib.Nat.IsCompleteSeq (polyNatSeq oblongIntValued j₀) := by
  have hd : 1 ≤ (oblongIntValued : ℚ[X]).natDegree := by rw [natDegree_coe_oblongIntValued]; omega
  rw [isCompleteSeq_polyNatSeq_iff hd]
  simp

end PaperLib.Polynomial
