module

public import PaperLib.NumberTheory.BernoulliPolynomial.DiscreteAntidifference
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Discrete Pearson Equations, Shift Calculus, and Generalized Structure Equations

This module develops the algebraic theory of discrete Pearson functionals on univariate polynomial
rings and their generalized structure equations:

1. **Shift and forward-difference algebra calculus**: the $R$-algebra endomorphism
   `PaperLib.Polynomial.shiftAlgHom` sending $p(X) \mapsto p(X + 1)$, its inverse equivalence
   `PaperLib.Polynomial.shiftAlgEquiv`, product rule and degree-drop estimates for
   `Polynomial.fwdDiffLinearMap`, and degree/leading-coefficient preservation under shifts.
2. **Descending Pochhammer / falling-factorial calculus**: degree-indexed basis property
   `PaperLib.Polynomial.isDegreeIndexedFamily_descPochhammer`, shift and forward-difference
   identities, additive translation `PaperLib.Polynomial.descPochhammer_add`, and the
   falling-factorial linearization formula `PaperLib.Polynomial.descPochhammer_mul_eq_sum_min`.
3. **Monic orthogonal expansions and three-term recurrence**: Fourier expansion
   `PaperLib.Polynomial.orthoExpansion_eq_sum`, uniqueness of monic orthogonal polynomial families
   `PaperLib.Polynomial.IsOrthogonalFamily.unique_of_monic`, and the monic three-term recurrence
   with coefficients `PaperLib.Polynomial.orthoRecBeta` and `PaperLib.Polynomial.orthoRecGamma`.
4. **Discrete Pearson equation and generalized structure equations**: the predicate
   `PaperLib.Polynomial.IsDiscretePearsonFunctional`, semiclassical class
   `PaperLib.Polynomial.discreteSemiclassicalClass`, structure coefficients
   `PaperLib.Polynomial.structureCoeff`, banded structure equations
   `PaperLib.Polynomial.structureEquation_of_isDiscretePearsonFunctional` and
   `PaperLib.Polynomial.structureEquation_Icc_int_of_isDiscretePearsonFunctional`, boundary
   evaluations, and the structure-coefficient recurrence.
5. **Charlier polynomials and examples over `ℚ`**: the Charlier moment functional
   `PaperLib.Polynomial.charlierMomentFunctional` and monic Charlier polynomials
   `PaperLib.Polynomial.monicCharlierPoly`, proving full orthogonality, the discrete Pearson
   equation of class `0`, concrete `n = 1` structure coefficients, and a non-Pearson example for
   the constant-one moment functional.

## Main declarations

* `PaperLib.Polynomial.shiftAlgHom`, `PaperLib.Polynomial.shiftAlgEquiv`,
  `PaperLib.Polynomial.fwdDiffLinearMap_mul`,
  `PaperLib.Polynomial.fwdDiffLinearMap_degree_lt_of_degree_le`,
  `PaperLib.Polynomial.fwdDiffLinearMap_degree_lt`,
  `PaperLib.Polynomial.degree_shiftAlgHom`, `PaperLib.Polynomial.leadingCoeff_shiftAlgHom`,
  `PaperLib.Polynomial.monic_shiftAlgHom`.
* `PaperLib.Polynomial.isDegreeIndexedFamily_descPochhammer`,
  `PaperLib.Polynomial.shiftAlgHom_descPochhammer_succ`,
  `PaperLib.Polynomial.fwdDiffLinearMap_descPochhammer_succ`,
  `PaperLib.Polynomial.fwdDiffLinearMap_descPochhammer`,
  `PaperLib.Polynomial.descPochhammer_add`, `PaperLib.Polynomial.descPochhammer_add_eval`,
  `PaperLib.Polynomial.descPochhammer_mul_eq_sum_min`,
  `PaperLib.Polynomial.eval_descPochhammer_mul_eq_sum_min`.
* `PaperLib.Polynomial.orthoExpansion_eq_sum`,
  `PaperLib.Polynomial.IsOrthogonalFamily.unique_of_monic`,
  `PaperLib.Polynomial.orthoRecBeta`, `PaperLib.Polynomial.orthoRecGamma`,
  `PaperLib.Polynomial.X_mul_eq_threeTerm_of_isOrthogonalFamily`,
  `PaperLib.Polynomial.X_mul_succ_eq_threeTerm_of_isOrthogonalFamily`.
* `PaperLib.Polynomial.IsDiscretePearsonFunctional`,
  `PaperLib.Polynomial.isDiscretePearsonFunctional_iff_fwdDiff`,
  `PaperLib.Polynomial.discreteSemiclassicalClass`, `PaperLib.Polynomial.structureCoeff`,
  `PaperLib.Polynomial.structureCoeffTerm`,
  `PaperLib.Polynomial.structureEquation_of_isDiscretePearsonFunctional`,
  `PaperLib.Polynomial.structureEquation_Icc_int_of_isDiscretePearsonFunctional`,
  `PaperLib.Polynomial.structureCoeff_top_eq`, `PaperLib.Polynomial.structureCoeff_top`,
  `PaperLib.Polynomial.structureCoeff_bot`, `PaperLib.Polynomial.structureCoeff_recurrence`.
* `PaperLib.Polynomial.charlierMomentFunctional`,
  `PaperLib.Polynomial.isDiscretePearsonFunctional_charlierMomentFunctional`,
  `PaperLib.Polynomial.monicCharlierPoly`, `PaperLib.Polynomial.charlierTestPoly`,
  `PaperLib.Polynomial.isOrthogonalFamily_charlierTestPoly`,
  `PaperLib.Polynomial.structureCoeff_charlierTestPoly_one`,
  `PaperLib.Polynomial.structureEquation_charlierTestPoly_one`,
  `PaperLib.Polynomial.not_isDiscretePearsonFunctional_const_one`.
-/

public section

open Polynomial
namespace PaperLib.Polynomial

section ShiftAndDifference

section Semiring

variable {R : Type*} [CommSemiring R]

/-- The $R$-algebra endomorphism $S : R[X] \to_R R[X]$ sending $p(X)$ to $p(X + 1)$. -/
@[expose] noncomputable def shiftAlgHom : R[X] →ₐ[R] R[X] where
  toFun p := p.comp (X + 1)
  map_one' := one_comp
  map_mul' _ _ := mul_comp _ _ _
  map_zero' := zero_comp
  map_add' _ _ := add_comp
  commutes' _ := by simp [algebraMap_eq]

@[simp, grind =] theorem shiftAlgHom_apply (p : R[X]) : shiftAlgHom p = p.comp (X + 1) := rfl

@[grind =] theorem shiftAlgHom_X : shiftAlgHom (X : R[X]) = X + 1 := by simp

@[grind =] theorem shiftAlgHom_C (c : R) : shiftAlgHom (C c) = C c := by simp

/-- Evaluating `shiftAlgHom p` at `x : R` equals `p.eval (x + 1)`. -/
theorem eval_shiftAlgHom (p : R[X]) (x : R) : (shiftAlgHom p).eval x = p.eval (x + 1) := by
  simp

/-- Evaluating `shiftAlgHom p` via `aeval a` inside an $R$-algebra equals `aeval (a + 1) p`. -/
theorem aeval_shiftAlgHom {A : Type*} [Semiring A] [Algebra R A] (p : R[X]) (a : A) :
    aeval a (shiftAlgHom p) = aeval (a + 1) p := by
  rw [shiftAlgHom_apply, aeval_comp, map_add, aeval_X, map_one]

end Semiring

variable {R : Type*} [CommRing R]

/-- The unit-shift $R$-algebra automorphism $p(X) \mapsto p(X + 1)$ with inverse
$p(X) \mapsto p(X - 1)$. -/
@[expose] noncomputable def shiftAlgEquiv : R[X] ≃ₐ[R] R[X] where
  toFun p := p.comp (X + 1)
  invFun p := p.comp (X - 1)
  left_inv p := by
    dsimp only
    rw [comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X]
  right_inv p := by
    dsimp only
    rw [comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X]
  map_mul' _ _ := mul_comp _ _ _
  map_add' _ _ := add_comp
  commutes' _ := by simp [algebraMap_eq]

@[simp, grind =] theorem shiftAlgEquiv_apply (p : R[X]) : shiftAlgEquiv p = p.comp (X + 1) := rfl

@[simp, grind =] theorem shiftAlgEquiv_symm_apply (p : R[X]) :
    shiftAlgEquiv.symm p = p.comp (X - 1) := rfl

/-- The underlying `AlgHom` of `shiftAlgEquiv` coincides with `shiftAlgHom`. -/
theorem toAlgHom_shiftAlgEquiv : (shiftAlgEquiv (R := R)).toAlgHom = shiftAlgHom := rfl

/-- Pointwise equality between `shiftAlgEquiv` and `shiftAlgHom`. -/
theorem shiftAlgEquiv_eq_shiftAlgHom (p : R[X]) : shiftAlgEquiv p = shiftAlgHom p := rfl

/-- Applying `shiftAlgHom` after `shiftAlgEquiv.symm` recovers the input polynomial. -/
theorem shiftAlgHom_comp_shiftAlgEquiv_symm (p : R[X]) :
    shiftAlgHom (shiftAlgEquiv.symm p) = p :=
  shiftAlgEquiv.right_inv p

/-- Applying `shiftAlgEquiv.symm` after `shiftAlgHom` recovers the input polynomial. -/
theorem shiftAlgEquiv_symm_comp_shiftAlgHom (p : R[X]) :
    shiftAlgEquiv.symm (shiftAlgHom p) = p :=
  shiftAlgEquiv.left_inv p

/-- Evaluating `shiftAlgEquiv.symm p` at `x : R` equals `p.eval (x - 1)`. -/
theorem eval_shiftAlgEquiv_symm (p : R[X]) (x : R) :
    (shiftAlgEquiv.symm p).eval x = p.eval (x - 1) := by
  simp

/-- Pointwise relation between `fwdDiffLinearMap` and `shiftAlgHom`: $\Delta p = S p - p$. -/
theorem fwdDiffLinearMap_eq_shiftAlgHom_sub (p : R[X]) :
    fwdDiffLinearMap p = shiftAlgHom p - p := by
  rw [fwdDiffLinearMap_apply, shiftAlgHom_apply]

/-- Linear-map equality $\Delta = S - \mathrm{id}$ on $R[X]$. -/
theorem fwdDiffLinearMap_eq_shiftAlgHom_toLinearMap_sub :
    (fwdDiffLinearMap (R := R)) = shiftAlgHom.toLinearMap - LinearMap.id :=
  LinearMap.ext fwdDiffLinearMap_eq_shiftAlgHom_sub

/-- Pointwise relation expressing $S$ in terms of $\Delta$: $S p = p + \Delta p$. -/
theorem shiftAlgHom_eq_add_fwdDiffLinearMap (p : R[X]) :
    shiftAlgHom p = p + fwdDiffLinearMap p := by
  rw [fwdDiffLinearMap_eq_shiftAlgHom_sub]; ring

/-- Discrete product rule for `fwdDiffLinearMap`:
$\Delta(p q) = (\Delta p) q + (S p)(\Delta q)$. -/
theorem fwdDiffLinearMap_mul (p q : R[X]) :
    fwdDiffLinearMap (p * q) = fwdDiffLinearMap p * q + shiftAlgHom p * fwdDiffLinearMap q := by
  rw [fwdDiffLinearMap_eq_shiftAlgHom_sub, map_mul, fwdDiffLinearMap_eq_shiftAlgHom_sub,
    fwdDiffLinearMap_eq_shiftAlgHom_sub]
  ring

/-- Binomial expansion of $\Delta(X^k) = (X + 1)^k - X^k$ over any commutative ring. -/
theorem fwdDiffLinearMap_X_pow (k : ℕ) :
    fwdDiffLinearMap (X ^ k : R[X]) = ∑ j ∈ Finset.range k, C (k.choose j : R) * X ^ j := by
  rw [fwdDiffLinearMap_apply, pow_comp, X_comp, add_pow, Finset.sum_range_succ, Nat.choose_self,
    Nat.cast_one, tsub_self, pow_zero, mul_one, mul_one, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, C_eq_natCast, mul_comm]

/-- If $p \in R[X]$ has degree at most $n$, then $\Delta p$ has degree strictly less than $n$. -/
theorem fwdDiffLinearMap_degree_lt_of_degree_le {p : R[X]} {n : ℕ}
    (hp : p.degree ≤ (n : WithBot ℕ)) : (fwdDiffLinearMap p).degree < (n : WithBot ℕ) := by
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (natDegree_le_of_degree_le hp)), map_sum]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk ↦ ?_)
  rw [Finset.mem_range_succ_iff] at hk
  rw [← smul_eq_C_mul, map_smul, fwdDiffLinearMap_X_pow]
  refine (degree_smul_le _ _).trans_lt ((degree_sum_le _ _).trans_lt ?_)
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact (degree_C_mul_X_pow_le j (k.choose j : R)).trans_lt
    (WithBot.coe_lt_coe.mpr (hj.trans_le hk))

/-- Every nonzero polynomial $p \in R[X]$ satisfies $\deg(\Delta p) < \deg p$. -/
theorem fwdDiffLinearMap_degree_lt {p : R[X]} (hp : p ≠ 0) :
    (fwdDiffLinearMap p).degree < p.degree := by
  rw [degree_eq_natDegree hp]
  exact fwdDiffLinearMap_degree_lt_of_degree_le degree_le_natDegree

/-- Shifting preserves degree over any commutative ring: $\deg(S p) = \deg p$. -/
theorem degree_shiftAlgHom (p : R[X]) : (shiftAlgHom p).degree = p.degree := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [shiftAlgHom_eq_add_fwdDiffLinearMap, degree_add_eq_left_of_degree_lt
      (fwdDiffLinearMap_degree_lt hp)]

/-- Shifting preserves the leading coefficient over any commutative ring. -/
theorem leadingCoeff_shiftAlgHom (p : R[X]) : (shiftAlgHom p).leadingCoeff = p.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [shiftAlgHom_eq_add_fwdDiffLinearMap, add_comm,
      leadingCoeff_add_of_degree_lt (fwdDiffLinearMap_degree_lt hp)]

/-- Inverse shifting $p(X - 1)$ preserves degree over any commutative ring. -/
theorem degree_shiftAlgEquiv_symm (p : R[X]) : (shiftAlgEquiv.symm p).degree = p.degree := by
  rw [← degree_shiftAlgHom, shiftAlgHom_comp_shiftAlgEquiv_symm]

/-- Inverse shifting $p(X - 1)$ preserves the leading coefficient over any commutative ring. -/
theorem leadingCoeff_shiftAlgEquiv_symm (p : R[X]) :
    (shiftAlgEquiv.symm p).leadingCoeff = p.leadingCoeff := by
  rw [← leadingCoeff_shiftAlgHom, shiftAlgHom_comp_shiftAlgEquiv_symm]

/-- Shifting preserves monicity over any commutative ring. -/
theorem monic_shiftAlgHom {p : R[X]} (hp : p.Monic) : (shiftAlgHom p).Monic := by
  rw [Monic, leadingCoeff_shiftAlgHom, hp.leadingCoeff]

section CharZero

variable [NoZeroDivisors R] [CharZero R]

private lemma fwdDiffLinearMap_of_degree_eq_succ {p : R[X]} {n : ℕ}
    (hp : p.degree = ((n + 1 : ℕ) : WithBot ℕ)) :
    (fwdDiffLinearMap p).degree = (n : WithBot ℕ) ∧
      (fwdDiffLinearMap p).leadingCoeff = ((n : R) + 1) * p.leadingCoeff := by
  have hp0 : p ≠ 0 := degree_ne_bot.mp (by rw [hp]; exact WithBot.coe_ne_bot)
  let top : R[X] := C p.leadingCoeff * X ^ (n + 1)
  let tail : R[X] := p - top
  have htop_deg : top.degree = ((n + 1 : ℕ) : WithBot ℕ) :=
    degree_C_mul_X_pow (n + 1) (leadingCoeff_ne_zero.mpr hp0)
  have htop_lc : top.leadingCoeff = p.leadingCoeff := leadingCoeff_C_mul_X_pow _ _
  have htail_lt : tail.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [← hp]
    exact degree_sub_lt_left (hp.trans htop_deg.symm) hp0 htop_lc.symm
  have htail_le : tail.degree ≤ (n : WithBot ℕ) := by
    rcases eq_or_ne tail 0 with h0 | hne
    · simp [h0]
    · have hlt : tail.natDegree < n + 1 := (natDegree_lt_iff_degree_lt hne).mpr htail_lt
      exact degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hlt))
  have hΔtail : (fwdDiffLinearMap tail).degree < (n : WithBot ℕ) :=
    fwdDiffLinearMap_degree_lt_of_degree_le htail_le
  have hΔtop :
      fwdDiffLinearMap top =
        C (((n : R) + 1) * p.leadingCoeff) * X ^ n +
          C p.leadingCoeff * ∑ j ∈ Finset.range n, C ((n + 1).choose j : R) * X ^ j := by
    have htop_smul : top = p.leadingCoeff • X ^ (n + 1) := by rw [smul_eq_C_mul]
    rw [htop_smul, map_smul, fwdDiffLinearMap_X_pow, Finset.sum_range_succ,
      Nat.choose_succ_self_right, smul_add, smul_eq_C_mul, smul_eq_C_mul, add_comm]
    congr 1
    rw [← mul_assoc, ← C_mul, Nat.cast_add, Nat.cast_one, mul_comm p.leadingCoeff]
  have hr_lt :
      (C p.leadingCoeff * ∑ j ∈ Finset.range n, C ((n + 1).choose j : R) * X ^ j).degree <
        (n : WithBot ℕ) := by
    rw [← smul_eq_C_mul]
    refine (degree_smul_le _ _).trans_lt ((degree_sum_le _ _).trans_lt ?_)
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj ↦ ?_
    exact (degree_C_mul_X_pow_le j ((n + 1).choose j : R)).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  have hcoeff_ne : ((n : R) + 1) * p.leadingCoeff ≠ 0 := by
    refine mul_ne_zero ?_ (leadingCoeff_ne_zero.mpr hp0)
    exact_mod_cast Nat.succ_ne_zero n
  have hlead_deg :
      (C (((n : R) + 1) * p.leadingCoeff) * X ^ n).degree = (n : WithBot ℕ) :=
    degree_C_mul_X_pow n hcoeff_ne
  have hp_split : p = top + tail := (add_sub_cancel top p).symm
  have hΔp_eq :
      fwdDiffLinearMap p =
        C (((n : R) + 1) * p.leadingCoeff) * X ^ n +
          (C p.leadingCoeff * ∑ j ∈ Finset.range n, C ((n + 1).choose j : R) * X ^ j +
            fwdDiffLinearMap tail) := by
    conv_lhs => rw [hp_split]
    rw [map_add, hΔtop]; ring
  have hrem_lt :
      (C p.leadingCoeff * ∑ j ∈ Finset.range n, C ((n + 1).choose j : R) * X ^ j +
        fwdDiffLinearMap tail).degree <
        (C (((n : R) + 1) * p.leadingCoeff) * X ^ n).degree := by
    rw [hlead_deg]
    exact (degree_add_le _ _).trans_lt (max_lt hr_lt hΔtail)
  rw [hΔp_eq]
  refine ⟨(degree_add_eq_left_of_degree_lt hrem_lt).trans hlead_deg, ?_⟩
  rw [add_comm, leadingCoeff_add_of_degree_lt hrem_lt, leadingCoeff_C_mul_X_pow]

/-- In a characteristic-zero domain, $\Delta$ lowers exact degree $n + 1$ to $n$. -/
theorem degree_fwdDiffLinearMap_of_degree_eq_succ {p : R[X]} {n : ℕ}
    (hp : p.degree = ((n + 1 : ℕ) : WithBot ℕ)) :
    (fwdDiffLinearMap p).degree = (n : WithBot ℕ) :=
  (fwdDiffLinearMap_of_degree_eq_succ hp).1

/-- In a characteristic-zero domain, $\mathrm{lc}(\Delta p) = (n + 1)\,\mathrm{lc}(p)$ when
$\deg p = n + 1$. -/
theorem leadingCoeff_fwdDiffLinearMap_of_degree_eq_succ {p : R[X]} {n : ℕ}
    (hp : p.degree = ((n + 1 : ℕ) : WithBot ℕ)) :
    (fwdDiffLinearMap p).leadingCoeff = ((n : R) + 1) * p.leadingCoeff :=
  (fwdDiffLinearMap_of_degree_eq_succ hp).2

end CharZero

end ShiftAndDifference

section DescendingPochhammer

private lemma monic_descPochhammer_aux {R : Type*} [Ring R] (k : ℕ) :
    (descPochhammer R k).Monic := by
  induction k with
  | zero =>
    rw [descPochhammer_zero]
    exact monic_one
  | succ k ih =>
    rw [descPochhammer_succ_right, ← C_eq_natCast]
    exact ih.mul (monic_X_sub_C (k : R))

private lemma natDegree_descPochhammer_aux {R : Type*} [Ring R] [Nontrivial R] (k : ℕ) :
    (descPochhammer R k).natDegree = k := by
  induction k with
  | zero => rw [descPochhammer_zero, natDegree_one]
  | succ k ih =>
    rw [descPochhammer_succ_right, ← C_eq_natCast,
      (monic_descPochhammer_aux k).natDegree_mul (monic_X_sub_C (k : R)), ih, natDegree_X_sub_C]

/-- Over any nontrivial ring, the descending Pochhammer polynomials form a degree-indexed
family. -/
theorem isDegreeIndexedFamily_descPochhammer {R : Type*} [Ring R] [Nontrivial R] :
    IsDegreeIndexedFamily (descPochhammer R) :=
  fun k ↦ ⟨natDegree_descPochhammer_aux k, (monic_descPochhammer_aux k).ne_zero⟩

variable {R : Type*} [CommRing R]

/-- Shifting a degree `n + 1` descending Pochhammer polynomial strips off its top factor `X + 1`. -/
theorem shiftAlgHom_descPochhammer_succ (n : ℕ) :
    shiftAlgHom (descPochhammer R (n + 1)) = (X + 1) * descPochhammer R n := by
  rw [shiftAlgHom_apply, descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp, X_comp,
    one_comp, add_sub_cancel_right, comp_X]

/-- Forward difference of `descPochhammer R (n + 1)` equals `(n + 1) • descPochhammer R n`. -/
theorem fwdDiffLinearMap_descPochhammer_succ (n : ℕ) :
    fwdDiffLinearMap (descPochhammer R (n + 1)) = ((n : R) + 1) • descPochhammer R n := by
  rw [fwdDiffLinearMap_eq_shiftAlgHom_sub, shiftAlgHom_descPochhammer_succ,
    descPochhammer_succ_right, smul_eq_C_mul, C_add, C_eq_natCast, C_1]
  ring

/-- Forward difference of `descPochhammer R n` for arbitrary `n : ℕ`. -/
theorem fwdDiffLinearMap_descPochhammer (n : ℕ) :
    fwdDiffLinearMap (descPochhammer R n) = (n : R) • descPochhammer R (n - 1) := by
  cases n with
  | zero => simp
  | succ m => simpa [Nat.cast_add, Nat.cast_one] using fwdDiffLinearMap_descPochhammer_succ m

/-- Additive translation identity for descending Pochhammer polynomials:
$X^{\underline{n+m}} = X^{\underline{n}} \cdot (X - n)^{\underline{m}}$. -/
theorem descPochhammer_add (n m : ℕ) :
    descPochhammer R (n + m) = descPochhammer R n * (descPochhammer R m).comp (X - C (n : R)) := by
  rw [C_eq_natCast, descPochhammer_mul]

/-- Evaluation form of the additive translation identity for descending Pochhammer polynomials. -/
theorem descPochhammer_add_eval (n m : ℕ) (x : R) :
    (descPochhammer R (n + m)).eval x =
      (descPochhammer R n).eval x * (descPochhammer R m).eval (x - (n : R)) := by
  rw [descPochhammer_add, eval_mul, eval_comp, eval_sub, eval_X, eval_C]

private lemma descPochhammer_mul_eq_sum_min_aux (n m : ℕ) :
    descPochhammer R n * descPochhammer R m =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k * m.choose k * k.factorial : R) • descPochhammer R (n + m - k) := by
  induction m with
  | zero =>
    rw [descPochhammer_zero, mul_one, Finset.sum_range_succ']
    have hzero :
        ∑ k ∈ Finset.range n,
          (n.choose (k + 1) * Nat.choose 0 (k + 1) * (k + 1).factorial : R) •
            descPochhammer R (n + 0 - (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [Nat.choose_zero_succ]
    rw [hzero, zero_add]
    simp
  | succ m ih =>
    rw [descPochhammer_succ_right, ← mul_assoc, ih, Finset.sum_mul]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k * m.choose k * k.factorial : R) • descPochhammer R (n + m - k)) *
            (X - (m : R[X])) =
          (∑ k ∈ Finset.range (n + 1),
            (n.choose k * m.choose k * k.factorial : R) •
              descPochhammer R (n + (m + 1) - k)) +
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k * m.choose k * k.factorial * (n - k : ℕ) : R) •
              descPochhammer R (n + m - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range_succ_iff] at hk
      have hsub : (X - (m : R[X])) =
          (X - ((n + m - k : ℕ) : R[X])) + ((n - k : ℕ) : R[X]) := by
        have hnat : (n + m - k : ℕ) = (n - k : ℕ) + m := by omega
        rw [hnat, Nat.cast_add]; ring
      rw [smul_mul_assoc, hsub, mul_add, ← descPochhammer_succ_right,
        show n + m - k + 1 = n + (m + 1) - k by omega, smul_add,
        mul_comm (descPochhammer R (n + m - k)) ((n - k : ℕ) : R[X]),
        ← C_eq_natCast, ← smul_eq_C_mul, smul_smul]
    rw [hstep, Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n, Nat.sub_self,
      Nat.cast_zero, mul_zero, zero_smul, add_zero]
    have hshift :
        ∑ k ∈ Finset.range n,
          (n.choose k * m.choose k * k.factorial * (n - k : ℕ) : R) •
            descPochhammer R (n + m - k) =
          ∑ k ∈ Finset.range n,
            (n.choose (k + 1) * m.choose k * (k + 1).factorial : R) •
              descPochhammer R (n + (m + 1) - (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hchoose :
          n.choose k * m.choose k * k.factorial * (n - k) =
            n.choose (k + 1) * m.choose k * (k + 1).factorial := by
        rw [Nat.factorial_succ]
        calc
          n.choose k * m.choose k * k.factorial * (n - k)
              = (n.choose k * (n - k)) * m.choose k * k.factorial := by ring
          _ = (n.choose (k + 1) * (k + 1)) * m.choose k * k.factorial := by
              rw [Nat.choose_succ_right_eq]
          _ = n.choose (k + 1) * m.choose k * ((k + 1) * k.factorial) := by ring
      rw [show n + m - k = n + (m + 1) - (k + 1) by omega]
      congr 1
      simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hchoose
    rw [hshift, add_right_comm, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ' _ n]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul]
      congr 1
      have hpascal :
          n.choose (k + 1) * m.choose (k + 1) * (k + 1).factorial +
              n.choose (k + 1) * m.choose k * (k + 1).factorial =
            n.choose (k + 1) * (m + 1).choose (k + 1) * (k + 1).factorial := by
        rw [Nat.choose_succ_succ', Nat.mul_add, Nat.add_mul, Nat.add_comm]
      simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hpascal
    · simp

/-- Linearization identity for the product of two descending Pochhammer polynomials over any
commutative ring:
$X^{\underline{n}} X^{\underline{m}} = \sum_{k=0}^{\min(n,m)} \binom{n}{k}\binom{m}{k} k!\,
X^{\underline{n+m-k}}$. -/
theorem descPochhammer_mul_eq_sum_min (n m : ℕ) :
    descPochhammer R n * descPochhammer R m =
      ∑ k ∈ Finset.range (min n m + 1),
        (n.choose k * m.choose k * k.factorial : R) • descPochhammer R (n + m - k) := by
  rw [descPochhammer_mul_eq_sum_min_aux]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left n m))) ?_
  intro k hk hkn
  rw [Finset.mem_range_succ_iff] at hk
  rw [Finset.mem_range_succ_iff, not_le] at hkn
  have hmk : m < k := by omega
  simp [Nat.choose_eq_zero_of_lt hmk]

/-- Pointwise evaluation form of `PaperLib.Polynomial.descPochhammer_mul_eq_sum_min`. -/
theorem eval_descPochhammer_mul_eq_sum_min (n m : ℕ) (x : R) :
    (descPochhammer R n).eval x * (descPochhammer R m).eval x =
      ∑ k ∈ Finset.range (min n m + 1),
        (n.choose k * m.choose k * k.factorial : R) * (descPochhammer R (n + m - k)).eval x := by
  have h := congrArg (eval x) (descPochhammer_mul_eq_sum_min (R := R) n m)
  simpa [eval_finsetSum, eval_mul, eval_smul, smul_eq_mul] using h

end DescendingPochhammer

section OrthogonalExpansion

variable {K : Type*} [Field K]

private lemma exists_coeffs_of_degree_lt {P : ℕ → K[X]}
    (hdeg : ∀ j, (P j).natDegree = j ∧ P j ≠ 0) {d : ℕ} {q : K[X]}
    (hq : q.degree < (d : WithBot ℕ)) :
    ∃ c : ℕ → K, q = ∑ j ∈ Finset.range d, C (c j) * P j := by
  let S : Polynomial.Sequence K :=
    { elems' := P
      degree_eq' := fun j ↦ (degree_eq_natDegree (hdeg j).2).trans (congrArg Nat.cast (hdeg j).1) }
  have hmem : q ∈ Submodule.span K (S '' Set.Iio d) := by
    rw [S.span_degreeLT fun j _ ↦ (leadingCoeff_ne_zero.mpr (hdeg j).2).isUnit, mem_degreeLT]
    exact hq
  refine Submodule.span_induction (fun r hr ↦ ?_) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨fun j ↦ c₁ j + c₂ j, by
      rw [hc₁, hc₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [C_add, add_mul]⟩)
    (fun a _ _ ⟨c, hc⟩ ↦ ⟨fun j ↦ a * c j, by
      rw [hc, smul_eq_C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [C_mul, mul_assoc]⟩) hmem
  rcases hr with ⟨j, hj, rfl⟩
  rw [Set.mem_Iio] at hj
  refine ⟨fun i ↦ if i = j then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single j]
  · simp [S]
  · intro i _ hij; simp [hij]
  · intro hjn; exact False.elim (hjn (Finset.mem_range.mpr hj))

/-- Fourier expansion of any polynomial $q \in K[X]$ with $\deg q < d$ in a formal orthogonal
polynomial family `P`:
$q = \sum_{j=0}^{d-1} \frac{L(q P_j)}{L(P_j^2)} P_j$. -/
theorem orthoExpansion_eq_sum {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) {d : ℕ} {q : K[X]} (hq : q.degree < (d : WithBot ℕ)) :
    q = ∑ j ∈ Finset.range d, C (L (q * P j) / L (P j ^ 2)) * P j := by
  obtain ⟨c, rfl⟩ := exists_coeffs_of_degree_lt (fun j ↦ ⟨hP.natDegree_eq j, hP.ne_zero j⟩) hq
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hinner :
      L ((∑ j ∈ Finset.range d, C (c j) * P j) * P i) = c i * L (P i ^ 2) := by
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single i]
    · rw [← smul_eq_C_mul, smul_mul_assoc, map_smul, smul_eq_mul, sq]
    · intro j _ hji
      rw [← smul_eq_C_mul, smul_mul_assoc, map_smul, hP.apply_mul_eq_zero hji, smul_zero]
    · intro hin; exact False.elim (hin hi)
  rw [hinner, mul_div_cancel_right₀ _ (hP.apply_sq_ne_zero i)]

/-- Uniqueness of a monic formal orthogonal polynomial family for a given linear functional `L`. -/
theorem IsOrthogonalFamily.unique_of_monic {L : K[X] →ₗ[K] K} {P Q : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) (hQ : IsOrthogonalFamily L Q)
    (hPm : ∀ n, (P n).Monic) (hQm : ∀ n, (Q n).Monic) : P = Q := by
  funext n
  have hdiff_lt : (P n - Q n).degree < (n : WithBot ℕ) := by
    rw [← hQ.degree_eq n]
    exact degree_sub_lt_right (by rw [hP.degree_eq, hQ.degree_eq]) (hQ.ne_zero n)
      (by rw [(hPm n).leadingCoeff, (hQm n).leadingCoeff])
  have hcoeff : ∀ j ∈ Finset.range n, L ((P n - Q n) * Q j) = 0 := fun j hj ↦ by
    have hj_lt : j < n := Finset.mem_range.mp hj
    have h1 : L (P n * Q j) = 0 :=
      hP.apply_mul_eq_zero_of_degree_lt (by rw [hQ.degree_eq]; exact_mod_cast hj_lt)
    rw [sub_mul, map_sub, h1, hQ.apply_mul_eq_zero hj_lt.ne', sub_self]
  have hexp := orthoExpansion_eq_sum hQ hdiff_lt
  rw [Finset.sum_eq_zero (fun j hj ↦ by rw [hcoeff j hj, zero_div, C_0, zero_mul])] at hexp
  exact sub_eq_zero.mp hexp

/-- Diagonal three-term recurrence coefficient $\beta_n = L(X P_n^2) / L(P_n^2)$. -/
@[expose] noncomputable def orthoRecBeta (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) : K :=
  L (X * P n ^ 2) / L (P n ^ 2)

/-- Explicit definition of `PaperLib.Polynomial.orthoRecBeta`. -/
theorem orthoRecBeta_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) :
    orthoRecBeta L P n = L (X * P n ^ 2) / L (P n ^ 2) := rfl

/-- At `n = 0`, any formal orthogonal family has $\beta_0 = L(X) / L(1)$. -/
theorem orthoRecBeta_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} (hP : IsOrthogonalFamily L P) :
    orthoRecBeta L P 0 = L X / L 1 := by
  have hP0 : P 0 = C ((P 0).coeff 0) := eq_C_of_natDegree_eq_zero (hP.natDegree_eq 0)
  have hc0 : (P 0).coeff 0 ≠ 0 := by
    intro h0
    apply hP.ne_zero 0
    rw [hP0, h0, C_0]
  have hc2 : (P 0).coeff 0 ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hnum : L (X * P 0 ^ 2) = (P 0).coeff 0 ^ 2 * L X := by
    conv_lhs => rw [hP0]
    rw [← C_pow, mul_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hden : L (P 0 ^ 2) = (P 0).coeff 0 ^ 2 * L 1 := by
    conv_lhs => rw [hP0]
    rw [← C_pow, ← mul_one (C ((P 0).coeff 0 ^ 2)), ← smul_eq_C_mul, map_smul, smul_eq_mul]
  rw [orthoRecBeta_def, hnum, hden, mul_div_mul_left _ _ hc2]

/-- Off-diagonal three-term recurrence coefficient $\gamma_n = L(P_n^2) / L(P_{n-1}^2)$ for
$n \ge 1$, and $\gamma_0 = 0$. -/
@[expose] noncomputable def orthoRecGamma (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) : K :=
  if n = 0 then 0 else L (P n ^ 2) / L (P (n - 1) ^ 2)

/-- Explicit definition of `PaperLib.Polynomial.orthoRecGamma`. -/
theorem orthoRecGamma_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) :
    orthoRecGamma L P n = if n = 0 then 0 else L (P n ^ 2) / L (P (n - 1) ^ 2) := rfl

@[simp, grind =] theorem orthoRecGamma_zero (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) :
    orthoRecGamma L P 0 = 0 := ite_eq_left rfl

@[simp, grind =] theorem orthoRecGamma_succ (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (n : ℕ) :
    orthoRecGamma L P (n + 1) = L (P (n + 1) ^ 2) / L (P n ^ 2) := by
  simp [orthoRecGamma_def]

/-- For every $n \neq 0$, $\gamma_n \neq 0$ for a formal orthogonal family. -/
theorem orthoRecGamma_ne_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) {n : ℕ} (hn : n ≠ 0) : orthoRecGamma L P n ≠ 0 := by
  rw [orthoRecGamma_def, ite_eq_right hn]
  exact div_ne_zero (hP.apply_sq_ne_zero n) (hP.apply_sq_ne_zero (n - 1))

/-- For a monic formal orthogonal family and $n \neq 0$,
$\gamma_n = L(X P_n P_{n-1}) / L(P_{n-1}^2)$. -/
theorem orthoRecGamma_eq_apply_X_mul_div {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) (hPm : ∀ k, (P k).Monic) {n : ℕ} (hn : n ≠ 0) :
    orthoRecGamma L P n = L (X * P n * P (n - 1)) / L (P (n - 1) ^ 2) := by
  rw [orthoRecGamma_def, ite_eq_right hn]
  have hXP : (X * P (n - 1) - P n).degree < (n : WithBot ℕ) := by
    have hdeg_xp : (X * P (n - 1)).degree = (n : WithBot ℕ) := by
      rw [degree_mul, degree_X, hP.degree_eq (n - 1)]
      norm_cast
      omega
    rw [← hP.degree_eq n]
    exact degree_sub_lt_right (by rw [hdeg_xp, hP.degree_eq]) (hP.ne_zero n)
      (by rw [(monic_X.mul (hPm (n - 1))).leadingCoeff, (hPm n).leadingCoeff])
  have hzero : L (P n * (X * P (n - 1) - P n)) = 0 := hP.apply_mul_eq_zero_of_degree_lt hXP
  have heq : L (P n ^ 2) = L (X * P n * P (n - 1)) := by
    rw [mul_sub, map_sub, ← sq, sub_eq_zero] at hzero
    simpa [mul_left_comm, mul_comm] using hzero.symm
  rw [heq]

/-- Base three-term relation at `n = 0`: $X P_0 = P_1 + \beta_0 P_0$. -/
theorem X_mul_zero_eq_of_isOrthogonalFamily {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) (hPm : ∀ k, (P k).Monic) :
    X * P 0 = P 1 + C (orthoRecBeta L P 0) * P 0 := by
  have hdeg : (X * P 0 - P 1).degree < ((1 : ℕ) : WithBot ℕ) := by
    have hdeg_xp : (X * P 0).degree = ((1 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X, hP.degree_eq 0, Nat.cast_zero, add_zero, Nat.cast_one]
    rw [← hP.degree_eq 1]
    exact degree_sub_lt_right (by rw [hdeg_xp, hP.degree_eq]) (hP.ne_zero 1)
      (by rw [(monic_X.mul (hPm 0)).leadingCoeff, (hPm 1).leadingCoeff])
  have hexp := orthoExpansion_eq_sum hP hdeg
  rw [Finset.sum_range_one, sub_mul, map_sub, hP.apply_mul_eq_zero (by decide : 1 ≠ 0), sub_zero,
    show X * P 0 * P 0 = X * P 0 ^ 2 by ring, ← orthoRecBeta_def] at hexp
  exact sub_eq_iff_eq_add'.mp hexp

/-- Monic three-term recurrence for all $n \in \mathbb{N}$:
$X P_n = P_{n+1} + \beta_n P_n + \gamma_n P_{n-1}$. -/
theorem X_mul_eq_threeTerm_of_isOrthogonalFamily {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) (hPm : ∀ k, (P k).Monic) (n : ℕ) :
    X * P n = P (n + 1) + C (orthoRecBeta L P n) * P n + C (orthoRecGamma L P n) * P (n - 1) := by
  cases n with
  | zero =>
    rw [orthoRecGamma_zero, C_0, zero_mul, add_zero]
    exact X_mul_zero_eq_of_isOrthogonalFamily hP hPm
  | succ m =>
    have hdeg : (X * P (m + 1) - P (m + 2)).degree < ((m + 2 : ℕ) : WithBot ℕ) := by
      have hdeg_xp : (X * P (m + 1)).degree = ((m + 2 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_X, hP.degree_eq (m + 1)]
        norm_cast; ring
      rw [← hP.degree_eq (m + 2)]
      exact degree_sub_lt_right (by rw [hdeg_xp, hP.degree_eq]) (hP.ne_zero (m + 2))
        (by rw [(monic_X.mul (hPm (m + 1))).leadingCoeff, (hPm (m + 2)).leadingCoeff])
    have hexp := orthoExpansion_eq_sum hP hdeg
    have hlow : ∀ j ∈ Finset.range m,
        C (L ((X * P (m + 1) - P (m + 2)) * P j) / L (P j ^ 2)) * P j = 0 := fun j hj ↦ by
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hXj_lt : (X * P j).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_X, hP.degree_eq j]
        norm_cast; omega
      have h1 : L (X * P (m + 1) * P j) = 0 := by
        rw [show X * P (m + 1) * P j = P (m + 1) * (X * P j) by ring]
        exact hP.apply_mul_eq_zero_of_degree_lt hXj_lt
      have h2 : L (P (m + 2) * P j) = 0 := hP.apply_mul_eq_zero (by omega)
      rw [sub_mul, map_sub, h1, h2, sub_self, zero_div, C_0, zero_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero hlow, zero_add] at hexp
    have htop_c :
        L ((X * P (m + 1) - P (m + 2)) * P (m + 1)) / L (P (m + 1) ^ 2) =
          orthoRecBeta L P (m + 1) := by
      rw [sub_mul, map_sub, hP.apply_mul_eq_zero (by omega), sub_zero,
        show X * P (m + 1) * P (m + 1) = X * P (m + 1) ^ 2 by ring, orthoRecBeta_def]
    have hbot_c :
        L ((X * P (m + 1) - P (m + 2)) * P m) / L (P m ^ 2) = orthoRecGamma L P (m + 1) := by
      rw [sub_mul, map_sub, hP.apply_mul_eq_zero (by omega), sub_zero,
        orthoRecGamma_eq_apply_X_mul_div hP hPm m.add_one_ne_zero, Nat.add_sub_cancel]
    rw [htop_c, hbot_c] at hexp
    rw [Nat.add_sub_cancel]
    linear_combination hexp

/-- Successor-indexed form of the monic three-term recurrence:
$X P_{n+1} = P_{n+2} + \beta_{n+1} P_{n+1} + \gamma_{n+1} P_n$. -/
theorem X_mul_succ_eq_threeTerm_of_isOrthogonalFamily {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) (hPm : ∀ k, (P k).Monic) (n : ℕ) :
    X * P (n + 1) =
      P (n + 2) + C (orthoRecBeta L P (n + 1)) * P (n + 1) +
        C (orthoRecGamma L P (n + 1)) * P n := by
  simpa using X_mul_eq_threeTerm_of_isOrthogonalFamily hP hPm (n + 1)

end OrthogonalExpansion

section DiscretePearson

section Ring

variable {R : Type*} [CommRing R]

/-- A linear functional $L : R[X] \to R$ satisfies the *discrete Pearson equation* with weight
polynomials $(\varphi, \psi)$ if $L(\psi \cdot S p) = L(\varphi \cdot p)$ for all $p \in R[X]$. -/
@[expose] def IsDiscretePearsonFunctional (L : R[X] →ₗ[R] R) (φ ψ : R[X]) : Prop :=
  ∀ p : R[X], L (ψ * shiftAlgHom p) = L (φ * p)

/-- Explicit definition of `PaperLib.Polynomial.IsDiscretePearsonFunctional`. -/
theorem isDiscretePearsonFunctional_def (L : R[X] →ₗ[R] R) (φ ψ : R[X]) :
    IsDiscretePearsonFunctional L φ ψ = ∀ p : R[X], L (ψ * shiftAlgHom p) = L (φ * p) := rfl

theorem isDiscretePearsonFunctional_iff {L : R[X] →ₗ[R] R} {φ ψ : R[X]} :
    IsDiscretePearsonFunctional L φ ψ ↔ ∀ p : R[X], L (ψ * shiftAlgHom p) = L (φ * p) := Iff.rfl

/-- Equivalent forward-difference formulation of the discrete Pearson equation:
$L(\psi \cdot \Delta p) = L((\varphi - \psi) \cdot p)$ for all $p \in R[X]$. -/
theorem isDiscretePearsonFunctional_iff_fwdDiff {L : R[X] →ₗ[R] R} {φ ψ : R[X]} :
    IsDiscretePearsonFunctional L φ ψ ↔
      ∀ p : R[X], L (ψ * fwdDiffLinearMap p) = L ((φ - ψ) * p) := by
  rw [isDiscretePearsonFunctional_iff]
  constructor
  · intro h p
    rw [fwdDiffLinearMap_eq_shiftAlgHom_sub, mul_sub, map_sub, h p, sub_mul, map_sub]
  · intro h p
    have hp := h p
    rw [fwdDiffLinearMap_eq_shiftAlgHom_sub, mul_sub, map_sub, sub_mul, map_sub] at hp
    exact sub_left_inj.mp hp

/-- Scaling a discrete Pearson functional preserves the discrete Pearson equation. -/
theorem IsDiscretePearsonFunctional.smul {L : R[X] →ₗ[R] R} {φ ψ : R[X]}
    (h : IsDiscretePearsonFunctional L φ ψ) (c : R) :
    IsDiscretePearsonFunctional (c • L) φ ψ := fun p ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, h p]

/-- The semiclassical class $s(\varphi, \psi) = \max(\deg(\varphi - \psi) - 1, \deg \varphi - 2)$
in $\mathrm{WithBot}\,\mathbb{Z}$. -/
@[expose] noncomputable def discreteSemiclassicalClass (φ ψ : R[X]) : WithBot ℤ :=
  max ((φ - ψ).degree.map fun n : ℕ ↦ (n : ℤ) - 1) (φ.degree.map fun n : ℕ ↦ (n : ℤ) - 2)

/-- Explicit definition of `PaperLib.Polynomial.discreteSemiclassicalClass`. -/
theorem discreteSemiclassicalClass_def (φ ψ : R[X]) :
    discreteSemiclassicalClass φ ψ =
      max ((φ - ψ).degree.map fun n : ℕ ↦ (n : ℤ) - 1)
        (φ.degree.map fun n : ℕ ↦ (n : ℤ) - 2) := rfl

/-- Evaluation formula for `PaperLib.Polynomial.discreteSemiclassicalClass`. -/
theorem discreteSemiclassicalClass_apply (φ ψ : R[X]) :
    discreteSemiclassicalClass φ ψ =
      max ((φ - ψ).degree.map fun n : ℕ ↦ (n : ℤ) - 1)
        (φ.degree.map fun n : ℕ ↦ (n : ℤ) - 2) := rfl

/-- Exact computation of `discreteSemiclassicalClass φ ψ` from exact degrees of `φ - ψ` and `φ`. -/
theorem discreteSemiclassicalClass_eq_max_of_degree_eq {φ ψ : R[X]} {m r : ℕ}
    (hm : (φ - ψ).degree = (m : WithBot ℕ)) (hr : φ.degree = (r : WithBot ℕ)) :
    discreteSemiclassicalClass φ ψ = (max ((m : ℤ) - 1) ((r : ℤ) - 2) : ℤ) := by
  rw [discreteSemiclassicalClass_def, hm, hr]
  rfl

/-- Degree bound for `discreteSemiclassicalClass φ ψ`: if $\deg(\varphi - \psi) \le s + 1$ and
$\deg \varphi \le s + 2$, then $s(\varphi, \psi) \le s$. -/
theorem discreteSemiclassicalClass_le_of_degree_le {φ ψ : R[X]} {s : ℕ}
    (h1 : (φ - ψ).degree ≤ ((s + 1 : ℕ) : WithBot ℕ))
    (h2 : φ.degree ≤ ((s + 2 : ℕ) : WithBot ℕ)) :
    discreteSemiclassicalClass φ ψ ≤ (s : ℤ) := by
  rw [discreteSemiclassicalClass_def]
  refine max_le ?_ ?_
  · have hm1 : Monotone (fun n : ℕ ↦ (n : ℤ) - 1) :=
      fun a b hab ↦ Int.sub_le_sub_right (Int.ofNat_le.mpr hab) 1
    refine (hm1.withBot_map h1).trans ?_
    change ((((s + 1 : ℕ) : ℤ) - 1 : ℤ) : WithBot ℤ) ≤ ((s : ℤ) : WithBot ℤ)
    exact WithBot.coe_le_coe.mpr (by omega)
  · have hm2 : Monotone (fun n : ℕ ↦ (n : ℤ) - 2) :=
      fun a b hab ↦ Int.sub_le_sub_right (Int.ofNat_le.mpr hab) 2
    refine (hm2.withBot_map h2).trans ?_
    change ((((s + 2 : ℕ) : ℤ) - 2 : ℤ) : WithBot ℤ) ≤ ((s : ℤ) : WithBot ℤ)
    exact WithBot.coe_le_coe.mpr (by omega)

/-- Over any nontrivial commutative ring, the Charlier pair `(X, C a)` has semiclassical class
`0`. -/
theorem discreteSemiclassicalClass_X_C [Nontrivial R] (a : R) :
    discreteSemiclassicalClass (X : R[X]) (C a) = (0 : ℤ) := by
  rw [discreteSemiclassicalClass_eq_max_of_degree_eq (m := 1) (r := 1)
    (by simp) (by simp)]
  norm_num

end Ring

section StructureEquations

variable {K : Type*} [Field K]

/-- Structure coefficient $c_{n,k}$ expanding $\psi \cdot S P_n$ in the orthogonal basis `P`,
indexed by relative offset $k \in \mathbb{Z}$ (zero when $(n : \mathbb{Z}) + k < 0$). -/
@[expose] noncomputable def structureCoeff (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (ψ : K[X])
    (n : ℕ) (k : ℤ) : K :=
  if 0 ≤ (n : ℤ) + k then
    L (ψ * shiftAlgHom (P n) * P ((n : ℤ) + k).toNat) / L (P ((n : ℤ) + k).toNat ^ 2)
  else 0

/-- Explicit definition of `PaperLib.Polynomial.structureCoeff`. -/
theorem structureCoeff_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (ψ : K[X])
    (n : ℕ) (k : ℤ) :
    structureCoeff L P ψ n k =
      if 0 ≤ (n : ℤ) + k then
        L (ψ * shiftAlgHom (P n) * P ((n : ℤ) + k).toNat) / L (P ((n : ℤ) + k).toNat ^ 2)
      else 0 := rfl

/-- Polynomial summand $c_{n,k} P_{n+k}$ when $n + k \ge 0$, and $0$ otherwise. -/
@[expose] noncomputable def structureCoeffTerm (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (ψ : K[X])
    (n : ℕ) (k : ℤ) : K[X] :=
  if 0 ≤ (n : ℤ) + k then
    C (structureCoeff L P ψ n k) * P ((n : ℤ) + k).toNat
  else 0

/-- Explicit definition of `PaperLib.Polynomial.structureCoeffTerm`. -/
theorem structureCoeffTerm_def (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (ψ : K[X])
    (n : ℕ) (k : ℤ) :
    structureCoeffTerm L P ψ n k =
      if 0 ≤ (n : ℤ) + k then
        C (structureCoeff L P ψ n k) * P ((n : ℤ) + k).toNat
      else 0 := rfl

/-- If `(n : ℤ) + k < 0`, then `structureCoeff L P ψ n k = 0`. -/
theorem structureCoeff_eq_zero_of_add_neg (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (ψ : K[X])
    {n : ℕ} {k : ℤ} (hk : (n : ℤ) + k < 0) :
    structureCoeff L P ψ n k = 0 := by
  rw [structureCoeff_def, ite_eq_right (not_le.mpr hk)]

/-- If `(m : ℤ) = (n : ℤ) + k`, then `structureCoeff L P ψ n k` equals the normalized inner
product `L (ψ * shiftAlgHom (P n) * P m) / L (P m ^ 2)`. -/
theorem structureCoeff_of_eq (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (ψ : K[X])
    {n m : ℕ} {k : ℤ} (hmk : (m : ℤ) = (n : ℤ) + k) :
    structureCoeff L P ψ n k = L (ψ * shiftAlgHom (P n) * P m) / L (P m ^ 2) := by
  rw [structureCoeff_def, ← hmk, ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast]

/-- If `(n : ℤ) + k < 0`, then `structureCoeffTerm L P ψ n k = 0`. -/
theorem structureCoeffTerm_eq_zero_of_add_neg (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (ψ : K[X])
    {n : ℕ} {k : ℤ} (hk : (n : ℤ) + k < 0) :
    structureCoeffTerm L P ψ n k = 0 := by
  rw [structureCoeffTerm_def, ite_eq_right (not_le.mpr hk)]

/-- If `(m : ℤ) = (n : ℤ) + k`, then
`structureCoeffTerm L P ψ n k = C (structureCoeff L P ψ n k) * P m`. -/
theorem structureCoeffTerm_of_eq (L : K[X] →ₗ[K] K) (P : ℕ → K[X]) (ψ : K[X])
    {n m : ℕ} {k : ℤ} (hmk : (m : ℤ) = (n : ℤ) + k) :
    structureCoeffTerm L P ψ n k = C (structureCoeff L P ψ n k) * P m := by
  rw [structureCoeffTerm_def, ← hmk, ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast]

/-- Upper band vanishing: if `ψ.degree ≤ t` and `t < k`, then `structureCoeff L P ψ n k = 0`. -/
theorem structureCoeff_eq_zero_of_gt {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) {ψ : K[X]} {t : ℕ} (hψ : ψ.degree ≤ (t : WithBot ℕ))
    {n : ℕ} {k : ℤ} (hk : (t : ℤ) < k) :
    structureCoeff L P ψ n k = 0 := by
  have hnonneg : 0 ≤ (n : ℤ) + k := by omega
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnonneg
  have hdeg : (ψ * shiftAlgHom (P n)).degree < (m : WithBot ℕ) := by
    refine (degree_mul_le _ _).trans_lt ?_
    rw [degree_shiftAlgHom, hP.degree_eq n]
    refine (add_le_add hψ le_rfl).trans_lt ?_
    exact_mod_cast (by omega : t + n < m)
  rw [structureCoeff_of_eq L P ψ hm.symm, mul_comm (ψ * shiftAlgHom (P n)) (P m),
    hP.apply_mul_eq_zero_of_degree_lt hdeg, zero_div]

/-- Lower band vanishing: if `L` is `(φ, ψ)`-discrete-Pearson, `φ.degree ≤ r`, and `k < -r`,
then `structureCoeff L P ψ n k = 0`. -/
theorem structureCoeff_eq_zero_of_lt_neg {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    {φ ψ : K[X]} (hP : IsOrthogonalFamily L P) (hPear : IsDiscretePearsonFunctional L φ ψ)
    {r : ℕ} (hφ : φ.degree ≤ (r : WithBot ℕ)) {n : ℕ} {k : ℤ} (hk : k < -(r : ℤ)) :
    structureCoeff L P ψ n k = 0 := by
  by_cases hneg : (n : ℤ) + k < 0
  · exact structureCoeff_eq_zero_of_add_neg L P ψ hneg
  · have hnonneg : 0 ≤ (n : ℤ) + k := not_lt.mp hneg
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnonneg
    have hnum : L (ψ * shiftAlgHom (P n) * P m) = 0 := by
      have hrewrite :
          ψ * shiftAlgHom (P n) * P m = ψ * shiftAlgHom (P n * shiftAlgEquiv.symm (P m)) := by
        rw [map_mul, shiftAlgHom_comp_shiftAlgEquiv_symm, mul_assoc]
      have hdeg : (φ * shiftAlgEquiv.symm (P m)).degree < (n : WithBot ℕ) := by
        refine (degree_mul_le _ _).trans_lt ?_
        rw [degree_shiftAlgEquiv_symm, hP.degree_eq m]
        refine (add_le_add hφ le_rfl).trans_lt ?_
        exact_mod_cast (by omega : r + m < n)
      rw [hrewrite, hPear _,
        show φ * (P n * shiftAlgEquiv.symm (P m)) = P n * (φ * shiftAlgEquiv.symm (P m)) by ring]
      exact hP.apply_mul_eq_zero_of_degree_lt hdeg
    rw [structureCoeff_of_eq L P ψ hm.symm, hnum, zero_div]

/-- **Generalized Discrete Structure Equation** (`ℕ`-indexed form): if `L` is
`(φ, ψ)`-discrete-Pearson with `deg φ ≤ r` and `deg ψ ≤ t`, then
$\psi \cdot S P_n = \sum_{m = n - r}^{n + t} c_{n, m - n} P_m$. -/
theorem structureEquation_of_isDiscretePearsonFunctional
    {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} {φ ψ : K[X]}
    (hP : IsOrthogonalFamily L P) (hPear : IsDiscretePearsonFunctional L φ ψ)
    {r t : ℕ} (hφ : φ.degree ≤ (r : WithBot ℕ)) (hψ : ψ.degree ≤ (t : WithBot ℕ)) (n : ℕ) :
    ψ * shiftAlgHom (P n) =
      ∑ m ∈ Finset.Icc (n - r) (n + t),
        C (structureCoeff L P ψ n ((m : ℤ) - n)) * P m := by
  have hdeg : (ψ * shiftAlgHom (P n)).degree < ((n + t + 1 : ℕ) : WithBot ℕ) := by
    refine (degree_mul_le _ _).trans_lt ?_
    rw [degree_shiftAlgHom, hP.degree_eq n]
    refine (add_le_add hψ le_rfl).trans_lt ?_
    exact_mod_cast (by omega : t + n < n + t + 1)
  have hexp := orthoExpansion_eq_sum hP hdeg
  have hsub : Finset.Icc (n - r) (n + t) ⊆ Finset.range (n + t + 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  rw [hexp]
  symm
  refine (Finset.sum_subset hsub ?_).trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  · intro m hm hmn
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hmn
    have hlt : m < n - r := by
      rcases hmn with h1 | h2
      · exact h1
      · omega
    have hk_lt : (m : ℤ) - (n : ℤ) < -(r : ℤ) := by omega
    have hc0 : structureCoeff L P ψ n ((m : ℤ) - n) = 0 :=
      structureCoeff_eq_zero_of_lt_neg hP hPear hφ hk_lt
    rw [hc0, C_0, zero_mul]
  · rw [structureCoeff_of_eq L P ψ (by omega : (m : ℤ) = (n : ℤ) + ((m : ℤ) - n))]

/-- **Generalized Discrete Structure Equation** (`ℤ`-offset form over `[-r, t]`):
$\psi \cdot S P_n = \sum_{k = -r}^{t} \mathrm{structureCoeffTerm}(L, P, \psi, n, k)$. -/
theorem structureEquation_Icc_int_of_isDiscretePearsonFunctional
    {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} {φ ψ : K[X]}
    (hP : IsOrthogonalFamily L P) (hPear : IsDiscretePearsonFunctional L φ ψ)
    {r t : ℕ} (hφ : φ.degree ≤ (r : WithBot ℕ)) (hψ : ψ.degree ≤ (t : WithBot ℕ)) (n : ℕ) :
    ψ * shiftAlgHom (P n) =
      ∑ k ∈ Finset.Icc (-(r : ℤ)) t, structureCoeffTerm L P ψ n k := by
  rw [structureEquation_of_isDiscretePearsonFunctional hP hPear hφ hψ n]
  have hsplit :
      ∑ k ∈ Finset.Icc (-(r : ℤ)) (t : ℤ), structureCoeffTerm L P ψ n k =
        ∑ k ∈ (Finset.Icc (-(r : ℤ)) (t : ℤ)).filter (fun k ↦ 0 ≤ (n : ℤ) + k),
          structureCoeffTerm L P ψ n k := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkf ↦ ?_
    rw [Finset.mem_filter, not_and] at hkf
    exact structureCoeffTerm_eq_zero_of_add_neg L P ψ (not_le.mp (hkf hk))
  rw [hsplit]
  refine Finset.sum_bij (fun m _ ↦ (m : ℤ) - n) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro m₁ _ m₂ _ heq
    exact_mod_cast (by omega : (m₁ : ℤ) = m₂)
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk.2
    refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m _
    rw [structureCoeffTerm_of_eq L P ψ (by omega : (m : ℤ) = (n : ℤ) + ((m : ℤ) - n))]

/-- General top structure coefficient formula without assuming monicity. -/
theorem structureCoeff_top_eq {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) {ψ : K[X]} {t : ℕ} (hψ : ψ.degree = (t : WithBot ℕ))
    (n : ℕ) :
    structureCoeff L P ψ n t =
      ψ.leadingCoeff * (P n).leadingCoeff / (P (n + t)).leadingCoeff := by
  have hψ0 : ψ ≠ 0 := degree_ne_bot.mp (by rw [hψ]; exact WithBot.coe_ne_bot)
  have hψ_lc : ψ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hψ0
  let c : K := ψ.leadingCoeff * (P n).leadingCoeff / (P (n + t)).leadingCoeff
  have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero hψ_lc (hP.leadingCoeff_ne_zero n))
    (hP.leadingCoeff_ne_zero (n + t))
  have hlhs_deg : (ψ * shiftAlgHom (P n)).degree = ((n + t : ℕ) : WithBot ℕ) := by
    rw [degree_mul, hψ, degree_shiftAlgHom, hP.degree_eq n]
    exact_mod_cast add_comm t n
  have hlhs_lc : (ψ * shiftAlgHom (P n)).leadingCoeff = ψ.leadingCoeff * (P n).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_shiftAlgHom]
  have hrhs_deg : (C c * P (n + t)).degree = ((n + t : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_C hc0, zero_add, hP.degree_eq (n + t)]
  have hrhs_lc : (C c * P (n + t)).leadingCoeff = ψ.leadingCoeff * (P n).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact div_mul_cancel₀ _ (hP.leadingCoeff_ne_zero (n + t))
  have hsub_lt : (ψ * shiftAlgHom (P n) - C c * P (n + t)).degree < ((n + t : ℕ) : WithBot ℕ) := by
    rw [← hrhs_deg]
    exact degree_sub_lt_right (hlhs_deg.trans hrhs_deg.symm)
      (mul_ne_zero (C_ne_zero.mpr hc0) (hP.ne_zero (n + t))) (hlhs_lc.trans hrhs_lc.symm)
  have hzero : L (P (n + t) * (ψ * shiftAlgHom (P n) - C c * P (n + t))) = 0 :=
    hP.apply_mul_eq_zero_of_degree_lt hsub_lt
  rw [mul_sub, map_sub, mul_comm (P (n + t)), mul_left_comm (P (n + t)), ← sq, ← smul_eq_C_mul,
    map_smul, smul_eq_mul, sub_eq_zero] at hzero
  rw [structureCoeff_of_eq L P ψ (by omega : ((n + t : ℕ) : ℤ) = (n : ℤ) + (t : ℤ)), hzero,
    mul_div_cancel_right₀ _ (hP.apply_sq_ne_zero (n + t))]

/-- Top structure coefficient for a monic orthogonal family: when `ψ.degree = t`,
`structureCoeff L P ψ n t = ψ.leadingCoeff`. -/
theorem structureCoeff_top {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) (hPm : ∀ k, (P k).Monic) {ψ : K[X]} {t : ℕ}
    (hψ : ψ.degree = (t : WithBot ℕ)) (n : ℕ) :
    structureCoeff L P ψ n t = ψ.leadingCoeff := by
  rw [structureCoeff_top_eq hP hψ n, (hPm n).leadingCoeff, (hPm (n + t)).leadingCoeff,
    mul_one, div_one]

/-- Bottom structure coefficient for a monic discrete-Pearson orthogonal family: when `φ.degree = r`
and `r ≤ n`, `structureCoeff L P ψ n (-r) = φ.leadingCoeff * ∏ j ∈ Finset.range r, γ_{n-j}`. -/
theorem structureCoeff_bot {L : K[X] →ₗ[K] K} {P : ℕ → K[X]} {φ ψ : K[X]}
    (hP : IsOrthogonalFamily L P) (hPm : ∀ k, (P k).Monic)
    (hPear : IsDiscretePearsonFunctional L φ ψ) {r : ℕ} (hφ : φ.degree = (r : WithBot ℕ))
    {n : ℕ} (hrn : r ≤ n) :
    structureCoeff L P ψ n (-(r : ℤ)) =
      φ.leadingCoeff * ∏ j ∈ Finset.range r, orthoRecGamma L P (n - j) := by
  have hφ0 : φ ≠ 0 := degree_ne_bot.mp (by rw [hφ]; exact WithBot.coe_ne_bot)
  have hφ_lc : φ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hφ0
  have hrewrite :
      ψ * shiftAlgHom (P n) * P (n - r) =
        ψ * shiftAlgHom (P n * shiftAlgEquiv.symm (P (n - r))) := by
    rw [map_mul, shiftAlgHom_comp_shiftAlgEquiv_symm, mul_assoc]
  have hprod_deg : (φ * shiftAlgEquiv.symm (P (n - r))).degree = (n : WithBot ℕ) := by
    rw [degree_mul, hφ, degree_shiftAlgEquiv_symm, hP.degree_eq (n - r)]
    exact_mod_cast Nat.add_sub_of_le hrn
  have hprod_lc : (φ * shiftAlgEquiv.symm (P (n - r))).leadingCoeff = φ.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_shiftAlgEquiv_symm, (hPm (n - r)).leadingCoeff, mul_one]
  have hc_deg : (C φ.leadingCoeff * P n).degree = (n : WithBot ℕ) := by
    rw [degree_mul, degree_C hφ_lc, zero_add, hP.degree_eq n]
  have hc_lc : (C φ.leadingCoeff * P n).leadingCoeff = φ.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, (hPm n).leadingCoeff, mul_one]
  have hsub_lt : (φ * shiftAlgEquiv.symm (P (n - r)) - C φ.leadingCoeff * P n).degree <
      (n : WithBot ℕ) := by
    rw [← hc_deg]
    exact degree_sub_lt_right (hprod_deg.trans hc_deg.symm)
      (mul_ne_zero (C_ne_zero.mpr hφ_lc) (hP.ne_zero n)) (hprod_lc.trans hc_lc.symm)
  have hzero : L (P n * (φ * shiftAlgEquiv.symm (P (n - r)) - C φ.leadingCoeff * P n)) = 0 :=
    hP.apply_mul_eq_zero_of_degree_lt hsub_lt
  have hnum : L (ψ * shiftAlgHom (P n) * P (n - r)) = φ.leadingCoeff * L (P n ^ 2) := by
    rw [hrewrite, hPear _,
      show φ * (P n * shiftAlgEquiv.symm (P (n - r))) =
        P n * (φ * shiftAlgEquiv.symm (P (n - r))) by ring]
    rw [mul_sub, map_sub, sub_eq_zero] at hzero
    rw [hzero, show P n * (C φ.leadingCoeff * P n) = φ.leadingCoeff • (P n ^ 2) by
      rw [smul_eq_C_mul, sq]; ring, map_smul, smul_eq_mul]
  have hprod_gamma :
      ∏ j ∈ Finset.range r, orthoRecGamma L P (n - j) =
        L (P n ^ 2) / L (P (n - r) ^ 2) := by
    clear hzero hnum hsub_lt hc_lc hc_deg hprod_lc hprod_deg hrewrite hφ hφ0 hφ_lc
    induction r with
    | zero => simp [div_self (hP.apply_sq_ne_zero n)]
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hrn
      have hne : n - k ≠ 0 := by omega
      rw [Finset.prod_range_succ, ih hk_le, orthoRecGamma_def, ite_eq_right hne,
        show n - k - 1 = n - (k + 1) by omega]
      field_simp [hP.apply_sq_ne_zero (n - k)]
  rw [structureCoeff_of_eq L P ψ (by omega : ((n - r : ℕ) : ℤ) = (n : ℤ) + -(r : ℤ)),
    hnum, hprod_gamma, mul_div_assoc']

/-- **Structure-Coefficient Recurrence** for any monic orthogonal family: for `(m : ℤ) = n + k`,
$c_{n+1, k-1} + \beta_n c_{n, k} + \gamma_n c_{n-1, k+1}
  = \gamma_{m+1} c_{n, k+1} + (\beta_m + 1) c_{n, k} + c_{n, k-1}$. -/
theorem structureCoeff_recurrence {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hP : IsOrthogonalFamily L P) (hPm : ∀ j, (P j).Monic) (ψ : K[X])
    {n m : ℕ} {k : ℤ} (hmk : (m : ℤ) = (n : ℤ) + k) :
    structureCoeff L P ψ (n + 1) (k - 1) + orthoRecBeta L P n * structureCoeff L P ψ n k +
        orthoRecGamma L P n * structureCoeff L P ψ (n - 1) (k + 1) =
      orthoRecGamma L P (m + 1) * structureCoeff L P ψ n (k + 1) +
        (orthoRecBeta L P m + 1) * structureCoeff L P ψ n k +
        structureCoeff L P ψ n (k - 1) := by
  have hrec_n := congrArg shiftAlgHom (X_mul_eq_threeTerm_of_isOrthogonalFamily hP hPm n)
  simp only [map_add, map_mul, shiftAlgHom_X, shiftAlgHom_C] at hrec_n
  have hrec_m := X_mul_eq_threeTerm_of_isOrthogonalFamily hP hPm m
  have hkey :
      L (ψ * ((X + 1) * shiftAlgHom (P n)) * P m) =
        L (ψ * shiftAlgHom (P n) * ((X + 1) * P m)) := by
    congr 1; ring
  have hlhs_expand :
      L (ψ * ((X + 1) * shiftAlgHom (P n)) * P m) / L (P m ^ 2) =
        structureCoeff L P ψ (n + 1) (k - 1) + orthoRecBeta L P n * structureCoeff L P ψ n k +
          orthoRecGamma L P n * structureCoeff L P ψ (n - 1) (k + 1) := by
    rw [hrec_n, mul_add, mul_add, add_mul, add_mul, map_add, map_add,
      show ψ * (C (orthoRecBeta L P n) * shiftAlgHom (P n)) * P m =
        orthoRecBeta L P n • (ψ * shiftAlgHom (P n) * P m) by rw [smul_eq_C_mul]; ring,
      show ψ * (C (orthoRecGamma L P n) * shiftAlgHom (P (n - 1))) * P m =
        orthoRecGamma L P n • (ψ * shiftAlgHom (P (n - 1)) * P m) by rw [smul_eq_C_mul]; ring,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_div, add_div, mul_div_assoc,
      mul_div_assoc,
      ← structureCoeff_of_eq L P ψ (by omega : (m : ℤ) = ((n + 1 : ℕ) : ℤ) + (k - 1)),
      ← structureCoeff_of_eq L P ψ hmk]
    congr 1
    cases n with
    | zero => simp
    | succ n' =>
      rw [Nat.add_sub_cancel,
        structureCoeff_of_eq L P ψ (by omega : (m : ℤ) = (n' : ℤ) + (k + 1))]
  have hrhs_expand :
      L (ψ * shiftAlgHom (P n) * ((X + 1) * P m)) / L (P m ^ 2) =
        orthoRecGamma L P (m + 1) * structureCoeff L P ψ n (k + 1) +
          (orthoRecBeta L P m + 1) * structureCoeff L P ψ n k +
          structureCoeff L P ψ n (k - 1) := by
    have hXm1 :
        (X + 1) * P m =
          P (m + 1) + C (orthoRecBeta L P m + 1) * P m + C (orthoRecGamma L P m) * P (m - 1) := by
      rw [add_mul, one_mul, hrec_m, C_add, C_1]; ring
    rw [hXm1, mul_add, mul_add, map_add, map_add,
      show ψ * shiftAlgHom (P n) * (C (orthoRecBeta L P m + 1) * P m) =
        (orthoRecBeta L P m + 1) • (ψ * shiftAlgHom (P n) * P m) by rw [smul_eq_C_mul]; ring,
      show ψ * shiftAlgHom (P n) * (C (orthoRecGamma L P m) * P (m - 1)) =
        orthoRecGamma L P m • (ψ * shiftAlgHom (P n) * P (m - 1)) by rw [smul_eq_C_mul]; ring,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_div, add_div, mul_div_assoc,
      mul_div_assoc, ← structureCoeff_of_eq L P ψ hmk]
    have hterm1 :
        L (ψ * shiftAlgHom (P n) * P (m + 1)) / L (P m ^ 2) =
          orthoRecGamma L P (m + 1) * structureCoeff L P ψ n (k + 1) := by
      rw [orthoRecGamma_succ,
        structureCoeff_of_eq L P ψ (by omega : ((m + 1 : ℕ) : ℤ) = (n : ℤ) + (k + 1))]
      field_simp [hP.apply_sq_ne_zero (m + 1), hP.apply_sq_ne_zero m]
    have hterm3 :
        orthoRecGamma L P m * (L (ψ * shiftAlgHom (P n) * P (m - 1)) / L (P m ^ 2)) =
          structureCoeff L P ψ n (k - 1) := by
      cases m with
      | zero =>
        rw [orthoRecGamma_zero, zero_mul,
          structureCoeff_eq_zero_of_add_neg L P ψ (by omega : (n : ℤ) + (k - 1) < 0)]
      | succ m' =>
        rw [Nat.add_sub_cancel, orthoRecGamma_succ,
          structureCoeff_of_eq L P ψ (by omega : (m' : ℤ) = (n : ℤ) + (k - 1))]
        field_simp [hP.apply_sq_ne_zero (m' + 1), hP.apply_sq_ne_zero m']
    rw [hterm1, hterm3]
  rw [← hlhs_expand, hkey, hrhs_expand]

end StructureEquations

end DiscretePearson

section CharlierWitnesses

/-- The algebraic Charlier linear functional $L_a : \mathbb{Q}[X] \to \mathbb{Q}$ defined on the
descending Pochhammer basis by $L_a(X^{\underline{k}}) = a^k$. -/
@[expose] noncomputable def charlierMomentFunctional (a : ℚ) : ℚ[X] →ₗ[ℚ] ℚ :=
  (isDegreeIndexedFamily_descPochhammer (R := ℚ)).basis.constr ℚ (fun k ↦ a ^ k)

/-- Explicit `Basis.constr` definition of `PaperLib.Polynomial.charlierMomentFunctional`. -/
theorem charlierMomentFunctional_def (a : ℚ) :
    charlierMomentFunctional a =
      (isDegreeIndexedFamily_descPochhammer (R := ℚ)).basis.constr ℚ (fun k ↦ a ^ k) := rfl

@[simp, grind =] theorem charlierMomentFunctional_descPochhammer (a : ℚ) (k : ℕ) :
    charlierMomentFunctional a (descPochhammer ℚ k) = a ^ k := by
  have hb : (isDegreeIndexedFamily_descPochhammer (R := ℚ)).basis k = descPochhammer ℚ k :=
    (isDegreeIndexedFamily_descPochhammer (R := ℚ)).basis_apply k
  rw [charlierMomentFunctional_def, ← hb, Module.Basis.constr_basis]

/-- Positive non-vacuity witness: `charlierMomentFunctional a` satisfies the discrete Pearson
equation with weight pair `(φ, ψ) = (X, C a)`. -/
theorem isDiscretePearsonFunctional_charlierMomentFunctional (a : ℚ) :
    IsDiscretePearsonFunctional (charlierMomentFunctional a) X (C a) := by
  rw [isDiscretePearsonFunctional_iff]
  let L₁ : ℚ[X] →ₗ[ℚ] ℚ :=
    (charlierMomentFunctional a).comp ((LinearMap.mulLeft ℚ (C a)).comp shiftAlgHom.toLinearMap)
  let L₂ : ℚ[X] →ₗ[ℚ] ℚ := (charlierMomentFunctional a).comp (LinearMap.mulLeft ℚ X)
  change ∀ p : ℚ[X], L₁ p = L₂ p
  intro p
  congr 1
  refine (isDegreeIndexedFamily_descPochhammer (R := ℚ)).basis.ext fun n ↦ ?_
  rw [IsDegreeIndexedFamily.basis_apply]
  dsimp only [L₁, L₂, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  cases n with
  | zero =>
    rw [descPochhammer_zero, map_one, mul_one, mul_one, ← mul_one (C a),
      ← descPochhammer_zero (R := ℚ), ← smul_eq_C_mul, map_smul,
      charlierMomentFunctional_descPochhammer, ← descPochhammer_one,
      charlierMomentFunctional_descPochhammer, smul_eq_mul]
    ring
  | succ m =>
    have hshift :
        shiftAlgHom (descPochhammer ℚ (m + 1)) =
          descPochhammer ℚ (m + 1) + ((m : ℚ) + 1) • descPochhammer ℚ m := by
      rw [← fwdDiffLinearMap_descPochhammer_succ, ← shiftAlgHom_eq_add_fwdDiffLinearMap]
    have hmul :
        X * descPochhammer ℚ (m + 1) =
          descPochhammer ℚ (m + 2) + ((m : ℚ) + 1) • descPochhammer ℚ (m + 1) := by
      rw [descPochhammer_succ_right (R := ℚ) (m + 1), smul_eq_C_mul, C_add, C_eq_natCast, C_1]
      push_cast
      ring
    rw [hshift, mul_add, mul_smul_comm, ← smul_eq_C_mul a, ← smul_eq_C_mul a, map_add, map_smul,
      map_smul, map_smul, hmul, map_add, map_smul]
    simp only [charlierMomentFunctional_descPochhammer, smul_eq_mul, pow_succ]
    ring

/-- The Charlier discrete Pearson pair `(X, C a)` over `ℚ` has semiclassical class `0`. -/
theorem discreteSemiclassicalClass_charlier (a : ℚ) :
    discreteSemiclassicalClass (X : ℚ[X]) (C a) = (0 : ℤ) :=
  discreteSemiclassicalClass_X_C a

/-- Monic Charlier polynomial $C_n^{(a)}(X) = \sum_{k=0}^n (-1)^{n-k} \binom{n}{k} a^{n-k}
X^{\underline{k}}$ in $\mathbb{Q}[X]$. -/
@[expose] noncomputable def monicCharlierPoly (a : ℚ) (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    ((-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * a ^ (n - k)) • descPochhammer ℚ k

/-- Explicit definition of `PaperLib.Polynomial.monicCharlierPoly`. -/
theorem monicCharlierPoly_def (a : ℚ) (n : ℕ) :
    monicCharlierPoly a n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * a ^ (n - k)) • descPochhammer ℚ k := rfl

private lemma degree_monicCharlier_tail_lt (a : ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      ((-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * a ^ (n - k)) • descPochhammer ℚ k).degree <
      (descPochhammer ℚ n).degree := by
  refine (degree_sum_le _ _).trans_lt ?_
  rw [TauCeti.descPochhammer_degree n]
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk ↦ ?_
  refine (degree_smul_le _ _).trans_lt ?_
  rw [TauCeti.descPochhammer_degree k]
  exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)

/-- Every `monicCharlierPoly a n` is monic. -/
theorem monic_monicCharlierPoly (a : ℚ) (n : ℕ) : (monicCharlierPoly a n).Monic := by
  rw [monicCharlierPoly_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, pow_zero, mul_one, mul_one, one_smul]
  exact (TauCeti.monic_descPochhammer n).add_of_right (degree_monicCharlier_tail_lt a n)

/-- Exact degree of `monicCharlierPoly a n`. -/
theorem degree_monicCharlierPoly (a : ℚ) (n : ℕ) :
    (monicCharlierPoly a n).degree = (n : WithBot ℕ) := by
  rw [monicCharlierPoly_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
    Nat.cast_one, pow_zero, mul_one, mul_one, one_smul, add_comm,
    degree_add_eq_left_of_degree_lt (degree_monicCharlier_tail_lt a n),
    TauCeti.descPochhammer_degree n]

private lemma charlierMomentFunctional_monicCharlier_mul_descPochhammer (a : ℚ) (n m : ℕ) :
    charlierMomentFunctional a (monicCharlierPoly a n * descPochhammer ℚ m) =
      if m < n then 0 else if m = n then (n.factorial : ℚ) * a ^ n else
        (m.choose n : ℚ) * (n.factorial : ℚ) * a ^ m := by
  rw [monicCharlierPoly_def, Finset.sum_mul, map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      charlierMomentFunctional a
          (((-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * a ^ (n - k)) •
            descPochhammer ℚ k * descPochhammer ℚ m) =
        ∑ j ∈ Finset.range (min n m + 1),
          (m.choose j * j.factorial : ℚ) * a ^ (n + m - j) *
            ((-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (k.choose j : ℚ)) := fun k hk ↦ by
    rw [Finset.mem_range_succ_iff] at hk
    rw [smul_mul_assoc, map_smul, descPochhammer_mul_eq_sum_min, map_sum, smul_eq_mul,
      Finset.mul_sum]
    have hsub : Finset.range (min k m + 1) ⊆ Finset.range (min n m + 1) :=
      Finset.range_mono (Nat.succ_le_succ (min_le_min hk le_rfl))
    refine (Finset.sum_subset hsub ?_).trans (Finset.sum_congr rfl fun j hj ↦ ?_)
    · intro j hj hjn
      rw [Finset.mem_range_succ_iff] at hj
      rw [Finset.mem_range_succ_iff, not_le] at hjn
      have hkj : k < j := by omega
      simp [Nat.choose_eq_zero_of_lt hkj]
    · rw [Finset.mem_range_succ_iff] at hj
      rw [map_smul, charlierMomentFunctional_descPochhammer, smul_eq_mul]
      have hpow : a ^ (n - k) * a ^ (k + m - j) = a ^ (n + m - j) := by
        rw [← pow_add]; congr 1; omega
      linear_combination (↑(k.choose j) * ↑(m.choose j) * ↑j.factorial *
        (-1 : ℚ) ^ (n - k) * ↑(n.choose k)) * hpow
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (min n m + 1),
      ∑ k ∈ Finset.range (n + 1),
          (m.choose j * j.factorial : ℚ) * a ^ (n + m - j) *
            ((-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (k.choose j : ℚ)) =
        if j = n then (m.choose n : ℚ) * (n.factorial : ℚ) * a ^ m else 0 := fun j hj ↦ by
    rw [Finset.mem_range_succ_iff] at hj
    have hjn : j ≤ n := hj.trans (min_le_left n m)
    rw [← Finset.mul_sum]
    have hchoose_sum :
        ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (k.choose j : ℚ) =
          if j = n then 1 else 0 := by
      have hsplit :
          ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (k.choose j : ℚ) =
            (n.choose j : ℚ) *
              ∑ i ∈ Finset.range (n - j + 1),
                (1 : ℚ) ^ i * (-1 : ℚ) ^ (n - j - i) * ((n - j).choose i : ℚ) := by
        rw [Finset.mul_sum]
        have hIco :
            ∑ k ∈ Finset.range (n + 1),
                (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (k.choose j : ℚ) =
              ∑ k ∈ Finset.Ico j (n + 1),
                (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (k.choose j : ℚ) := by
          symm
          refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) ?_
          intro k hk hkn
          rw [Finset.mem_range_succ_iff] at hk
          rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hkn
          have hkj : k < j := by
            rcases hkn with h1 | h2
            · exact h1
            · omega
          simp [Nat.choose_eq_zero_of_lt hkj]
        rw [hIco]
        refine Finset.sum_bij (fun k _ ↦ k - j) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Ico] at hk
          rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_Ico] at hk₁ hk₂
          omega
        · intro i hi
          rw [Finset.mem_range] at hi
          refine ⟨i + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Ico] at hk
          have hcmul := Nat.choose_mul (n := n) (k := k) (s := j) hk.1
          have hcast : (n.choose k * k.choose j : ℚ) =
              (n.choose j : ℚ) * ((n - j).choose (k - j) : ℚ) := by exact_mod_cast hcmul
          rw [one_pow, one_mul, show n - j - (k - j) = n - k by omega]
          linear_combination (-1 : ℚ) ^ (n - k) * hcast
      rw [hsplit, ← add_pow (1 : ℚ) (-1) (n - j), add_neg_cancel]
      by_cases hjeq : j = n
      · subst hjeq; simp
      · have hpos : n - j ≠ 0 := by omega
        rw [zero_pow hpos, mul_zero, ite_eq_right hjeq]
    rw [hchoose_sum]
    split_ifs with hjeq
    · subst hjeq
      rw [Nat.add_sub_cancel_left]
      ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hinner]
  by_cases hlt : m < n
  · rw [ite_eq_left hlt, Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mem_range_succ_iff] at hj
    rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hlt]
    have hle : n ≤ m := not_lt.mp hlt
    rw [Finset.sum_eq_single n]
    · simp only [ite_true]
      split_ifs with heq
      · subst heq; simp
      · rfl
    · intro j _ hjn; rw [ite_eq_right hjn]
    · intro hn_mem
      exfalso
      apply hn_mem
      rw [Finset.mem_range_succ_iff]
      exact le_min le_rfl hle

/-- Full orthogonality of `monicCharlierPoly a` with respect to `charlierMomentFunctional a`
whenever `a ≠ 0`. -/
theorem isOrthogonalFamily_monicCharlierPoly {a : ℚ} (ha : a ≠ 0) :
    IsOrthogonalFamily (charlierMomentFunctional a) (monicCharlierPoly a) := by
  refine ⟨fun i ↦
      ⟨natDegree_eq_of_degree_eq_some (degree_monicCharlierPoly a i),
        (monic_monicCharlierPoly a i).ne_zero⟩,
    ?_, ?_⟩
  · suffices hlt : ∀ i j, j < i →
        charlierMomentFunctional a (monicCharlierPoly a i * monicCharlierPoly a j) = 0 by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [mul_comm]; exact hlt j i h
      · exact hlt i j h
    intro i j hji
    rw [monicCharlierPoly_def a j, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range_succ_iff] at hk
    rw [mul_smul_comm, map_smul, charlierMomentFunctional_monicCharlier_mul_descPochhammer,
      ite_eq_left (by omega), smul_zero]
  · intro i
    have hsq :
        charlierMomentFunctional a (monicCharlierPoly a i ^ 2) = (i.factorial : ℚ) * a ^ i := by
      rw [sq]
      conv_lhs => arg 2; arg 2; rw [monicCharlierPoly_def a i, Finset.sum_range_succ, Nat.sub_self,
        pow_zero, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, mul_one, one_smul]
      rw [mul_add, map_add, Finset.mul_sum, map_sum, Finset.sum_eq_zero, zero_add,
        charlierMomentFunctional_monicCharlier_mul_descPochhammer, ite_eq_right (lt_irrefl i),
        ite_eq_left rfl]
      intro k hk
      rw [Finset.mem_range] at hk
      rw [mul_smul_comm, map_smul, charlierMomentFunctional_monicCharlier_mul_descPochhammer,
        ite_eq_left hk, smul_zero]
    rw [hsq]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr i.factorial_ne_zero) (pow_ne_zero i ha)

/-- Concrete `a = 1` monic Charlier orthogonal polynomial family over `ℚ`. -/
@[expose] noncomputable def charlierTestPoly (n : ℕ) : ℚ[X] := monicCharlierPoly 1 n

/-- Explicit definition of `PaperLib.Polynomial.charlierTestPoly`. -/
theorem charlierTestPoly_def (n : ℕ) : charlierTestPoly n = monicCharlierPoly 1 n := rfl

@[simp, grind =] theorem charlierTestPoly_zero : charlierTestPoly 0 = 1 := by
  simp [charlierTestPoly_def, monicCharlierPoly_def]

@[simp, grind =] theorem charlierTestPoly_one : charlierTestPoly 1 = X - 1 := by
  simp [charlierTestPoly_def, monicCharlierPoly_def, Finset.sum_range_succ]
  ring

@[simp, grind =] theorem charlierTestPoly_two : charlierTestPoly 2 = X ^ 2 - 3 * X + 1 := by
  simp only [charlierTestPoly_def, monicCharlierPoly_def, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, descPochhammer_succ_right, descPochhammer_zero,
    smul_eq_C_mul]
  norm_num [map_ofNat]
  ring

/-- `charlierTestPoly` is a monic formal orthogonal family for `charlierMomentFunctional 1`. -/
theorem isOrthogonalFamily_charlierTestPoly :
    IsOrthogonalFamily (charlierMomentFunctional 1) charlierTestPoly :=
  isOrthogonalFamily_monicCharlierPoly one_ne_zero

/-- Concrete `n = 1` structure-coefficient checks for `charlierTestPoly`. -/
theorem structureCoeff_charlierTestPoly_one :
    structureCoeff (charlierMomentFunctional 1) charlierTestPoly (C 1) 1 0 = 1 ∧
      structureCoeff (charlierMomentFunctional 1) charlierTestPoly (C 1) 1 (-1) = 1 ∧
      structureCoeff (charlierMomentFunctional 1) charlierTestPoly (C 1) 1 1 = 0 ∧
      structureCoeff (charlierMomentFunctional 1) charlierTestPoly (C 1) 1 (-2) = 0 := by
  have hP := isOrthogonalFamily_charlierTestPoly
  have hPm : ∀ k, (charlierTestPoly k).Monic := fun k ↦ monic_monicCharlierPoly 1 k
  have hPear := isDiscretePearsonFunctional_charlierMomentFunctional 1
  have h0 : structureCoeff (charlierMomentFunctional 1) charlierTestPoly (C 1) 1 0 = 1 := by
    simpa using structureCoeff_top hP hPm (ψ := C (1 : ℚ)) (t := 0) (by simp) 1
  have h1 : structureCoeff (charlierMomentFunctional 1) charlierTestPoly (C 1) 1 (-1) = 1 := by
    have hgamma : orthoRecGamma (charlierMomentFunctional 1) charlierTestPoly 1 = 1 := by
      rw [orthoRecGamma_succ]
      have hsq1 : charlierMomentFunctional 1 (charlierTestPoly 1 ^ 2) = 1 := by
        rw [charlierTestPoly_one, show (X - 1 : ℚ[X]) ^ 2 =
          descPochhammer ℚ 2 - descPochhammer ℚ 1 + descPochhammer ℚ 0 by
            simp [descPochhammer_succ_right]; ring,
          map_add, map_sub, charlierMomentFunctional_descPochhammer,
          charlierMomentFunctional_descPochhammer, charlierMomentFunctional_descPochhammer]
        norm_num
      have hsq0 : charlierMomentFunctional 1 (charlierTestPoly 0 ^ 2) = 1 := by
        rw [charlierTestPoly_zero, one_pow, ← descPochhammer_zero (R := ℚ),
          charlierMomentFunctional_descPochhammer]
        norm_num
      rw [hsq1, hsq0, div_one]
    have hbot := structureCoeff_bot hP hPm hPear (φ := (X : ℚ[X])) (r := 1) (by simp) (le_refl 1)
    rw [Finset.prod_range_one, Nat.sub_zero, hgamma, leadingCoeff_X, one_mul] at hbot
    exact hbot
  have h2 : structureCoeff (charlierMomentFunctional 1) charlierTestPoly (C 1) 1 1 = 0 :=
    structureCoeff_eq_zero_of_gt hP (ψ := C (1 : ℚ)) (t := 0) (by simp) (by omega)
  have h3 : structureCoeff (charlierMomentFunctional 1) charlierTestPoly (C 1) 1 (-2) = 0 :=
    structureCoeff_eq_zero_of_add_neg _ _ _ (by omega)
  exact ⟨h0, h1, h2, h3⟩

/-- Concrete `n = 1` structure-equation check for `charlierTestPoly`. -/
theorem structureEquation_charlierTestPoly_one :
    C (1 : ℚ) * shiftAlgHom (charlierTestPoly 1) = charlierTestPoly 1 + charlierTestPoly 0 := by
  have h := structureEquation_of_isDiscretePearsonFunctional isOrthogonalFamily_charlierTestPoly
    (isDiscretePearsonFunctional_charlierMomentFunctional 1) (φ := (X : ℚ[X])) (ψ := C (1 : ℚ))
    (r := 1) (t := 0) (by simp) (by simp) 1
  rw [show Finset.Icc (1 - 1) (1 + 0) = {0, 1} by decide, Finset.sum_pair (by decide),
    show ((0 : ℕ) : ℤ) - (1 : ℕ) = -1 by norm_num,
    show ((1 : ℕ) : ℤ) - (1 : ℕ) = 0 by norm_num,
    structureCoeff_charlierTestPoly_one.1, structureCoeff_charlierTestPoly_one.2.1,
    add_comm] at h
  simp only [C_1, one_mul] at h ⊢
  exact h

/-- Negative witness over `ℚ`: the constant-one moment functional `μ_n = 1` does not satisfy the
discrete Pearson equation for `(X, 1)`. -/
theorem not_isDiscretePearsonFunctional_const_one :
    ¬ IsDiscretePearsonFunctional (momentFunctional fun _ : ℕ ↦ (1 : ℚ)) X 1 := by
  intro h
  have hp := h X
  simp only [one_mul, shiftAlgHom_X, map_add, momentFunctional_X, momentFunctional_one,
    ← sq, momentFunctional_X_pow] at hp
  norm_num at hp

end CharlierWitnesses

end PaperLib.Polynomial
