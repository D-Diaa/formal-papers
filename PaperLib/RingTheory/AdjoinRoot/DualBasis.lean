module

public import PaperLib.RingTheory.AdjoinRoot.EulerTrace

import TauCeti.Algebra.Polynomial.DivX

/-!
# Frobenius Pairing, Euler Vanishing Formulas, and Étale Trace Equivalence for `AdjoinRoot`

For an arbitrary commutative ring `R` and an arbitrary monic polynomial `f : R[X]` of degree `d`,
this module complements `PaperLib.RingTheory.AdjoinRoot.EulerTrace` and
`TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot` with monic monomial-quotient shift identities,
the bundled symmetric Frobenius pairing `AdjoinRoot.frobeniusPairing`, Euler's vanishing and
top-power trace formulas for inverse-derivative multipliers, the bundled factorization of
`Algebra.traceForm R (AdjoinRoot f)` through `AdjoinRoot.frobeniusDualEquiv`, the non-zero-divisor
criterion for left-separability of the trace form, the five-way étale / unimodular trace
equivalence `AdjoinRoot.monic_traceForm_bijective_tfae`, and domain-authentic `[Nontrivial]`
quadratic witnesses over `ℤ` separating all three trace regimes.

## Main declarations

* `Polynomial.coeff_divByMonic_X_pow`, `Polynomial.divByMonic_X_pow_eq_X_mul_add_C`: coefficient
  shift and backward Horner step recurrence for monic division by `X ^ k`.
* `AdjoinRoot.hornerClass_eq_mk_divByMonic_X_pow`, `AdjoinRoot.lastCoeff_of_natDegree_eq_zero`,
  `AdjoinRoot.lastCoeff_root_pow_natDegree`, `AdjoinRoot.eq_sum_lastCoeff_smul_root_pow`:
  monic monomial-quotient bridge for `AdjoinRoot.hornerClass`, degree-zero and degree-`d`
  evaluations of `AdjoinRoot.lastCoeff`, and power-basis dual reconstruction.
* `AdjoinRoot.frobeniusPairing`, `AdjoinRoot.frobeniusPairing_symm`,
  `AdjoinRoot.frobeniusPairing_isSymm`, `AdjoinRoot.frobeniusPairing_mul_left`,
  `AdjoinRoot.frobeniusDualEquiv_toLinearMap`, `AdjoinRoot.frobeniusDualEquiv_mul_apply`,
  `AdjoinRoot.forall_lastCoeff_mul_eq_zero_iff`: bundled symmetric Frobenius bilinear pairing,
  module equivariance of `AdjoinRoot.frobeniusDualEquiv`, and separating criterion for
  `AdjoinRoot.lastCoeff`.
* `AdjoinRoot.trace_root_pow_mul_of_mul_derivative_eq_one_of_lt`,
  `AdjoinRoot.trace_root_pow_pred_mul_of_mul_derivative_eq_one`,
  `AdjoinRoot.trace_root_pow_div_derivative_of_separable_of_lt`,
  `AdjoinRoot.trace_root_pow_pred_div_derivative_of_separable`: Euler's vanishing and top-power
  trace formulas for inverse-derivative multipliers and separable monic polynomials.
* `AdjoinRoot.toLin_traceForm_eq_comp`,
  `AdjoinRoot.traceForm_separatingLeft_iff_mem_nonZeroDivisors`,
  `AdjoinRoot.monic_traceForm_bijective_tfae`,
  `AdjoinRoot.bijective_toLin_traceForm_iff_separable`,
  `AdjoinRoot.bijective_toLin_traceForm_iff_etale`: trace-form factorization through
  `AdjoinRoot.frobeniusDualEquiv`, non-zero-divisor faithfulness criterion, and five-way étale
  equivalence.
* `AdjoinRoot.int_quadratic_three_regime_witness`: domain-authentic `[Nontrivial]` witnesses over
  `ℤ` for `X ^ 2 - X`, `X ^ 2 + 1`, and `X ^ 2` separating unimodular, faithful non-unimodular,
  and degenerate trace pairings while `AdjoinRoot.frobeniusDualEquiv` stays bijective across all
  three.
-/

public section

namespace Polynomial

section HornerShift

variable {R : Type*} [Ring R]

/-- Dividing a polynomial `f` by the monic monomial `X ^ k` shifts its coefficients downward by `k`:
the `m`-th coefficient of `f /ₘ X ^ k` equals `f.coeff (m + k)`. -/
@[simp]
theorem coeff_divByMonic_X_pow (f : R[X]) (k m : ℕ) :
    (f /ₘ X ^ k).coeff m = f.coeff (m + k) := by
  rw [divByMonic_X_pow_eq_iterate_divX, coeff_iterate_divX]

/-- Backward Horner step recurrence for monic monomial quotients:
`f /ₘ X ^ k = X * (f /ₘ X ^ (k + 1)) + C (f.coeff k)`. -/
theorem divByMonic_X_pow_eq_X_mul_add_C (f : R[X]) (k : ℕ) :
    f /ₘ X ^ k = X * (f /ₘ X ^ (k + 1)) + C (f.coeff k) := by
  rw [divByMonic_X_pow_eq_iterate_divX, divByMonic_X_pow_eq_iterate_divX, (commute_X _).eq,
    iterate_divX_succ_mul_X_add_C]

end HornerShift

end Polynomial

open Polynomial

namespace AdjoinRoot

/-! ### 1. Monomial-Quotient Bridge, `lastCoeff` Evaluations, and Frobenius Pairing -/

section FrobeniusPairing

variable {R : Type*} [CommRing R]

/-- The `j`-th Horner class in `AdjoinRoot f` coincides with the residue class of the monic
monomial quotient `f /ₘ X ^ (j + 1)`. -/
theorem hornerClass_eq_mk_divByMonic_X_pow (f : R[X]) (j : ℕ) :
    hornerClass f j = mk f (f /ₘ X ^ (j + 1)) := by
  rw [hornerClass_def, divByMonic_X_pow_succ_eq_hornerShift]

/-- When `f` is monic of degree `0` (`f = 1`), `AdjoinRoot.lastCoeff hf` is zero. -/
theorem lastCoeff_of_natDegree_eq_zero {f : R[X]} (hf : f.Monic) (hd : f.natDegree = 0) :
    lastCoeff hf = 0 := by
  ext x
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [lastCoeff_mk, LinearMap.zero_apply, hf.natDegree_eq_zero.mp hd, modByMonic_one, coeff_zero]

/-- For `0 < f.natDegree`, `lastCoeff hf (root f ^ f.natDegree) = -f.coeff (f.natDegree - 1)`. -/
theorem lastCoeff_root_pow_natDegree {f : R[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    lastCoeff hf (root f ^ f.natDegree) = -f.coeff (f.natDegree - 1) := by
  nontriviality R
  have hrem : X ^ f.natDegree %ₘ f = X ^ f.natDegree - f := by
    refine (div_modByMonic_unique (1 : R[X]) (X ^ f.natDegree - f) hf ⟨?_, ?_⟩).2
    · ring
    · rw [degree_eq_natDegree hf.ne_zero]
      refine (degree_lt_iff_coeff_zero _ _).mpr fun m hm ↦ ?_
      rw [coeff_sub, coeff_X_pow]
      rcases eq_or_lt_of_le hm with rfl | hlt
      · simp [hf.coeff_natDegree]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne',
          coeff_eq_zero_of_natDegree_lt hlt, sub_zero]
  rw [← mk_X, ← map_pow, lastCoeff_mk, hrem, coeff_sub, coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_sub]

/-- Dual reconstruction of `x : AdjoinRoot f` along the power basis using `hornerClass` pairings. -/
theorem eq_sum_lastCoeff_smul_root_pow {f : R[X]} (hf : f.Monic) (x : AdjoinRoot f) :
    x = ∑ i : Fin f.natDegree, lastCoeff hf (x * hornerClass f i) • root f ^ (i : ℕ) := by
  conv_lhs => rw [← (powerBasis' hf).basis.sum_repr x]
  refine Fintype.sum_equiv (finCongr (powerBasis'_dim hf)) _ _ fun i ↦ ?_
  rw [PowerBasis.basis_eq_pow, powerBasis'_gen, powerBasis'_repr_eq_lastCoeff_mul_hornerClass]
  rfl

/-- The symmetric Frobenius `R`-bilinear pairing `(x, y) ↦ lastCoeff hf (x * y)` on
`AdjoinRoot f`. -/
noncomputable def frobeniusPairing {f : R[X]} (hf : f.Monic) :
    LinearMap.BilinForm R (AdjoinRoot f) :=
  (LinearMap.mul R (AdjoinRoot f)).compr₂ (lastCoeff hf)

/-- Unfolding lemma for `AdjoinRoot.frobeniusPairing`. -/
theorem frobeniusPairing_def {f : R[X]} (hf : f.Monic) :
    frobeniusPairing hf = (LinearMap.mul R (AdjoinRoot f)).compr₂ (lastCoeff hf) := by
  rfl

/-- Evaluation formula `frobeniusPairing hf x y = lastCoeff hf (x * y)`. -/
@[simp, grind =]
theorem frobeniusPairing_apply {f : R[X]} (hf : f.Monic) (x y : AdjoinRoot f) :
    frobeniusPairing hf x y = lastCoeff hf (x * y) := by
  rfl

/-- Symmetry of the Frobenius multiplication pairing `frobeniusPairing hf`. -/
theorem frobeniusPairing_symm {f : R[X]} (hf : f.Monic) (x y : AdjoinRoot f) :
    frobeniusPairing hf x y = frobeniusPairing hf y x := by
  rw [frobeniusPairing_apply, frobeniusPairing_apply, mul_comm]

/-- `frobeniusPairing hf` is a symmetric `R`-bilinear form on `AdjoinRoot f`. -/
theorem frobeniusPairing_isSymm {f : R[X]} (hf : f.Monic) :
    (frobeniusPairing hf).IsSymm :=
  ⟨frobeniusPairing_symm hf⟩

/-- Frobenius associativity `frobeniusPairing hf (x * y) z = frobeniusPairing hf x (y * z)`. -/
theorem frobeniusPairing_mul_left {f : R[X]} (hf : f.Monic) (x y z : AdjoinRoot f) :
    frobeniusPairing hf (x * y) z = frobeniusPairing hf x (y * z) := by
  rw [frobeniusPairing_apply, frobeniusPairing_apply, mul_assoc]

/-- The underlying `R`-linear map of `frobeniusDualEquiv hf` coincides with
`frobeniusPairing hf`. -/
@[simp]
theorem frobeniusDualEquiv_toLinearMap {f : R[X]} (hf : f.Monic) :
    (frobeniusDualEquiv hf).toLinearMap = frobeniusPairing hf := by
  ext x y
  rw [LinearEquiv.coe_toLinearMap, frobeniusDualEquiv_apply, frobeniusPairing_apply]

/-- `AdjoinRoot f`-module equivariance of `frobeniusDualEquiv hf`. -/
theorem frobeniusDualEquiv_mul_apply {f : R[X]} (hf : f.Monic) (a b c : AdjoinRoot f) :
    frobeniusDualEquiv hf (a * b) c = frobeniusDualEquiv hf a (b * c) := by
  rw [frobeniusDualEquiv_apply, frobeniusDualEquiv_apply, mul_assoc]

/-- Separating property of `lastCoeff hf`:
`lastCoeff hf (x * y) = 0` for all `y` iff `x = 0`. -/
@[simp]
theorem forall_lastCoeff_mul_eq_zero_iff {f : R[X]} (hf : f.Monic) (x : AdjoinRoot f) :
    (∀ y, lastCoeff hf (x * y) = 0) ↔ x = 0 := by
  constructor
  · intro h
    exact (isSymmetricFrobeniusFunctional_lastCoeff
      hf).isFrobeniusFunctional.eq_zero_of_forall_left h
  · rintro rfl y
    simp

end FrobeniusPairing

/-! ### 2. Euler Vanishing Formulas and Five-Way Étale / Unimodular Trace Equivalence -/

section EulerTraceAndTFAE

variable {R : Type*} [CommRing R]

/-- **Euler's vanishing formula (sub-maximal powers)**: if `u * mk f f.derivative = 1` in
`AdjoinRoot f`, then `Algebra.trace R (AdjoinRoot f) (root f ^ k * u) = 0` for
`k + 1 < f.natDegree`. -/
theorem trace_root_pow_mul_of_mul_derivative_eq_one_of_lt {f : R[X]} (hf : f.Monic)
    {u : AdjoinRoot f} (hu : u * mk f f.derivative = 1) {k : ℕ} (hk : k + 1 < f.natDegree) :
    Algebra.trace R (AdjoinRoot f) (root f ^ k * u) = 0 := by
  rw [trace_eq_lastCoeff_derivative_mul hf,
    show mk f f.derivative * (root f ^ k * u) = root f ^ k * (u * mk f f.derivative) by ring,
    hu, mul_one, lastCoeff_root_pow hf (by omega), ite_eq_right (by omega)]

/-- **Euler's top-power trace formula**: if `u * mk f f.derivative = 1` in `AdjoinRoot f` and
`0 < f.natDegree`, then `Algebra.trace R (AdjoinRoot f) (root f ^ (f.natDegree - 1) * u) = 1`. -/
theorem trace_root_pow_pred_mul_of_mul_derivative_eq_one {f : R[X]} (hf : f.Monic)
    {u : AdjoinRoot f} (hu : u * mk f f.derivative = 1) (hd : 0 < f.natDegree) :
    Algebra.trace R (AdjoinRoot f) (root f ^ (f.natDegree - 1) * u) = 1 := by
  rw [trace_eq_lastCoeff_derivative_mul hf,
    show mk f f.derivative * (root f ^ (f.natDegree - 1) * u) =
      root f ^ (f.natDegree - 1) * (u * mk f f.derivative) by ring,
    hu, mul_one, lastCoeff_root_pow hf (Nat.sub_lt hd Nat.one_pos), ite_eq_left (by omega)]

/-- Specialization of Euler's vanishing formula to a separable monic polynomial `f`, using the
canonical inverse `↑(f.separable_iff_isUnit_mk_derivative.mp hs).unit⁻¹` of
`mk f f.derivative`. -/
theorem trace_root_pow_div_derivative_of_separable_of_lt {f : R[X]} (hf : f.Monic)
    (hs : f.Separable) {k : ℕ} (hk : k + 1 < f.natDegree) :
    Algebra.trace R (AdjoinRoot f)
      (root f ^ k * ↑(f.separable_iff_isUnit_mk_derivative.mp hs).unit⁻¹) = 0 :=
  trace_root_pow_mul_of_mul_derivative_eq_one_of_lt hf
    (IsUnit.val_inv_mul (f.separable_iff_isUnit_mk_derivative.mp hs)) hk

/-- Specialization of Euler's top-power trace formula to a separable monic polynomial `f` of
positive degree. -/
theorem trace_root_pow_pred_div_derivative_of_separable {f : R[X]} (hf : f.Monic)
    (hs : f.Separable) (hd : 0 < f.natDegree) :
    Algebra.trace R (AdjoinRoot f)
      (root f ^ (f.natDegree - 1) *
        ↑(f.separable_iff_isUnit_mk_derivative.mp hs).unit⁻¹) = 1 :=
  trace_root_pow_pred_mul_of_mul_derivative_eq_one hf
    (IsUnit.val_inv_mul (f.separable_iff_isUnit_mk_derivative.mp hs)) hd

/-- Bundled factorization of `Algebra.traceForm R (AdjoinRoot f)` as multiplication by
`mk f f.derivative` followed by the `R`-linear isomorphism `frobeniusDualEquiv hf`.
(Note: `LinearMap.BilinForm R M` is definitionally `M →ₗ[R] Module.Dual R M` in Mathlib.) -/
theorem toLin_traceForm_eq_comp {f : R[X]} (hf : f.Monic) :
    Algebra.traceForm R (AdjoinRoot f) =
      (frobeniusDualEquiv hf).toLinearMap.comp
        (Algebra.lmul R (AdjoinRoot f) (mk f f.derivative)) := by
  ext x y
  simp [traceForm_apply_eq_lastCoeff_derivative_mul hf]

/-- The trace pairing on `AdjoinRoot f` is left-separating (`SeparatingLeft`, i.e., faithful) if
and only if the derivative class `mk f f.derivative` is a non-zero-divisor in `AdjoinRoot f`. -/
theorem traceForm_separatingLeft_iff_mem_nonZeroDivisors {f : R[X]} (hf : f.Monic) :
    (Algebra.traceForm R (AdjoinRoot f)).SeparatingLeft ↔
      mk f f.derivative ∈ nonZeroDivisors (AdjoinRoot f) := by
  rw [mem_nonZeroDivisors_iff_left]
  constructor
  · intro hsep x hx
    exact hsep x fun y ↦ by
      rw [traceForm_apply_eq_lastCoeff_derivative_mul hf, hx, zero_mul, map_zero]
  · intro hmem x hx
    have h0 : mk f f.derivative * x = 0 :=
      (forall_lastCoeff_mul_eq_zero_iff hf _).mp fun y ↦ by
        rw [← traceForm_apply_eq_lastCoeff_derivative_mul hf]
        exact hx y
    exact hmem x h0

/-- **Five-way étale and unimodular trace equivalence** for a monic polynomial `f : R[X]` over an
arbitrary commutative ring `R`:
1. `AdjoinRoot f` is étale over `R`;
2. `AdjoinRoot f` is standard étale over `R`;
3. `f` is separable (`IsCoprime f f.derivative`);
4. `mk f f.derivative` is a unit in `AdjoinRoot f`;
5. `Algebra.traceForm R (AdjoinRoot f) : AdjoinRoot f →ₗ[R] Module.Dual R (AdjoinRoot f)` is
   bijective. -/
theorem monic_traceForm_bijective_tfae {f : R[X]} (hf : f.Monic) :
    [Algebra.Etale R (AdjoinRoot f),
      Algebra.IsStandardEtale R (AdjoinRoot f),
      f.Separable,
      IsUnit (mk f f.derivative),
      Function.Bijective (Algebra.traceForm R (AdjoinRoot f))].TFAE := by
  have : Module.Free R (AdjoinRoot f) := hf.free_adjoinRoot
  have : Module.Finite R (AdjoinRoot f) := hf.finite_adjoinRoot
  tfae_have 1 ↔ 3 := hf.etale_adjoinRoot_iff
  tfae_have 3 → 2 := hf.isStandardEtale_adjoinRoot
  tfae_have 2 → 1 := fun _ ↦ inferInstance
  tfae_have 3 ↔ 4 := f.separable_iff_isUnit_mk_derivative
  tfae_have 1 ↔ 5 := by
    rw [Algebra.etale_iff_projectiveTraceForm_bijective, Algebra.projectiveTraceForm_eq_traceForm]
  tfae_finish

/-- For a monic polynomial `f : R[X]`, the trace pairing `Algebra.traceForm R (AdjoinRoot f)` is
bijective if and only if `f` is separable. -/
theorem bijective_toLin_traceForm_iff_separable {f : R[X]} (hf : f.Monic) :
    Function.Bijective (Algebra.traceForm R (AdjoinRoot f)) ↔ f.Separable :=
  (monic_traceForm_bijective_tfae hf).out 5 3

/-- For a monic polynomial `f : R[X]`, the trace pairing `Algebra.traceForm R (AdjoinRoot f)` is
bijective if and only if `AdjoinRoot f` is étale over `R`. -/
theorem bijective_toLin_traceForm_iff_etale {f : R[X]} (hf : f.Monic) :
    Function.Bijective (Algebra.traceForm R (AdjoinRoot f)) ↔ Algebra.Etale R (AdjoinRoot f) :=
  (monic_traceForm_bijective_tfae hf).out 5 1

end EulerTraceAndTFAE

/-! ### 3. Domain-Authentic `[Nontrivial]` Three-Regime Witnesses over `ℤ` -/

section QuadraticWitnesses

/-- `X ^ 2 - X : ℤ[X]` is monic. -/
theorem monic_int_X_sq_sub_X : (X ^ 2 - X : ℤ[X]).Monic :=
  monic_X_pow_sub (by rw [degree_X]; decide)

/-- `X ^ 2 : ℤ[X]` is monic. -/
theorem monic_int_X_sq : (X ^ 2 : ℤ[X]).Monic :=
  monic_X_pow 2

/-- `AdjoinRoot (X ^ 2 - X : ℤ[X])` is nontrivial. -/
theorem nontrivial_int_X_sq_sub_X : Nontrivial (AdjoinRoot (X ^ 2 - X : ℤ[X])) := by
  rw [nontrivial_iff_of_monic monic_int_X_sq_sub_X,
    degree_eq_natDegree monic_int_X_sq_sub_X.ne_zero,
    natDegree_sub_eq_left_of_natDegree_lt (by simp)]
  simp

/-- `AdjoinRoot (X ^ 2 : ℤ[X])` is nontrivial. -/
theorem nontrivial_int_X_sq : Nontrivial (AdjoinRoot (X ^ 2 : ℤ[X])) := by
  rw [nontrivial_iff_of_monic monic_int_X_sq, degree_X_pow]
  decide

/-- For the split quadratic polynomial `X ^ 2 - X : ℤ[X]`, the trace pairing on
`AdjoinRoot (X ^ 2 - X : ℤ[X])` is bijective (`-4 * (X ^ 2 - X) + (2 * X - 1) ^ 2 = 1`). -/
theorem bijective_toLin_traceForm_int_X_sq_sub_X :
    Function.Bijective (Algebra.traceForm ℤ (AdjoinRoot (X ^ 2 - X : ℤ[X]))) := by
  rw [bijective_toLin_traceForm_iff_separable monic_int_X_sq_sub_X]
  refine ⟨-4, 2 * X - 1, ?_⟩
  have hd : (X ^ 2 - X : ℤ[X]).derivative = 2 * X - 1 := by
    simp [derivative_sub]
  rw [hd]
  ring

/-- For the Gaussian integer ring `ℤ[X] / (X ^ 2 + 1)`, the trace pairing is left-separating
(`SeparatingLeft`, since `2 * root` is a non-zero-divisor). -/
theorem separatingLeft_traceForm_int_X_sq_add_one :
    (Algebra.traceForm ℤ (AdjoinRoot (X ^ 2 + 1 : ℤ[X]))).SeparatingLeft :=
  (traceForm_separatingLeft_iff_mem_nonZeroDivisors monic_int_X_sq_add_one).mpr
    mem_nonZeroDivisors_mk_derivative_int_X_sq_add_one

/-- For the Gaussian integer ring `ℤ[X] / (X ^ 2 + 1)`, the trace pairing is NOT bijective onto
the `ℤ`-dual (ramification at `(2)` prevents `X ^ 2 + 1` from being separable over `ℤ`). -/
theorem not_bijective_toLin_traceForm_int_X_sq_add_one :
    ¬Function.Bijective (Algebra.traceForm ℤ (AdjoinRoot (X ^ 2 + 1 : ℤ[X]))) := by
  obtain ⟨_, _, _, _, hnotsurj, _, _⟩ := int_X_sq_add_one_separation
  exact fun hbij ↦ hnotsurj hbij.2

/-- For the dual-number ring `ℤ[X] / (X ^ 2)`, the trace pairing fails even `SeparatingLeft`
(since `2 * root` annihilates `root ≠ 0`). -/
theorem not_separatingLeft_traceForm_int_X_sq :
    ¬(Algebra.traceForm ℤ (AdjoinRoot (X ^ 2 : ℤ[X]))).SeparatingLeft := by
  rw [traceForm_separatingLeft_iff_mem_nonZeroDivisors monic_int_X_sq]
  intro hmem
  have hd : (X ^ 2 : ℤ[X]).derivative = 2 * X := by
    simp
  have hprod : mk (X ^ 2 : ℤ[X]) (X ^ 2 : ℤ[X]).derivative * root (X ^ 2 : ℤ[X]) = 0 := by
    rw [hd, ← mk_X, ← map_mul, show (2 * X : ℤ[X]) * X = 2 * X ^ 2 by ring,
      map_mul, mk_self, mul_zero]
  have hr0 : root (X ^ 2 : ℤ[X]) = 0 := (mem_nonZeroDivisors_iff_left.mp hmem) _ hprod
  have hne : lastCoeff monic_int_X_sq (root (X ^ 2 : ℤ[X])) = 1 := by
    simpa using lastCoeff_root_pow (i := 1) monic_int_X_sq (by simp)
  rw [hr0, map_zero] at hne
  exact zero_ne_one hne

/-- Combined three-regime witness over `ℤ`: `X ^ 2 - X`, `X ^ 2 + 1`, and `X ^ 2` all define
nontrivial monic quotients whose Frobenius equivalence `frobeniusDualEquiv` is bijective, while
their trace pairings realize the unimodular étale regime, the faithful non-unimodular regime, and
the degenerate regime respectively. -/
theorem int_quadratic_three_regime_witness :
    (Nontrivial (AdjoinRoot (X ^ 2 - X : ℤ[X])) ∧
      Function.Bijective (frobeniusDualEquiv monic_int_X_sq_sub_X) ∧
      Function.Bijective (Algebra.traceForm ℤ (AdjoinRoot (X ^ 2 - X : ℤ[X])))) ∧
    (Nontrivial (AdjoinRoot (X ^ 2 + 1 : ℤ[X])) ∧
      Function.Bijective (frobeniusDualEquiv monic_int_X_sq_add_one) ∧
      (Algebra.traceForm ℤ (AdjoinRoot (X ^ 2 + 1 : ℤ[X]))).SeparatingLeft ∧
      ¬Function.Bijective (Algebra.traceForm ℤ (AdjoinRoot (X ^ 2 + 1 : ℤ[X])))) ∧
    (Nontrivial (AdjoinRoot (X ^ 2 : ℤ[X])) ∧
      Function.Bijective (frobeniusDualEquiv monic_int_X_sq) ∧
      ¬(Algebra.traceForm ℤ (AdjoinRoot (X ^ 2 : ℤ[X]))).SeparatingLeft) :=
  ⟨⟨nontrivial_int_X_sq_sub_X, (frobeniusDualEquiv monic_int_X_sq_sub_X).bijective,
      bijective_toLin_traceForm_int_X_sq_sub_X⟩,
    ⟨instNontrivialIntXSqAddOne, (frobeniusDualEquiv monic_int_X_sq_add_one).bijective,
      separatingLeft_traceForm_int_X_sq_add_one,
      not_bijective_toLin_traceForm_int_X_sq_add_one⟩,
    ⟨nontrivial_int_X_sq, (frobeniusDualEquiv monic_int_X_sq).bijective,
      not_separatingLeft_traceForm_int_X_sq⟩⟩

end QuadraticWitnesses

end AdjoinRoot

end
