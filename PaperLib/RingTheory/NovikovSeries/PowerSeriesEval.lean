module

public import PaperLib.RingTheory.NovikovSeries.Residue
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.NovikovSeries.PowerSeries
public import TauCeti.Topology.Algebra.IsUniformGroup.Subring

import TauCeti.RingTheory.NovikovSeries.ExpLog

/-!
# Positive-Period Formal Power Series Evaluation, Inverse Function Theorem, and Binomial Powers

Let `R` be a commutative ring, `H` an additive commutative monoid, and `N : H →+ ℝ` a period
homomorphism. Because the nonnegative Novikov subring `TauCeti.NovikovSeries.nonnegSubring R N` is
complete, Hausdorff, and linearly topologized by the period ideals
`TauCeti.NovikovSeries.periodIdeal R N C`, and every element `a` of the positive-period ideal
`TauCeti.NovikovSeries.posIdeal R N` is topologically nilpotent in `nonnegSubring R N`, formal
power series `f ∈ R⟦X⟧` evaluate canonically at every `a ∈ posIdeal R N`.

This module constructs the continuous `R`-algebra evaluation `evalPosIdeal`, proves its
period-filtration bounds, compatibility with monomial pushforwards `ofPowerSeries`, functoriality
under `mapNonnegSubring`, and associativity with formal power series composition
`PowerSeries.subst`, derives the formal inverse function theorem on `posIdeal R N` and on every
strictly positive period ideal `periodIdeal R N C` (`C > 0`), and develops one-parameter binomial
principal-unit exponentiation `principalUnitBinomialPow` over arbitrary commutative binomial rings
together with its exponential-logarithm formula `exp (q • log u)` and rational exponent laws over
`ℚ`-algebras.

## Main declarations

* `TauCeti.NovikovSeries.evalPosIdeal`: continuous `R`-algebra evaluation
  `R⟦X⟧ →ₐ[R] nonnegSubring R N` at an element `a ∈ posIdeal R N`.
* `TauCeti.NovikovSeries.hasSum_evalPosIdeal`, `TauCeti.NovikovSeries.hasSum_coe_evalPosIdeal`,
  `TauCeti.NovikovSeries.evalPosIdeal_eq_tsum`, `TauCeti.NovikovSeries.coe_evalPosIdeal_eq_tsum`:
  series expansions `∑' n : ℕ, coeff n f • a ^ n` in `nonnegSubring R N` and `NovikovSeries R H N`.
* `TauCeti.NovikovSeries.evalPosIdeal_mem_periodIdeal_of_X_pow_dvd`,
  `TauCeti.NovikovSeries.evalPosIdeal_mem_posIdeal_of_constantCoeff_eq_zero`,
  `TauCeti.NovikovSeries.evalPosIdeal_sub_algebraMap_constantCoeff_mem_posIdeal`,
  `TauCeti.NovikovSeries.periodZeroSlice_evalPosIdeal`,
  `TauCeti.NovikovSeries.coeff_zero_evalPosIdeal`,
  `TauCeti.NovikovSeries.coeff_evalPosIdeal_of_period_eq_zero`: period-ideal filtration bounds,
  positive-ideal preservation, and period-zero slice and coefficient formulas.
* `TauCeti.NovikovSeries.coe_evalPosIdeal_single`,
  `TauCeti.NovikovSeries.mapNonnegSubring_evalPosIdeal`: specialization at a positive-period
  monomial `single γ 1` (`0 < N γ`) recovering `ofPowerSeries γ hγ`, and naturality under
  `mapNonnegSubring`.
* `TauCeti.NovikovSeries.evalPosIdeal_subst`: associativity of `evalPosIdeal` with formal power
  series composition `f.subst g` when `constantCoeff g = 0`.
* `TauCeti.NovikovSeries.posIdealSubstEquiv`, `TauCeti.NovikovSeries.bijOn_evalPosIdeal_posIdeal`,
  `TauCeti.NovikovSeries.periodIdealSubstEquiv`,
  `TauCeti.NovikovSeries.bijOn_evalPosIdeal_periodIdeal`: formal inverse function theorem on
  `posIdeal R N` and on `periodIdeal R N C` (`0 < C`) for `f ∈ R⟦X⟧` with `constantCoeff f = 0` and
  `IsUnit (coeff 1 f)`.
* `TauCeti.NovikovSeries.principalUnitBinomialPow`,
  `TauCeti.NovikovSeries.principalUnitBinomialHom`: binomial principal-unit powers `u ^ t` in
  `(posIdeal R N).principalUnitGroup` over a commutative binomial ring `A` with `[Algebra A R]`,
  bundled as a one-parameter group homomorphism
  `Multiplicative A →* (posIdeal R N).principalUnitGroup`.
* `TauCeti.NovikovSeries.coe_principalUnitBinomialPow_rat`,
  `TauCeti.NovikovSeries.principalUnitBinomialPow_mul_rat`,
  `TauCeti.NovikovSeries.principalUnitBinomialPow_principalUnitBinomialPow_rat`,
  `TauCeti.NovikovSeries.instModuleRatAdditivePrincipalUnitGroup`: over a `ℚ`-algebra `R`,
  identification `u ^ q = exp (q • log u)` and the canonical `ℚ`-module structure on
  `Additive (posIdeal R N).principalUnitGroup` satisfying `(u * v) ^ q = u ^ q * v ^ q` and
  `(u ^ p) ^ q = u ^ (p * q)`.
* `TauCeti.NovikovSeries.exists_posIdealSubstEquiv_single_witness`,
  `TauCeti.NovikovSeries.exists_principalUnitBinomialPow_half_witness`: concrete non-vacuity
  witnesses on `NovikovSeries ℚ ℤ (Int.castAddHom ℝ)`.
-/

public section

noncomputable section

open Filter Topology
open scoped PowerSeries

namespace TauCeti.NovikovSeries

/-! ### Positive-period formal power series evaluation and filtration bounds -/

section Evaluation

variable {R H : Type*} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}

/-- Continuous `R`-algebra evaluation `R⟦X⟧ →ₐ[R] nonnegSubring R N` of univariate formal power
series at an element `a` of the positive-period ideal `posIdeal R N`, sending
`∑ n, c_n X ^ n` to `∑' n, c_n • a ^ n` in the complete linearly topologized subring
`nonnegSubring R N`. -/
def evalPosIdeal {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) :
    R⟦X⟧ →ₐ[R] nonnegSubring R N :=
  let φ : (nonnegSubring R N)⟦X⟧ →ₐ[nonnegSubring R N] nonnegSubring R N :=
    PowerSeries.aeval (R := nonnegSubring R N) (S := nonnegSubring R N)
      (isTopologicallyNilpotent_of_mem_posIdeal' ha)
  let ψ : R⟦X⟧ →+* (nonnegSubring R N)⟦X⟧ :=
    PowerSeries.map (algebraMap R (nonnegSubring R N))
  { toFun := fun f ↦ φ (ψ f)
    map_one' := by rw [_root_.map_one ψ, _root_.map_one φ]
    map_mul' := fun f g ↦ by rw [_root_.map_mul ψ, _root_.map_mul φ]
    map_zero' := by rw [_root_.map_zero ψ, _root_.map_zero φ]
    map_add' := fun f g ↦ by rw [_root_.map_add ψ, _root_.map_add φ]
    commutes' := fun r ↦ by
      dsimp only [φ, ψ]
      rw [PowerSeries.algebraMap_eq, PowerSeries.map_C, PowerSeries.aeval_C,
        Algebra.algebraMap_self_apply] }

/-- Explicit formula for `evalPosIdeal` via self-base continuous evaluation `PowerSeries.aeval` on
`nonnegSubring R N` applied to coefficientwise scalar extension. -/
theorem evalPosIdeal_def {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) (f : R⟦X⟧) :
    evalPosIdeal ha f =
      PowerSeries.aeval (R := nonnegSubring R N) (S := nonnegSubring R N)
        (isTopologicallyNilpotent_of_mem_posIdeal' ha)
        (PowerSeries.map (algebraMap R (nonnegSubring R N)) f) := by
  rfl

/-- For `a ∈ posIdeal R N` and `f ∈ R⟦X⟧`, the series `∑ n, coeff n f • a ^ n` converges in
`nonnegSubring R N` to `evalPosIdeal ha f`. -/
theorem hasSum_evalPosIdeal {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) (f : R⟦X⟧) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n f • a ^ n) (evalPosIdeal ha f) := by
  rw [evalPosIdeal_def]
  convert PowerSeries.hasSum_aeval (R := nonnegSubring R N) (S := nonnegSubring R N)
    (isTopologicallyNilpotent_of_mem_posIdeal' ha)
    (PowerSeries.map (algebraMap R (nonnegSubring R N)) f) using 2 with n
  rw [PowerSeries.coeff_map, Algebra.smul_def, Algebra.smul_def]
  rfl

/-- Coerced to `NovikovSeries R H N`, the series `∑ n, coeff n f • (a : NovikovSeries R H N) ^ n`
converges in the period topology to `(evalPosIdeal ha f : NovikovSeries R H N)`. -/
theorem hasSum_coe_evalPosIdeal {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) (f : R⟦X⟧) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n f • (a : NovikovSeries R H N) ^ n)
      (evalPosIdeal ha f : NovikovSeries R H N) := by
  have h := (hasSum_evalPosIdeal ha f).map (nonnegSubring R N).subtype continuous_subtype_val
  simpa [Function.comp_def] using h

/-- Topological sum expansion of `evalPosIdeal ha f` in `nonnegSubring R N`. -/
theorem evalPosIdeal_eq_tsum {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) (f : R⟦X⟧) :
    evalPosIdeal ha f = ∑' n : ℕ, PowerSeries.coeff n f • a ^ n :=
  (hasSum_evalPosIdeal ha f).tsum_eq.symm

/-- Topological sum expansion of `(evalPosIdeal ha f : NovikovSeries R H N)` in
`NovikovSeries R H N`. -/
theorem coe_evalPosIdeal_eq_tsum {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) (f : R⟦X⟧) :
    (evalPosIdeal ha f : NovikovSeries R H N) =
      ∑' n : ℕ, PowerSeries.coeff n f • (a : NovikovSeries R H N) ^ n :=
  (hasSum_coe_evalPosIdeal ha f).tsum_eq.symm

/-- Positive-period power series evaluation of `PowerSeries.X` returns `a`. -/
@[simp, grind =]
theorem evalPosIdeal_X {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) :
    evalPosIdeal ha (PowerSeries.X : R⟦X⟧) = a := by
  rw [evalPosIdeal_def, PowerSeries.map_X, PowerSeries.aeval_X]

/-- Positive-period power series evaluation of a constant power series `PowerSeries.C r` returns
`algebraMap R (nonnegSubring R N) r`. -/
@[simp, grind =]
theorem evalPosIdeal_C {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) (r : R) :
    evalPosIdeal ha (PowerSeries.C r) = algebraMap R (nonnegSubring R N) r :=
  (evalPosIdeal ha).commutes r

/-- Positive-period power series evaluation of `PowerSeries.monomial n r` equals `r • a ^ n`. -/
@[simp, grind =]
theorem evalPosIdeal_monomial {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) (n : ℕ) (r : R) :
    evalPosIdeal ha (PowerSeries.monomial n r) = r • a ^ n := by
  have hmon : (PowerSeries.monomial n r : R⟦X⟧) = PowerSeries.C r * PowerSeries.X ^ n := by
    ext m
    rw [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
  rw [hmon, _root_.map_mul, _root_.map_pow, evalPosIdeal_C, evalPosIdeal_X, Algebra.smul_def]

/-- Positive-period power series evaluation restricts on polynomials `p ∈ R[X]` to ordinary
polynomial evaluation `Polynomial.aeval a p`. -/
@[simp, grind =]
theorem evalPosIdeal_coe_polynomial {a : nonnegSubring R N} (ha : a ∈ posIdeal R N)
    (p : Polynomial R) :
    evalPosIdeal ha (p : R⟦X⟧) = Polynomial.aeval a p := by
  rw [PowerSeries.algHom_coe_eq_aeval, evalPosIdeal_X]

/-- Period-filtration bound for `evalPosIdeal`: if `a ∈ periodIdeal R N C` and `X ^ m ∣ f` in
`R⟦X⟧`, then `evalPosIdeal ha f ∈ periodIdeal R N (m • C)`. -/
theorem evalPosIdeal_mem_periodIdeal_of_X_pow_dvd {a : nonnegSubring R N} (ha : a ∈ posIdeal R N)
    {C : ℝ} (haC : a ∈ periodIdeal R N C) {m : ℕ} {f : R⟦X⟧} (hf : PowerSeries.X ^ m ∣ f) :
    evalPosIdeal ha f ∈ periodIdeal R N (m • C) := by
  obtain ⟨g, rfl⟩ := hf
  rw [_root_.map_mul, _root_.map_pow, evalPosIdeal_X]
  have hm : a ^ m ∈ periodIdeal R N (m • C) :=
    mem_periodIdeal.2 (pow_mem_periodFiltration (mem_periodIdeal.1 haC) m)
  exact (periodIdeal R N (m • C)).mul_mem_right (evalPosIdeal ha g) hm

/-- Coerced period-filtration bound for `evalPosIdeal`: if `a ∈ periodIdeal R N C` and `X ^ m ∣ f`,
then `(evalPosIdeal ha f : NovikovSeries R H N) ∈ periodFiltration R N (m • C)`. -/
theorem coe_evalPosIdeal_mem_periodFiltration_of_X_pow_dvd {a : nonnegSubring R N}
    (ha : a ∈ posIdeal R N) {C : ℝ} (haC : a ∈ periodIdeal R N C) {m : ℕ} {f : R⟦X⟧}
    (hf : PowerSeries.X ^ m ∣ f) :
    (evalPosIdeal ha f : NovikovSeries R H N) ∈ periodFiltration R N (m • C) :=
  mem_periodIdeal.1 (evalPosIdeal_mem_periodIdeal_of_X_pow_dvd ha haC hf)

/-- If `a ∈ periodIdeal R N C` and `constantCoeff f = 0`, then
`evalPosIdeal ha f ∈ periodIdeal R N C`. -/
theorem evalPosIdeal_mem_periodIdeal_of_constantCoeff_eq_zero {a : nonnegSubring R N}
    (ha : a ∈ posIdeal R N) {C : ℝ} (haC : a ∈ periodIdeal R N C) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    evalPosIdeal ha f ∈ periodIdeal R N C := by
  simpa using evalPosIdeal_mem_periodIdeal_of_X_pow_dvd ha haC (m := 1)
    (by simpa using PowerSeries.X_dvd_iff.2 hf)

/-- A formal power series with zero constant term evaluates at any `a ∈ posIdeal R N` to an element
of `posIdeal R N`. -/
theorem evalPosIdeal_mem_posIdeal_of_constantCoeff_eq_zero {a : nonnegSubring R N}
    (ha : a ∈ posIdeal R N) {f : R⟦X⟧} (hf : PowerSeries.constantCoeff f = 0) :
    evalPosIdeal ha f ∈ posIdeal R N := by
  obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.2 hf
  rw [_root_.map_mul, evalPosIdeal_X]
  exact (posIdeal R N).mul_mem_right _ ha

/-- Evaluating `f ∈ R⟦X⟧` at `a ∈ posIdeal R N` is congruent modulo `posIdeal R N` to the embedded
constant term `algebraMap R (nonnegSubring R N) (constantCoeff f)`. -/
theorem evalPosIdeal_sub_algebraMap_constantCoeff_mem_posIdeal {a : nonnegSubring R N}
    (ha : a ∈ posIdeal R N) (f : R⟦X⟧) :
    evalPosIdeal ha f - algebraMap R (nonnegSubring R N) (PowerSeries.constantCoeff f) ∈
      posIdeal R N := by
  rw [← evalPosIdeal_C ha, ← _root_.map_sub]
  exact evalPosIdeal_mem_posIdeal_of_constantCoeff_eq_zero ha (by simp)

/-- The period-zero slice `periodZeroSlice (evalPosIdeal ha f)` equals the embedded constant
coefficient `algebraMap R (AddMonoidAlgebra R (AddMonoidHom.mker N)) (constantCoeff f)`. -/
@[simp, grind =]
theorem periodZeroSlice_evalPosIdeal {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) (f : R⟦X⟧) :
    periodZeroSlice (evalPosIdeal ha f) =
      algebraMap R (AddMonoidAlgebra R (AddMonoidHom.mker N)) (PowerSeries.constantCoeff f) := by
  have hmem := periodZeroSlice_eq_zero_iff.2
    (evalPosIdeal_sub_algebraMap_constantCoeff_mem_posIdeal ha f)
  rw [_root_.map_sub, sub_eq_zero] at hmem
  have hcomm :=
    (quotientPosIdealAlgEquiv (S := R) (R := R) (N := N)).commutes (PowerSeries.constantCoeff f)
  rw [IsScalarTower.algebraMap_apply R (nonnegSubring R N), Ideal.Quotient.algebraMap_eq,
    quotientPosIdealAlgEquiv_mk] at hcomm
  exact hmem.trans hcomm

/-- At `0 : H`, the coefficient of `evalPosIdeal ha f` equals `constantCoeff f`. -/
@[simp, grind =]
theorem coeff_zero_evalPosIdeal {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) (f : R⟦X⟧) :
    (evalPosIdeal ha f : NovikovSeries R H N).coeff 0 = PowerSeries.constantCoeff f := by
  have hmem := mem_posIdeal.1 (evalPosIdeal_sub_algebraMap_constantCoeff_mem_posIdeal ha f) 0
    (map_zero N).le
  rw [AddSubgroupClass.coe_sub, coeff_sub, sub_eq_zero] at hmem
  rw [hmem, coe_algebraMap_nonnegSubring, algebraMap_apply, Algebra.algebraMap_self_apply,
    coeff_single_same]

/-- At any nonzero period-kernel exponent `k ∈ H` (`N k = 0`, `k ≠ 0`), the coefficient of
`evalPosIdeal ha f` vanishes; thus the period-zero slice of `evalPosIdeal ha f` is purely the
constant term `constantCoeff f` at `0`. -/
theorem coeff_evalPosIdeal_of_period_eq_zero {a : nonnegSubring R N} (ha : a ∈ posIdeal R N)
    (f : R⟦X⟧) {k : H} (hk : N k = 0) (hk0 : k ≠ 0) :
    (evalPosIdeal ha f : NovikovSeries R H N).coeff k = 0 := by
  have hmem := mem_posIdeal.1 (evalPosIdeal_sub_algebraMap_constantCoeff_mem_posIdeal ha f) k hk.le
  rw [AddSubgroupClass.coe_sub, coeff_sub, sub_eq_zero] at hmem
  rw [hmem, coe_algebraMap_nonnegSubring, algebraMap_apply, Algebra.algebraMap_self_apply,
    coeff_single_of_ne hk0]

/-- Evaluating `f ∈ R⟦X⟧` at the positive-period monomial `single γ 1` (`0 < N γ`) agrees in
`NovikovSeries R H N` with the monomial pushforward homomorphism `ofPowerSeries γ hγ f`. -/
@[simp, grind =]
theorem coe_evalPosIdeal_single {γ : H} (hγ : 0 < N γ) (f : R⟦X⟧) :
    (evalPosIdeal (single_mem_posIdeal hγ (1 : R)) f : NovikovSeries R H N) =
      ofPowerSeries γ hγ f := by
  have hpoly (p : Polynomial R) :
      (evalPosIdeal (single_mem_posIdeal hγ (1 : R)) (p : R⟦X⟧) : NovikovSeries R H N) =
        ofPowerSeries γ hγ (p : R⟦X⟧) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.coe_add, _root_.map_add, _root_.map_add, AddMemClass.coe_add, hp, hq]
    | monomial n r =>
      rw [Polynomial.coe_monomial, ofPowerSeries_monomial, evalPosIdeal_monomial,
        coe_smul_nonnegSubring, SubmonoidClass.coe_pow, single_pow, one_pow, smul_single,
        smul_eq_mul, mul_one]
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_periodFiltration fun C ↦ ?_)
  obtain ⟨m, hm⟩ := Archimedean.arch C hγ
  let tail : R⟦X⟧ := PowerSeries.X ^ m * PowerSeries.mk fun i ↦ PowerSeries.coeff (i + m) f
  have hdvd : PowerSeries.X ^ m ∣ tail := dvd_mul_right _ _
  have hsingle : (⟨single γ (1 : R), single_mem_nonnegSubring hγ.le 1⟩ : nonnegSubring R N) ∈
      periodIdeal R N (N γ) :=
    mem_periodIdeal.2 (single_mem_periodFiltration γ 1)
  have h1 : (evalPosIdeal (single_mem_posIdeal hγ (1 : R)) tail : NovikovSeries R H N) ∈
      periodFiltration R N C :=
    antitone_periodFiltration hm (mem_periodIdeal.1
      (evalPosIdeal_mem_periodIdeal_of_X_pow_dvd (single_mem_posIdeal hγ (1 : R)) hsingle
        hdvd))
  have h2 : ofPowerSeries γ hγ tail ∈ periodFiltration R N C :=
    antitone_periodFiltration (hm.trans_eq (by rw [nsmul_eq_mul, mul_comm]))
      (ofPowerSeries_mem_periodFiltration hγ hdvd)
  have hf : f = tail + ↑(PowerSeries.trunc m f) := PowerSeries.eq_X_pow_mul_shift_add_trunc m f
  rw [hf, _root_.map_add, _root_.map_add, AddMemClass.coe_add, hpoly, add_sub_add_right_eq_sub]
  exact sub_mem h1 h2

/-- Functoriality of `evalPosIdeal` under Novikov pushforwards `mapNonnegSubring` along a ring
homomorphism `ρ : R →+* S` and a positively period-rescaling exponent homomorphism `φ : H →+ H'`. -/
theorem mapNonnegSubring_evalPosIdeal {S H' : Type*} [CommRing S] [AddCommMonoid H']
    {N' : H' →+ ℝ} (ρ : R →+* S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)
    {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) (f : R⟦X⟧) :
    mapNonnegSubring ρ φ hφ (evalPosIdeal ha f) =
      evalPosIdeal (mapNonnegSubring_mem_posIdeal ρ φ hφ ha) (PowerSeries.map ρ f) := by
  refine ((hasSum_evalPosIdeal ha f).map (mapNonnegSubring ρ φ hφ)
    (continuous_mapNonnegSubring ρ φ hφ)).unique ?_
  convert hasSum_evalPosIdeal (mapNonnegSubring_mem_posIdeal ρ φ hφ ha) (PowerSeries.map ρ f)
    using 2 with n
  rw [Function.comp_apply, mapNonnegSubring_smul, _root_.map_pow, PowerSeries.coeff_map]

end Evaluation

/-! ### Formal power series composition and the formal inverse function theorem -/

section SubstitutionAndInverse

open scoped MvPowerSeries.WithPiTopology

variable {R H : Type*} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}

/-- Associativity of positive-period evaluation with formal power series substitution: for any
`a ∈ posIdeal R N`, `g ∈ R⟦X⟧` with `constantCoeff g = 0`, and `f ∈ R⟦X⟧`, evaluating `f.subst g`
at `a` equals evaluating `f` at `evalPosIdeal ha g ∈ posIdeal R N`. -/
theorem evalPosIdeal_subst {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) (f : R⟦X⟧) :
    evalPosIdeal ha (f.subst g) =
      evalPosIdeal (evalPosIdeal_mem_posIdeal_of_constantCoeff_eq_zero ha hg) f := by
  let ψ : R⟦X⟧ →+* (nonnegSubring R N)⟦X⟧ :=
    PowerSeries.map (algebraMap R (nonnegSubring R N))
  have hcg : PowerSeries.constantCoeff (ψ g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, _root_.map_zero]
  have hg' : PowerSeries.HasSubst (ψ g) := PowerSeries.HasSubst.of_constantCoeff_zero' hcg
  have hmap : ψ (f.subst g) = (ψ f).subst (ψ g) :=
    PowerSeries.map_subst (.of_constantCoeff_zero' hg) f
  have hcont : Continuous (PowerSeries.aeval (R := nonnegSubring R N) (S := nonnegSubring R N)
      (isTopologicallyNilpotent_of_mem_posIdeal' ha)) :=
    PowerSeries.continuous_aeval (R := nonnegSubring R N) (S := nonnegSubring R N)
      (isTopologicallyNilpotent_of_mem_posIdeal' ha)
  have hb : PowerSeries.HasEval
      (PowerSeries.aeval (R := nonnegSubring R N) (S := nonnegSubring R N)
        (isTopologicallyNilpotent_of_mem_posIdeal' ha) (ψ g)) :=
    isTopologicallyNilpotent_of_mem_posIdeal'
      (evalPosIdeal_mem_posIdeal_of_constantCoeff_eq_zero ha hg)
  rw [evalPosIdeal_def, hmap,
    PowerSeries.aeval_subst (R := nonnegSubring R N) (S := nonnegSubring R N)
      (T := nonnegSubring R N) hg' hcont hb (ψ f), evalPosIdeal_def]
  rfl

/-- **Formal inverse function theorem on `posIdeal R N`.** Any formal power series `f ∈ R⟦X⟧` with
`constantCoeff f = 0` and unit linear coefficient `IsUnit (coeff 1 f)` induces a bijection of
`posIdeal R N` onto itself via `a ↦ evalPosIdeal a.2 f`, with explicit inverse given by evaluating
the compositional inverse `f.substInvOfIsUnit hf1`. -/
def posIdealSubstEquiv {f : R⟦X⟧} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) : posIdeal R N ≃ posIdeal R N where
  toFun a := ⟨evalPosIdeal a.2 f, evalPosIdeal_mem_posIdeal_of_constantCoeff_eq_zero a.2 hf0⟩
  invFun b := ⟨evalPosIdeal b.2 (f.substInvOfIsUnit hf1),
    evalPosIdeal_mem_posIdeal_of_constantCoeff_eq_zero b.2
      (PowerSeries.constantCoeff_substInvOfIsUnit f hf1)⟩
  left_inv a := Subtype.ext <| by
    dsimp only
    rw [← evalPosIdeal_subst a.2 hf0, f.subst_substInvOfIsUnit_left hf0 hf1, evalPosIdeal_X]
  right_inv b := Subtype.ext <| by
    dsimp only
    rw [← evalPosIdeal_subst b.2 (PowerSeries.constantCoeff_substInvOfIsUnit f hf1),
      f.subst_substInvOfIsUnit_right hf0 hf1, evalPosIdeal_X]

/-- Explicit definition of `posIdealSubstEquiv`. -/
theorem posIdealSubstEquiv_def {f : R⟦X⟧} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) (a : posIdeal R N) :
    posIdealSubstEquiv hf0 hf1 a =
      ⟨evalPosIdeal a.2 f, evalPosIdeal_mem_posIdeal_of_constantCoeff_eq_zero a.2 hf0⟩ := by
  rfl

/-- Underlying element in `nonnegSubring R N` of `posIdealSubstEquiv hf0 hf1 a`. -/
@[simp, grind =]
theorem coe_posIdealSubstEquiv_apply {f : R⟦X⟧} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) (a : posIdeal R N) :
    (posIdealSubstEquiv hf0 hf1 a : nonnegSubring R N) = evalPosIdeal a.2 f := by
  rfl

/-- Underlying element in `nonnegSubring R N` of `(posIdealSubstEquiv hf0 hf1).symm b`. -/
@[simp, grind =]
theorem coe_posIdealSubstEquiv_symm_apply {f : R⟦X⟧} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) (b : posIdeal R N) :
    ((posIdealSubstEquiv hf0 hf1).symm b : nonnegSubring R N) =
      evalPosIdeal b.2 (f.substInvOfIsUnit hf1) := by
  rfl

/-- Set-level bijectivity of power series evaluation `a ↦ ∑' n : ℕ, coeff n f • a ^ n` on
`posIdeal R N` for any `f ∈ R⟦X⟧` with `constantCoeff f = 0` and `IsUnit (coeff 1 f)`. -/
theorem bijOn_evalPosIdeal_posIdeal {f : R⟦X⟧} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    Set.BijOn (fun a : nonnegSubring R N ↦ ∑' n : ℕ, PowerSeries.coeff n f • a ^ n)
      (posIdeal R N : Set (nonnegSubring R N))
      (posIdeal R N : Set (nonnegSubring R N)) := by
  refine ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_, fun b hb ↦ ?_⟩
  · dsimp only
    rw [← evalPosIdeal_eq_tsum ha]
    exact evalPosIdeal_mem_posIdeal_of_constantCoeff_eq_zero ha hf0
  · dsimp only at heq
    rw [← evalPosIdeal_eq_tsum ha₁, ← evalPosIdeal_eq_tsum ha₂] at heq
    have hsub : posIdealSubstEquiv hf0 hf1 ⟨a₁, ha₁⟩ = posIdealSubstEquiv hf0 hf1 ⟨a₂, ha₂⟩ :=
      Subtype.ext heq
    exact congrArg Subtype.val ((posIdealSubstEquiv hf0 hf1).injective hsub)
  · refine ⟨(posIdealSubstEquiv hf0 hf1).symm ⟨b, hb⟩,
      ((posIdealSubstEquiv hf0 hf1).symm ⟨b, hb⟩).2, ?_⟩
    dsimp only
    rw [← evalPosIdeal_eq_tsum ((posIdealSubstEquiv hf0 hf1).symm ⟨b, hb⟩).2]
    exact congrArg Subtype.val ((posIdealSubstEquiv hf0 hf1).apply_symm_apply ⟨b, hb⟩)

/-- **Formal inverse function theorem on positive period ideals `periodIdeal R N C` (`C > 0`).**
Any `f ∈ R⟦X⟧` with `constantCoeff f = 0` and `IsUnit (coeff 1 f)` induces a bijection of
`periodIdeal R N C` onto itself via evaluation, with inverse given by evaluating
`f.substInvOfIsUnit hf1`. -/
def periodIdealSubstEquiv {C : ℝ} (hC : 0 < C) {f : R⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    periodIdeal R N C ≃ periodIdeal R N C where
  toFun a :=
    ⟨evalPosIdeal (periodIdeal_le_posIdeal hC a.2) f,
      evalPosIdeal_mem_periodIdeal_of_constantCoeff_eq_zero
        (periodIdeal_le_posIdeal hC a.2) a.2 hf0⟩
  invFun b :=
    ⟨evalPosIdeal (periodIdeal_le_posIdeal hC b.2) (f.substInvOfIsUnit hf1),
      evalPosIdeal_mem_periodIdeal_of_constantCoeff_eq_zero
        (periodIdeal_le_posIdeal hC b.2) b.2
        (PowerSeries.constantCoeff_substInvOfIsUnit f hf1)⟩
  left_inv a := Subtype.ext <| by
    dsimp only
    rw [← evalPosIdeal_subst (periodIdeal_le_posIdeal hC a.2) hf0,
      f.subst_substInvOfIsUnit_left hf0 hf1, evalPosIdeal_X]
  right_inv b := Subtype.ext <| by
    dsimp only
    rw [← evalPosIdeal_subst (periodIdeal_le_posIdeal hC b.2)
        (PowerSeries.constantCoeff_substInvOfIsUnit f hf1),
      f.subst_substInvOfIsUnit_right hf0 hf1, evalPosIdeal_X]

/-- Explicit definition of `periodIdealSubstEquiv`. -/
theorem periodIdealSubstEquiv_def {C : ℝ} (hC : 0 < C) {f : R⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (a : periodIdeal R N C) :
    periodIdealSubstEquiv hC hf0 hf1 a =
      ⟨evalPosIdeal (periodIdeal_le_posIdeal hC a.2) f,
        evalPosIdeal_mem_periodIdeal_of_constantCoeff_eq_zero
          (periodIdeal_le_posIdeal hC a.2) a.2 hf0⟩ := by
  rfl

/-- Underlying element in `nonnegSubring R N` of `periodIdealSubstEquiv hC hf0 hf1 a`. -/
@[simp, grind =]
theorem coe_periodIdealSubstEquiv_apply {C : ℝ} (hC : 0 < C) {f : R⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (a : periodIdeal R N C) :
    (periodIdealSubstEquiv hC hf0 hf1 a : nonnegSubring R N) =
      evalPosIdeal (periodIdeal_le_posIdeal hC a.2) f := by
  rfl

/-- Underlying element in `nonnegSubring R N` of `(periodIdealSubstEquiv hC hf0 hf1).symm b`. -/
@[simp, grind =]
theorem coe_periodIdealSubstEquiv_symm_apply {C : ℝ} (hC : 0 < C) {f : R⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (b : periodIdeal R N C) :
    ((periodIdealSubstEquiv hC hf0 hf1).symm b : nonnegSubring R N) =
      evalPosIdeal (periodIdeal_le_posIdeal hC b.2) (f.substInvOfIsUnit hf1) := by
  rfl

/-- Set-level bijectivity of power series evaluation `a ↦ ∑' n : ℕ, coeff n f • a ^ n` on
`periodIdeal R N C` (`0 < C`) for any `f ∈ R⟦X⟧` with `constantCoeff f = 0` and
`IsUnit (coeff 1 f)`. -/
theorem bijOn_evalPosIdeal_periodIdeal {C : ℝ} (hC : 0 < C) {f : R⟦X⟧}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    Set.BijOn (fun a : nonnegSubring R N ↦ ∑' n : ℕ, PowerSeries.coeff n f • a ^ n)
      (periodIdeal R N C : Set (nonnegSubring R N))
      (periodIdeal R N C : Set (nonnegSubring R N)) := by
  refine ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_, fun b hb ↦ ?_⟩
  · dsimp only
    rw [← evalPosIdeal_eq_tsum (periodIdeal_le_posIdeal hC ha)]
    exact evalPosIdeal_mem_periodIdeal_of_constantCoeff_eq_zero
      (periodIdeal_le_posIdeal hC ha) ha hf0
  · dsimp only at heq
    rw [← evalPosIdeal_eq_tsum (periodIdeal_le_posIdeal hC ha₁),
      ← evalPosIdeal_eq_tsum (periodIdeal_le_posIdeal hC ha₂)] at heq
    have hsub : periodIdealSubstEquiv hC hf0 hf1 ⟨a₁, ha₁⟩ =
        periodIdealSubstEquiv hC hf0 hf1 ⟨a₂, ha₂⟩ :=
      Subtype.ext heq
    exact congrArg Subtype.val ((periodIdealSubstEquiv hC hf0 hf1).injective hsub)
  · refine ⟨(periodIdealSubstEquiv hC hf0 hf1).symm ⟨b, hb⟩,
      ((periodIdealSubstEquiv hC hf0 hf1).symm ⟨b, hb⟩).2, ?_⟩
    dsimp only
    rw [← evalPosIdeal_eq_tsum
      (periodIdeal_le_posIdeal hC ((periodIdealSubstEquiv hC hf0 hf1).symm ⟨b, hb⟩).2)]
    exact congrArg Subtype.val ((periodIdealSubstEquiv hC hf0 hf1).apply_symm_apply ⟨b, hb⟩)

end SubstitutionAndInverse

/-! ### Binomial principal-unit exponentiation over commutative binomial rings -/

section BinomialPowers

variable {A R H : Type*} [CommRing A] [BinomialRing A] [CommRing R] [Algebra A R]
  [AddCommMonoid H] {N : H →+ ℝ}

/-- Binomial power `u ^ t ∈ (posIdeal R N).principalUnitGroup` of a principal unit
`u ∈ 1 + posIdeal R N` by an exponent `t` in a commutative binomial ring `A` over which `R` is an
algebra, defined by evaluating `PowerSeries.binomialSeries R t` at `u - 1 ∈ posIdeal R N`. -/
def principalUnitBinomialPow (u : (posIdeal R N).principalUnitGroup) (t : A) :
    (posIdeal R N).principalUnitGroup where
  val :=
    { val := evalPosIdeal (Ideal.mem_principalUnitGroup.1 u.2) (PowerSeries.binomialSeries R t)
      inv := evalPosIdeal (Ideal.mem_principalUnitGroup.1 u.2) (PowerSeries.binomialSeries R (-t))
      val_inv := by
        rw [← _root_.map_mul, ← PowerSeries.binomialSeries_add, add_neg_cancel,
          PowerSeries.binomialSeries_zero, _root_.map_one]
      inv_val := by
        rw [← _root_.map_mul, ← PowerSeries.binomialSeries_add, neg_add_cancel,
          PowerSeries.binomialSeries_zero, _root_.map_one] }
  property := Ideal.mem_principalUnitGroup.2 <| by
    simpa using evalPosIdeal_sub_algebraMap_constantCoeff_mem_posIdeal
      (Ideal.mem_principalUnitGroup.1 u.2) (PowerSeries.binomialSeries R t)

/-- Underlying element in `nonnegSubring R N` of `principalUnitBinomialPow u t`. -/
@[simp, grind =]
theorem coe_principalUnitBinomialPow (u : (posIdeal R N).principalUnitGroup) (t : A) :
    ((principalUnitBinomialPow u t : (nonnegSubring R N)ˣ) : nonnegSubring R N) =
      evalPosIdeal (Ideal.mem_principalUnitGroup.1 u.2) (PowerSeries.binomialSeries R t) := by
  rfl

/-- Binomial principal-unit exponentiation preserves every period congruence: if
`u - 1 ∈ periodIdeal R N C`, then `u ^ t - 1 ∈ periodIdeal R N C`. -/
theorem principalUnitBinomialPow_sub_one_mem_periodIdeal {C : ℝ}
    (u : (posIdeal R N).principalUnitGroup)
    (huC : ((u : (nonnegSubring R N)ˣ) : nonnegSubring R N) - 1 ∈ periodIdeal R N C) (t : A) :
    ((principalUnitBinomialPow u t : (nonnegSubring R N)ˣ) : nonnegSubring R N) - 1 ∈
      periodIdeal R N C := by
  have hu : ((u : (nonnegSubring R N)ˣ) : nonnegSubring R N) - 1 ∈ posIdeal R N :=
    Ideal.mem_principalUnitGroup.1 u.2
  have hsub : evalPosIdeal hu (PowerSeries.binomialSeries R t) - 1 =
      evalPosIdeal hu (PowerSeries.binomialSeries R t - 1) := by
    rw [_root_.map_sub, _root_.map_one]
  rw [coe_principalUnitBinomialPow, hsub]
  exact evalPosIdeal_mem_periodIdeal_of_constantCoeff_eq_zero hu huC (by simp)

/-- Binomial power at exponent `0` is `1`. -/
@[simp, grind =]
theorem principalUnitBinomialPow_zero (u : (posIdeal R N).principalUnitGroup) :
    principalUnitBinomialPow u (0 : A) = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp

/-- Additive-to-multiplicative law `u ^ (s + t) = u ^ s * u ^ t` for binomial principal-unit
powers, proved from the formal Chu--Vandermonde identity `PowerSeries.binomialSeries_add`. -/
theorem principalUnitBinomialPow_add (u : (posIdeal R N).principalUnitGroup) (s t : A) :
    principalUnitBinomialPow u (s + t) =
      principalUnitBinomialPow u s * principalUnitBinomialPow u t := by
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, coe_principalUnitBinomialPow, coe_principalUnitBinomialPow,
    coe_principalUnitBinomialPow, PowerSeries.binomialSeries_add, _root_.map_mul]

/-- Binomial power at a natural-number cast `(d : A)` agrees with the ordinary power `u ^ d`. -/
@[simp, grind =]
theorem principalUnitBinomialPow_natCast (u : (posIdeal R N).principalUnitGroup) (d : ℕ) :
    principalUnitBinomialPow u (d : A) = u ^ d := by
  apply Subtype.ext
  apply Units.ext
  rw [coe_principalUnitBinomialPow, PowerSeries.binomialSeries_nat, _root_.map_pow, _root_.map_add,
    _root_.map_one, evalPosIdeal_X, add_sub_cancel, Subgroup.coe_pow, Units.val_pow_eq_pow_val]

/-- Binomial power at exponent `1` recovers `u`. -/
@[simp, grind =]
theorem principalUnitBinomialPow_one (u : (posIdeal R N).principalUnitGroup) :
    principalUnitBinomialPow u (1 : A) = u := by
  simpa using principalUnitBinomialPow_natCast u 1

/-- Binomial power at `-t` is the multiplicative inverse `(u ^ t)⁻¹`. -/
theorem principalUnitBinomialPow_neg (u : (posIdeal R N).principalUnitGroup) (t : A) :
    principalUnitBinomialPow u (-t) = (principalUnitBinomialPow u t)⁻¹ := by
  apply mul_left_cancel (a := principalUnitBinomialPow u t)
  rw [← principalUnitBinomialPow_add, add_neg_cancel, principalUnitBinomialPow_zero, mul_inv_cancel]

/-- Binomial power at an integer cast `(z : A)` agrees with the group power `u ^ z`. -/
@[simp, grind =]
theorem principalUnitBinomialPow_intCast (u : (posIdeal R N).principalUnitGroup) (z : ℤ) :
    principalUnitBinomialPow u (z : A) = u ^ z := by
  cases z with
  | ofNat d => simp
  | negSucc d =>
    rw [Int.cast_negSucc, principalUnitBinomialPow_neg, principalUnitBinomialPow_natCast,
      zpow_negSucc]

variable (A) in
/-- One-parameter group homomorphism `Multiplicative A →* (posIdeal R N).principalUnitGroup`
sending `t` to `principalUnitBinomialPow u t.toAdd`. -/
def principalUnitBinomialHom (u : (posIdeal R N).principalUnitGroup) :
    Multiplicative A →* (posIdeal R N).principalUnitGroup where
  toFun t := principalUnitBinomialPow u t.toAdd
  map_one' := principalUnitBinomialPow_zero u
  map_mul' s t := principalUnitBinomialPow_add u s.toAdd t.toAdd

/-- Evaluating `principalUnitBinomialHom A u` at `t` gives `principalUnitBinomialPow u t.toAdd`. -/
@[simp, grind =]
theorem principalUnitBinomialHom_apply (u : (posIdeal R N).principalUnitGroup)
    (t : Multiplicative A) :
    principalUnitBinomialHom A u t = principalUnitBinomialPow u t.toAdd := by
  rfl

/-- Binomial power of the identity principal unit `1` is `1` at every exponent `t : A`. -/
@[simp, grind =]
theorem principalUnitBinomialPow_one_base (t : A) :
    principalUnitBinomialPow (1 : (posIdeal R N).principalUnitGroup) t = 1 := by
  apply Subtype.ext
  apply Units.ext
  have h1 : (((1 : (posIdeal R N).principalUnitGroup) : (nonnegSubring R N)ˣ) :
      nonnegSubring R N) - 1 = 0 := sub_self 1
  have h0 : (0 : nonnegSubring R N) ∈ posIdeal R N := (posIdeal R N).zero_mem
  have heq : evalPosIdeal (Ideal.mem_principalUnitGroup.1
        (1 : (posIdeal R N).principalUnitGroup).2) (PowerSeries.binomialSeries R t) =
      evalPosIdeal h0 (PowerSeries.binomialSeries R t) := by
    rw [evalPosIdeal_eq_tsum, evalPosIdeal_eq_tsum, h1]
  rw [coe_principalUnitBinomialPow, heq, Subgroup.coe_one, Units.val_one]
  have hsub := PowerSeries.eq_X_mul_shift_add_const (PowerSeries.binomialSeries R t)
  rw [hsub, _root_.map_add, _root_.map_mul, evalPosIdeal_X, zero_mul, zero_add, evalPosIdeal_C,
    PowerSeries.binomialSeries_constantCoeff, _root_.map_one]

end BinomialPowers

/-! ### Rational principal-unit exponentiation via exponential and logarithm -/

section RationalPowers

variable {R H : Type*} [CommRing R] [Algebra ℚ R] [AddCommMonoid H] {N : H →+ ℝ}

private theorem principalUnitGroup_pow_injective {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (fun u : (posIdeal R N).principalUnitGroup ↦ u ^ m) := by
  intro u v (huv : u ^ m = v ^ m)
  apply (expMulEquiv R N).symm.injective
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  have hpow (w : (posIdeal R N).principalUnitGroup) :
      (((expMulEquiv R N).symm (w ^ m)).toAdd : nonnegSubring R N) =
        (m : ℚ) • (((expMulEquiv R N).symm w).toAdd : nonnegSubring R N) := by
    rw [_root_.map_pow ((expMulEquiv R N).symm), toAdd_pow, AddSubmonoidClass.coe_nsmul,
      Nat.cast_smul_eq_nsmul ℚ]
  have h1 : (((expMulEquiv R N).symm (u ^ m)).toAdd : nonnegSubring R N) =
      (((expMulEquiv R N).symm (v ^ m)).toAdd : nonnegSubring R N) := by
    rw [huv]
  rw [hpow, hpow] at h1
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h2 := congrArg ((m : ℚ)⁻¹ • ·) h1
  simpa [smul_smul, inv_mul_cancel₀ hmQ] using h2

private def principalUnitRatExpHom (u : (posIdeal R N).principalUnitGroup) :
    Multiplicative ℚ →* (posIdeal R N).principalUnitGroup where
  toFun q :=
    expMulEquiv R N (.ofAdd ⟨q.toAdd • (((expMulEquiv R N).symm u).toAdd : nonnegSubring R N), by
      rw [Algebra.smul_def]
      exact (posIdeal R N).mul_mem_left _ ((expMulEquiv R N).symm u).toAdd.2⟩)
  map_one' := by
    convert (expMulEquiv R N).map_one using 2
    rw [ofAdd_eq_one]
    ext : 1
    simp
  map_mul' p q := by
    rw [← _root_.map_mul, ← ofAdd_add]
    congr 2
    ext : 1
    simp [add_smul]

/-- Over a commutative `ℚ`-algebra `R`, the binomial power `principalUnitBinomialPow u q` at any
rational exponent `q : ℚ` coincides with `exp (q • log u)` in `nonnegSubring R N`. -/
theorem coe_principalUnitBinomialPow_rat (u : (posIdeal R N).principalUnitGroup) (q : ℚ) :
    ((principalUnitBinomialPow u q : (nonnegSubring R N)ˣ) : nonnegSubring R N) =
      NormedSpace.exp (q • NormedSpace.log ((u : (nonnegSubring R N)ˣ) : nonnegSubring R N)) := by
  have heq : principalUnitBinomialPow u q = principalUnitRatExpHom u (.ofAdd q) := by
    apply principalUnitGroup_pow_injective q.pos.ne'
    dsimp only
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := Rat.den_mul_eq_num q
    have hnsmul :
        ∀ k : ℕ, principalUnitBinomialPow u (k • q) = principalUnitBinomialPow u q ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, principalUnitBinomialPow_add, ih, pow_succ]
    have hleft : principalUnitBinomialPow u q ^ q.den = u ^ q.num := by
      rw [← hnsmul, nsmul_eq_mul, hq, principalUnitBinomialPow_intCast]
    have hone : principalUnitRatExpHom u (.ofAdd 1) = u := by
      dsimp only [principalUnitRatExpHom, MonoidHom.coe_mk, OneHom.coe_mk]
      convert (expMulEquiv R N).apply_symm_apply u using 2
      apply Multiplicative.toAdd.injective
      ext : 1
      simp
    have hright : principalUnitRatExpHom u (.ofAdd q) ^ q.den = u ^ q.num := by
      rw [← _root_.map_pow, ← ofAdd_nsmul, nsmul_eq_mul, hq,
        show (q.num : ℚ) = q.num • (1 : ℚ) by simp, ofAdd_zsmul, _root_.map_zpow, hone]
    rw [hleft, hright]
  rw [heq, principalUnitRatExpHom, MonoidHom.coe_mk, OneHom.coe_mk, coe_expMulEquiv_apply]
  dsimp only [toAdd_ofAdd]
  rw [coe_expMulEquiv_symm_apply]

/-- Over a commutative `ℚ`-algebra `R`, rational binomial exponentiation distributes over
principal-unit multiplication: `(u * v) ^ q = u ^ q * v ^ q`. -/
theorem principalUnitBinomialPow_mul_rat (u v : (posIdeal R N).principalUnitGroup) (q : ℚ) :
    principalUnitBinomialPow (u * v) q =
      principalUnitBinomialPow u q * principalUnitBinomialPow v q := by
  apply Subtype.ext
  apply Units.ext
  have hu : IsTopologicallyNilpotent (((u : (nonnegSubring R N)ˣ) : nonnegSubring R N) - 1) :=
    isTopologicallyNilpotent_of_mem_posIdeal' (Ideal.mem_principalUnitGroup.1 u.2)
  have hv : IsTopologicallyNilpotent (((v : (nonnegSubring R N)ˣ) : nonnegSubring R N) - 1) :=
    isTopologicallyNilpotent_of_mem_posIdeal' (Ideal.mem_principalUnitGroup.1 v.2)
  have hqu : IsTopologicallyNilpotent
      (q • NormedSpace.log ((u : (nonnegSubring R N)ˣ) : nonnegSubring R N)) := by
    rw [Algebra.smul_def]
    exact hu.log.mul_left _
  have hqv : IsTopologicallyNilpotent
      (q • NormedSpace.log ((v : (nonnegSubring R N)ˣ) : nonnegSubring R N)) := by
    rw [Algebra.smul_def]
    exact hv.log.mul_left _
  rw [Subgroup.coe_mul, Units.val_mul, coe_principalUnitBinomialPow_rat,
    coe_principalUnitBinomialPow_rat, coe_principalUnitBinomialPow_rat, Subgroup.coe_mul,
    Units.val_mul, hu.log_mul hv, smul_add, hqu.exp_add hqv]

/-- Over a commutative `ℚ`-algebra `R`, iterated rational binomial powers multiply exponents:
`(u ^ p) ^ q = u ^ (p * q)`. -/
theorem principalUnitBinomialPow_principalUnitBinomialPow_rat
    (u : (posIdeal R N).principalUnitGroup) (p q : ℚ) :
    principalUnitBinomialPow (principalUnitBinomialPow u p) q =
      principalUnitBinomialPow u (p * q) := by
  apply Subtype.ext
  apply Units.ext
  have hu : IsTopologicallyNilpotent (((u : (nonnegSubring R N)ˣ) : nonnegSubring R N) - 1) :=
    isTopologicallyNilpotent_of_mem_posIdeal' (Ideal.mem_principalUnitGroup.1 u.2)
  have hpu : IsTopologicallyNilpotent
      (p • NormedSpace.log ((u : (nonnegSubring R N)ˣ) : nonnegSubring R N)) := by
    rw [Algebra.smul_def]
    exact hu.log.mul_left _
  rw [coe_principalUnitBinomialPow_rat, coe_principalUnitBinomialPow_rat,
    coe_principalUnitBinomialPow_rat, hpu.log_exp, smul_smul, mul_comm q p]

/-- Canonical `ℚ`-module (`ℚ`-vector space) structure on the additive principal-unit group
`Additive (posIdeal R N).principalUnitGroup` over a commutative `ℚ`-algebra `R`, defined by
rational binomial exponentiation `q • .ofMul u = .ofMul (principalUnitBinomialPow u q)` (which
coincides with `exp (q • log u)`). -/
instance instModuleRatAdditivePrincipalUnitGroup :
    Module ℚ (Additive (posIdeal R N).principalUnitGroup) where
  smul q x := Additive.ofMul (principalUnitBinomialPow (Additive.toMul x) q)
  one_smul x := by
    change Additive.ofMul (principalUnitBinomialPow (Additive.toMul x) (1 : ℚ)) = x
    rw [principalUnitBinomialPow_one, ofMul_toMul]
  mul_smul p q x := by
    change Additive.ofMul (principalUnitBinomialPow (Additive.toMul x) (p * q)) =
      Additive.ofMul (principalUnitBinomialPow (principalUnitBinomialPow (Additive.toMul x) q) p)
    rw [principalUnitBinomialPow_principalUnitBinomialPow_rat, mul_comm]
  smul_zero q := by
    change Additive.ofMul (principalUnitBinomialPow (1 : (posIdeal R N).principalUnitGroup) q) = 0
    rw [principalUnitBinomialPow_one_base, ofMul_one]
  smul_add q x y := by
    change Additive.ofMul (principalUnitBinomialPow (Additive.toMul x * Additive.toMul y) q) =
      Additive.ofMul (principalUnitBinomialPow (Additive.toMul x) q) +
        Additive.ofMul (principalUnitBinomialPow (Additive.toMul y) q)
    rw [principalUnitBinomialPow_mul_rat, ofMul_mul]
  add_smul p q x := by
    change Additive.ofMul (principalUnitBinomialPow (Additive.toMul x) (p + q)) =
      Additive.ofMul (principalUnitBinomialPow (Additive.toMul x) p) +
        Additive.ofMul (principalUnitBinomialPow (Additive.toMul x) q)
    rw [principalUnitBinomialPow_add, ofMul_mul]
  zero_smul x := by
    change Additive.ofMul (principalUnitBinomialPow (Additive.toMul x) (0 : ℚ)) = 0
    rw [principalUnitBinomialPow_zero, ofMul_one]

/-- Definition of the `ℚ`-scalar action on `Additive (posIdeal R N).principalUnitGroup`. -/
theorem smul_rat_additive_principalUnitGroup_def (q : ℚ)
    (u : (posIdeal R N).principalUnitGroup) :
    q • Additive.ofMul u = Additive.ofMul (principalUnitBinomialPow u q) :=
  rfl

/-- Unwrapping `Additive.toMul (q • x)` yields `principalUnitBinomialPow (Additive.toMul x) q`. -/
@[simp, grind =]
theorem toMul_smul_rat_additive_principalUnitGroup (q : ℚ)
    (x : Additive (posIdeal R N).principalUnitGroup) :
    Additive.toMul (q • x) = principalUnitBinomialPow (Additive.toMul x) q :=
  rfl

end RationalPowers

/-! ### Concrete non-vacuity witnesses on `NovikovSeries ℚ ℤ (Int.castAddHom ℝ)` -/

section Witnesses

/-- Concrete witness for `posIdealSubstEquiv`: on `NovikovSeries ℚ ℤ (Int.castAddHom ℝ)`,
evaluating `f(X) = X + X ^ 2` at the positive-period monomial `e ^ 1` yields `e ^ 1 + e ^ 2 ≠ e ^ 1`
and is inverted back to `e ^ 1` by `(posIdealSubstEquiv hf0 hf1).symm`. -/
theorem exists_posIdealSubstEquiv_single_witness :
    ∃ (e1 : posIdeal ℚ (Int.castAddHom ℝ))
      (hf0 : PowerSeries.constantCoeff (PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) = 0)
      (hf1 : IsUnit (PowerSeries.coeff 1 (PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧))),
      ((e1 : nonnegSubring ℚ (Int.castAddHom ℝ)) : NovikovSeries ℚ ℤ (Int.castAddHom ℝ)) =
          single 1 1 ∧
        ((posIdealSubstEquiv hf0 hf1 e1 : nonnegSubring ℚ (Int.castAddHom ℝ)) :
            NovikovSeries ℚ ℤ (Int.castAddHom ℝ)) =
          single 1 1 + single 2 1 ∧
        posIdealSubstEquiv hf0 hf1 e1 ≠ e1 ∧
        (posIdealSubstEquiv hf0 hf1).symm (posIdealSubstEquiv hf0 hf1 e1) = e1 := by
  let N : ℤ →+ ℝ := Int.castAddHom ℝ
  have h1 : (0 : ℝ) < N 1 := by simp [N]
  let e1 : posIdeal ℚ N :=
    ⟨⟨single (1 : ℤ) (1 : ℚ), single_mem_nonnegSubring h1.le 1⟩, single_mem_posIdeal h1 1⟩
  let f : ℚ⟦X⟧ := PowerSeries.X + PowerSeries.X ^ 2
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hf1 : IsUnit (PowerSeries.coeff 1 f) := by simp [f]
  have himg : ((posIdealSubstEquiv hf0 hf1 e1 : nonnegSubring ℚ N) : NovikovSeries ℚ ℤ N) =
      single 1 1 + single 2 1 := by
    rw [coe_posIdealSubstEquiv_apply]
    dsimp only [e1, f]
    rw [coe_evalPosIdeal_single h1, _root_.map_add, _root_.map_pow, ofPowerSeries_X, single_pow,
      one_pow]
    rfl
  refine ⟨e1, hf0, hf1, rfl, himg, ?_, (posIdealSubstEquiv hf0 hf1).symm_apply_apply e1⟩
  intro heq
  have hc := congrArg
    (fun x : posIdeal ℚ N ↦ ((x : nonnegSubring ℚ N) : NovikovSeries ℚ ℤ N).coeff 2) heq
  change ((posIdealSubstEquiv hf0 hf1 e1 : nonnegSubring ℚ N) : NovikovSeries ℚ ℤ N).coeff 2 =
    ((e1 : nonnegSubring ℚ N) : NovikovSeries ℚ ℤ N).coeff 2 at hc
  rw [himg] at hc
  simp [e1] at hc

/-- Concrete witness for `principalUnitBinomialPow`: on `NovikovSeries ℚ ℤ (Int.castAddHom ℝ)`,
raising the principal unit `1 + e ^ 1` to the rational exponent `1 / 2 : ℚ` produces a non-identity
principal unit whose square equals `1 + e ^ 1`. -/
theorem exists_principalUnitBinomialPow_half_witness :
    ∃ u : (posIdeal ℚ (Int.castAddHom ℝ)).principalUnitGroup,
      (((u : (nonnegSubring ℚ (Int.castAddHom ℝ))ˣ) : nonnegSubring ℚ (Int.castAddHom ℝ)) :
          NovikovSeries ℚ ℤ (Int.castAddHom ℝ)) =
        1 + single 1 1 ∧
      principalUnitBinomialPow u (1 / 2 : ℚ) ≠ 1 ∧
      principalUnitBinomialPow u (1 / 2 : ℚ) ^ 2 = u := by
  let N : ℤ →+ ℝ := Int.castAddHom ℝ
  have h1 : (0 : ℝ) < N 1 := by simp [N]
  let u : (posIdeal ℚ N).principalUnitGroup :=
    ⟨unitsOneSubSingle h1 (-1 : ℚ), unitsOneSubSingle_mem_principalUnitGroup_posIdeal h1 (-1)⟩
  have hsq : principalUnitBinomialPow u (1 / 2 : ℚ) ^ 2 = u := by
    have hhalf : (1 / 2 : ℚ) + (1 / 2 : ℚ) = (1 : ℚ) := by norm_num
    rw [sq, ← principalUnitBinomialPow_add, hhalf, principalUnitBinomialPow_one]
  refine ⟨u, ?_, ?_, hsq⟩
  · simp [u, sub_neg_eq_add]
  · intro hv1
    rw [hv1, one_pow] at hsq
    have hc := congrArg (fun w : (posIdeal ℚ N).principalUnitGroup ↦
      (((w : (nonnegSubring ℚ N)ˣ) : nonnegSubring ℚ N) : NovikovSeries ℚ ℤ N).coeff 1) hsq
    simp [u, sub_neg_eq_add] at hc

end Witnesses

end TauCeti.NovikovSeries
