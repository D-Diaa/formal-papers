module

public import PaperLib.NumberTheory.Iwasawa.RelativeNorm
public import TauCeti.RingTheory.Iwasawa.CompletedCoordinate
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map

/-!
# The Iwasawa Power-Series Involution and Group-Algebra Antipode

On the completed group algebra `O[[ℤ_p]]`, group inversion `γ ↦ γ⁻¹` corresponds under the
Iwasawa coordinate `1 + X ↔ γ` to the formal power-series substitution `X ↦ (1 + X)⁻¹ - 1`. Over
any commutative ring `R`, this module defines the substitution parameter
`Iwasawa.involutionParam R = (1 + X)⁻¹ - 1` and the self-inverse `R`-algebra equivalence
`Iwasawa.involution R : R⟦X⟧ ≃ₐ[R] R⟦X⟧`, establishes its unit-factor and ideal-stability laws
for the shifted cyclotomic quotient series `ω_{p, n}` and relative norm transition series
`ν_{p, m, n}`, and proves antipode compatibility with `TauCeti.Iwasawa.completedCoordinate`.

## Main declarations

* `Iwasawa.involutionParam`: the formal power series `(1 + X)⁻¹ - 1` in `R⟦X⟧`.
* `Iwasawa.involution`: the self-inverse `R`-algebra equivalence `R⟦X⟧ ≃ₐ[R] R⟦X⟧` sending
  `f` to `f.subst (involutionParam R)`.
* `Iwasawa.involution_mem_nonZeroDivisors`: preservation of non-zero-divisors under
  `Iwasawa.involution R`.
* `Iwasawa.one_add_X_pow_mul_involution_omegaSeries`, `Iwasawa.involution_omegaSeries`,
  `Iwasawa.associated_involution_omegaSeries`, `Iwasawa.span_involution_omegaSeries`: unit-factor
  identities and principal-ideal stability for `ω_{p, n}`.
* `Iwasawa.one_add_X_pow_mul_involution_nuSeries`, `Iwasawa.involution_nuSeries`,
  `Iwasawa.associated_involution_nuSeries`, `Iwasawa.span_involution_nuSeries`: unit-factor
  identities and principal-ideal stability for `ν_{p, m, n}`.
* `Iwasawa.completedInvolution`, `Iwasawa.completedCoordinate_comp_involution`,
  `Iwasawa.completedCoordinate_involution`: the antipode `R`-algebra involution on `R[[Γ]]` and
  its compatibility with `TauCeti.Iwasawa.completedCoordinate`.
-/

public section

open scoped PowerSeries

namespace Iwasawa

private lemma associated_of_unit_mul {M : Type*} [CommMonoid M] {u x y : M} (hu : IsUnit u)
    (h : x = u * y) : Associated x y :=
  Associated.symm ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm, h]⟩

private lemma span_singleton_eq_of_associated {A : Type*} [CommSemiring A] {a b : A}
    (h : Associated a b) : Ideal.span {a} = Ideal.span {b} :=
  le_antisymm (Ideal.span_singleton_le_span_singleton.mpr h.symm.dvd)
    (Ideal.span_singleton_le_span_singleton.mpr h.dvd)

section PowerSeriesInvolution

variable (R : Type*) [CommRing R]

/-- The formal power series `u_inv(X) = (1 + X)⁻¹ - 1` in `R⟦X⟧` underlying the Iwasawa
involution. -/
noncomputable def involutionParam : R⟦X⟧ :=
  Ring.inverse (1 + PowerSeries.X) - 1

/-- Definitional expansion of `Iwasawa.involutionParam`. -/
theorem involutionParam_def : involutionParam R = Ring.inverse (1 + PowerSeries.X) - 1 :=
  (rfl)

private lemma isUnit_one_add_X : IsUnit (1 + PowerSeries.X : R⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private theorem isUnit_inverse_one_add_X : IsUnit (Ring.inverse (1 + PowerSeries.X : R⟦X⟧)) :=
  isUnit_iff_exists_inv.mpr ⟨1 + PowerSeries.X, Ring.inverse_mul_cancel _ (isUnit_one_add_X R)⟩

/-- Adding `1` to `involutionParam R` recovers `(1 + X)⁻¹` in `R⟦X⟧`. -/
@[simp, grind =]
theorem one_add_involutionParam : 1 + involutionParam R = Ring.inverse (1 + PowerSeries.X) :=
  add_sub_cancel 1 _

/-- Right-inverse identity `(1 + X) * (1 + involutionParam R) = 1` in `R⟦X⟧`. -/
@[grind =]
theorem one_add_X_mul_one_add_involutionParam :
    (1 + PowerSeries.X) * (1 + involutionParam R) = 1 := by
  rw [one_add_involutionParam, Ring.mul_inverse_cancel _ (isUnit_one_add_X R)]

/-- Left-inverse identity `(1 + involutionParam R) * (1 + X) = 1` in `R⟦X⟧`. -/
@[grind =]
theorem one_add_involutionParam_mul_one_add_X :
    (1 + involutionParam R) * (1 + PowerSeries.X) = 1 := by
  rw [mul_comm, one_add_X_mul_one_add_involutionParam]

/-- Clearing denominators gives `(1 + X) * involutionParam R = -X`. -/
theorem one_add_X_mul_involutionParam :
    (1 + PowerSeries.X) * involutionParam R = -PowerSeries.X := by
  linear_combination one_add_X_mul_one_add_involutionParam R

/-- Factorization `involutionParam R = -X * (1 + X)⁻¹` in `R⟦X⟧`. -/
theorem involutionParam_eq_neg_X_mul_inverse :
    involutionParam R = -PowerSeries.X * Ring.inverse (1 + PowerSeries.X) := by
  refine (isUnit_one_add_X R).mul_left_cancel ?_
  rw [one_add_X_mul_involutionParam, mul_comm (-PowerSeries.X), ← mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_one_add_X R), one_mul]

/-- The series `involutionParam R` has constant coefficient `0`. -/
@[simp, grind =]
theorem constantCoeff_involutionParam : PowerSeries.constantCoeff (involutionParam R) = 0 := by
  have h := congrArg (PowerSeries.constantCoeff (R := R))
    (Ring.mul_inverse_cancel _ (isUnit_one_add_X R))
  simp only [map_mul, map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X,
    add_zero, one_mul] at h
  rw [involutionParam_def, map_sub, h, PowerSeries.constantCoeff_one, sub_self]

/-- The degree-`1` coefficient of `involutionParam R` is `-1`. -/
@[simp, grind =]
theorem coeff_one_involutionParam : PowerSeries.coeff 1 (involutionParam R) = -1 := by
  have h := congrArg (PowerSeries.coeff (R := R) 1) (one_add_X_mul_involutionParam R)
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_involutionParam,
    map_neg, PowerSeries.coeff_one_X, add_zero] at h
  exact h

/-- Over a nontrivial commutative ring `R`, `involutionParam R` has formal order `1`. -/
theorem order_involutionParam [Nontrivial R] : (involutionParam R).order = 1 := by
  refine (PowerSeries.order_eq_nat (n := 1)).mpr ⟨?_, fun i hi ↦ ?_⟩
  · rw [coeff_one_involutionParam]
    exact neg_ne_zero.mpr one_ne_zero
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_involutionParam]

/-- Because `involutionParam R` has zero constant coefficient, it can be substituted into any
formal power series over `R`. -/
theorem hasSubst_involutionParam : PowerSeries.HasSubst (involutionParam R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_involutionParam R)

/-- Substituting `involutionParam R` into itself yields `X`. -/
@[simp, grind =]
theorem subst_involutionParam_self :
    (involutionParam R).subst (involutionParam R) = (PowerSeries.X : R⟦X⟧) := by
  let ha := hasSubst_involutionParam R
  let σ : R⟦X⟧ →ₐ[R] R⟦X⟧ := PowerSeries.substAlgHom ha
  have hu : IsUnit (1 + involutionParam R) :=
    isUnit_iff_exists_inv.mpr ⟨1 + PowerSeries.X, one_add_involutionParam_mul_one_add_X R⟩
  have hmul : (1 + involutionParam R) *
      (1 + (involutionParam R).subst (involutionParam R)) = 1 := by
    have h := congrArg σ (one_add_X_mul_one_add_involutionParam R)
    rw [map_mul, map_add, map_one] at h
    have hX : σ PowerSeries.X = involutionParam R := PowerSeries.substAlgHom_X ha
    have hI : σ (involutionParam R) = (involutionParam R).subst (involutionParam R) := by
      rw [PowerSeries.coe_substAlgHom (R := R) (S := R) ha]
    rwa [hX, map_add, map_one, hI] at h
  have h1 : 1 + (involutionParam R).subst (involutionParam R) = 1 + PowerSeries.X :=
    hu.mul_left_cancel (hmul.trans (one_add_involutionParam_mul_one_add_X R).symm)
  exact add_left_cancel h1

/-- The Iwasawa involution on `R⟦X⟧`, bundled as a self-inverse `R`-algebra equivalence sending
`f(X)` to `f((1 + X)⁻¹ - 1)`. -/
noncomputable def involution : R⟦X⟧ ≃ₐ[R] R⟦X⟧ :=
  let ha := hasSubst_involutionParam R
  let σ : R⟦X⟧ →ₐ[R] R⟦X⟧ := PowerSeries.substAlgHom ha
  have hcomp : σ.comp σ = AlgHom.id R R⟦X⟧ := by
    ext f : 1
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    have hc := PowerSeries.coe_substAlgHom (R := R) (S := R) ha
    rw [show ⇑σ = PowerSeries.subst (R := R) (S := R) (involutionParam R) from hc,
      PowerSeries.subst_comp_subst_apply (R := R) (S := R) ha ha,
      subst_involutionParam_self, PowerSeries.X_subst]
  AlgEquiv.ofAlgHom σ σ hcomp hcomp

/-- Definitional expansion of `Iwasawa.involution` via formal power-series substitution. -/
theorem involution_def (f : R⟦X⟧) : involution R f = f.subst (involutionParam R) :=
  congrFun (PowerSeries.coe_substAlgHom (R := R) (S := R) (hasSubst_involutionParam R)) f

/-- `Iwasawa.involution R` is self-inverse as an `R`-algebra equivalence. -/
@[simp, grind =]
theorem involution_symm : (involution R).symm = involution R :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Applying `Iwasawa.involution R` twice is the identity on `R⟦X⟧`. -/
@[simp, grind =]
theorem involution_involution (f : R⟦X⟧) : involution R (involution R f) = f :=
  (involution R).symm_apply_apply f

/-- Self-inverse `RingHomInvPair` instance for `Iwasawa.involution R` as a ring endomorphism. -/
instance instRingHomInvPairInvolution :
    RingHomInvPair (involution R : R⟦X⟧ →+* R⟦X⟧) (involution R : R⟦X⟧ →+* R⟦X⟧) :=
  RingHomInvPair.mk (RingHom.ext (involution_involution R))
    (RingHom.ext (involution_involution R))

/-- Composing `Iwasawa.involution R` with itself yields `AlgEquiv.refl`. -/
@[simp, grind =]
theorem involution_trans_self : (involution R).trans (involution R) = AlgEquiv.refl :=
  AlgEquiv.ext (involution_involution R)

/-- The Iwasawa involution maps `X` to `(1 + X)⁻¹ - 1`. -/
@[simp, grind =]
theorem involution_X : involution R PowerSeries.X = involutionParam R := by
  rw [involution_def, PowerSeries.subst_X (hasSubst_involutionParam R)]

/-- The Iwasawa involution fixes every constant power series `PowerSeries.C r`. -/
@[simp, grind =]
theorem involution_C (r : R) : involution R (PowerSeries.C r) = PowerSeries.C r := by
  rw [involution_def, PowerSeries.subst_C]
  rfl

/-- The Iwasawa involution sends `1 + X` to `(1 + X)⁻¹`. -/
theorem involution_one_add_X :
    involution R (1 + PowerSeries.X) = Ring.inverse (1 + PowerSeries.X) := by
  rw [map_add, map_one, involution_X, one_add_involutionParam]

/-- Right-inverse identity `(1 + X) * involution R (1 + X) = 1` in `R⟦X⟧`. -/
@[grind =]
theorem one_add_X_mul_involution_one_add_X :
    (1 + PowerSeries.X) * involution R (1 + PowerSeries.X) = 1 := by
  rw [involution_one_add_X, Ring.mul_inverse_cancel _ (isUnit_one_add_X R)]

/-- Left-inverse identity `involution R (1 + X) * (1 + X) = 1` in `R⟦X⟧`. -/
@[grind =]
theorem involution_one_add_X_mul_one_add_X :
    involution R (1 + PowerSeries.X) * (1 + PowerSeries.X) = 1 := by
  rw [mul_comm, one_add_X_mul_involution_one_add_X]

/-- The Iwasawa involution sends `(1 + X) ^ k` to `((1 + X)⁻¹) ^ k` for every `k : ℕ`. -/
theorem involution_one_add_X_pow (k : ℕ) :
    involution R ((1 + PowerSeries.X) ^ k) = Ring.inverse (1 + PowerSeries.X) ^ k := by
  rw [map_pow, involution_one_add_X]

/-- Inverse-power identity `(1 + X) ^ k * involution R ((1 + X) ^ k) = 1` in `R⟦X⟧`. -/
@[grind =]
theorem one_add_X_pow_mul_involution_one_add_X_pow (k : ℕ) :
    (1 + PowerSeries.X) ^ k * involution R ((1 + PowerSeries.X) ^ k) = 1 := by
  rw [map_pow, ← mul_pow, one_add_X_mul_involution_one_add_X, one_pow]

/-- The Iwasawa involution preserves constant coefficients of formal power series. -/
@[simp, grind =]
theorem constantCoeff_involution (f : R⟦X⟧) :
    PowerSeries.constantCoeff (involution R f) = PowerSeries.constantCoeff f := by
  rw [involution_def]
  exact PowerSeries.constantCoeff_subst_of_constantCoeff_zero (R := R) (S := R)
    (constantCoeff_involutionParam R) f

/-- The Iwasawa involution preserves the submonoid of non-zero-divisors in `R⟦X⟧`. -/
theorem involution_mem_nonZeroDivisors {a : R⟦X⟧} (ha : a ∈ nonZeroDivisors R⟦X⟧) :
    involution R a ∈ nonZeroDivisors R⟦X⟧ := by
  rw [mem_nonZeroDivisors_iff] at ha ⊢
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 : involution R a * z = 0 := hz
    have h2 := congrArg (involution R) h1
    rw [map_mul, involution_involution, map_zero] at h2
    exact (involution R).injective ((ha.1 _ h2).trans (map_zero _).symm)
  · have h2 := congrArg (involution R) hz
    rw [map_mul, involution_involution, map_zero] at h2
    exact (involution R).injective ((ha.2 _ h2).trans (map_zero _).symm)

variable {R} {S : Type*} [CommRing S]

/-- Coefficientwise ring homomorphisms map `involutionParam R` to `involutionParam S`. -/
@[simp, grind =]
theorem map_involutionParam (φ : R →+* S) :
    PowerSeries.map φ (involutionParam R) = involutionParam S := by
  have hinv : PowerSeries.map φ (Ring.inverse (1 + PowerSeries.X)) =
      Ring.inverse (1 + PowerSeries.X : S⟦X⟧) := by
    refine (isUnit_one_add_X S).mul_left_cancel ?_
    have hmap := congrArg (PowerSeries.map φ) (Ring.mul_inverse_cancel _ (isUnit_one_add_X R))
    simpa [Ring.mul_inverse_cancel _ (isUnit_one_add_X S)] using hmap
  rw [involutionParam_def, involutionParam_def, map_sub, map_one, hinv]

/-- Naturality of `Iwasawa.involution` with respect to coefficientwise ring homomorphisms. -/
@[simp, grind =]
theorem map_involution (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (involution R f) = involution S (PowerSeries.map φ f) := by
  have h := PowerSeries.map_subst (S := S) (h := φ) (hasSubst_involutionParam R) f
  change PowerSeries.map φ (f.subst (involutionParam R)) =
    (PowerSeries.map φ f).subst (PowerSeries.map φ (involutionParam R)) at h
  rw [involution_def, involution_def, h, map_involutionParam]

end PowerSeriesInvolution

section OmegaAndNu

section GeneralOmega

variable (p : ℕ) (R : Type*) [CommRing R]

/-- Action of `Iwasawa.involution` on `ω_{p, n}` cleared of denominators:
`(1 + X) ^ p ^ n * ι_R(ω_{p, n}) = -ω_{p, n}`. -/
theorem one_add_X_pow_mul_involution_omegaSeries (n : ℕ) :
    (1 + PowerSeries.X) ^ p ^ n * involution R (omegaSeries p R n) = -omegaSeries p R n := by
  rw [omegaSeries_eq_one_add_X_pow_sub_one, map_sub, map_one, mul_sub,
    one_add_X_pow_mul_involution_one_add_X_pow, mul_one]
  ring

/-- Unit-factor formula `ι_R(ω_{p, n}) = -((1 + X)⁻¹) ^ p ^ n * ω_{p, n}` in `R⟦X⟧`. -/
theorem involution_omegaSeries (n : ℕ) :
    involution R (omegaSeries p R n) =
      -Ring.inverse (1 + PowerSeries.X) ^ p ^ n * omegaSeries p R n := by
  refine ((isUnit_one_add_X R).pow (p ^ n)).mul_left_cancel ?_
  rw [one_add_X_pow_mul_involution_omegaSeries, ← mul_assoc, mul_neg, ← mul_pow,
    Ring.mul_inverse_cancel _ (isUnit_one_add_X R), one_pow, neg_one_mul]

/-- Over any commutative ring `R`, `ι_R(ω_{p, n})` is associated to `ω_{p, n}` in `R⟦X⟧`. -/
theorem associated_involution_omegaSeries (n : ℕ) :
    Associated (involution R (omegaSeries p R n)) (omegaSeries p R n) :=
  associated_of_unit_mul ((isUnit_inverse_one_add_X R).pow _).neg (involution_omegaSeries p R n)

/-- The principal ideal `(ω_{p, n})` in `R⟦X⟧` is invariant under `Iwasawa.involution R`. -/
@[simp, grind =]
theorem span_involution_omegaSeries (n : ℕ) :
    Ideal.span {involution R (omegaSeries p R n)} = Ideal.span {omegaSeries p R n} :=
  span_singleton_eq_of_associated (associated_involution_omegaSeries p R n)

end GeneralOmega

section PrimeNu

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]

/-- Action of `Iwasawa.involution` on `ν_{p, m, n}` (`m ≤ n`) cleared of denominators:
`(1 + X) ^ (p ^ n - p ^ m) * ι_R(ν_{p, m, n}) = ν_{p, m, n}`. -/
theorem one_add_X_pow_mul_involution_nuSeries {m n : ℕ} (h : m ≤ n) :
    (1 + PowerSeries.X) ^ (p ^ n - p ^ m) * involution R (nuSeries p R m n) =
      nuSeries p R m n := by
  have hsub : (p ^ (n - m) - 1) * p ^ m = p ^ n - p ^ m := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel h]
  rw [← hsub, nuSeries_eq_sum_one_add_X_pow p R h, map_sum, Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range (p ^ (n - m)),
      (1 + PowerSeries.X : R⟦X⟧) ^ ((p ^ (n - m) - 1) * p ^ m) *
        involution R ((1 + PowerSeries.X) ^ (i * p ^ m)) =
      (1 + PowerSeries.X) ^ ((p ^ (n - m) - 1 - i) * p ^ m) := by
    intro i hi
    have hi' : i ≤ p ^ (n - m) - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
    have hexp : (p ^ (n - m) - 1) * p ^ m = (p ^ (n - m) - 1 - i) * p ^ m + i * p ^ m := by
      rw [← add_mul, Nat.sub_add_cancel hi']
    rw [hexp, pow_add, mul_assoc, one_add_X_pow_mul_involution_one_add_X_pow, mul_one]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_reflect (fun j ↦ (1 + PowerSeries.X : R⟦X⟧) ^ (j * p ^ m))]

/-- Unit-factor formula `ι_R(ν_{p, m, n}) = ((1 + X)⁻¹) ^ (p ^ n - p ^ m) * ν_{p, m, n}` in
`R⟦X⟧` for `m ≤ n`. -/
theorem involution_nuSeries {m n : ℕ} (h : m ≤ n) :
    involution R (nuSeries p R m n) =
      Ring.inverse (1 + PowerSeries.X) ^ (p ^ n - p ^ m) * nuSeries p R m n := by
  refine ((isUnit_one_add_X R).pow (p ^ n - p ^ m)).mul_left_cancel ?_
  rw [one_add_X_pow_mul_involution_nuSeries p R h, ← mul_assoc, ← mul_pow,
    Ring.mul_inverse_cancel _ (isUnit_one_add_X R), one_pow, one_mul]

/-- For all `m, n : ℕ`, `ι_R(ν_{p, m, n})` is associated to `ν_{p, m, n}` in `R⟦X⟧`. -/
theorem associated_involution_nuSeries (m n : ℕ) :
    Associated (involution R (nuSeries p R m n)) (nuSeries p R m n) := by
  rcases le_total m n with h | h
  · exact associated_of_unit_mul ((isUnit_inverse_one_add_X R).pow _) (involution_nuSeries p R h)
  · rw [nuSeries_of_le p R h, map_one]

/-- The principal ideal `(ν_{p, m, n})` in `R⟦X⟧` is invariant under `Iwasawa.involution R`. -/
@[simp, grind =]
theorem span_involution_nuSeries (m n : ℕ) :
    Ideal.span {involution R (nuSeries p R m n)} = Ideal.span {nuSeries p R m n} :=
  span_singleton_eq_of_associated (associated_involution_nuSeries p R m n)

end PrimeNu

end OmegaAndNu

section CompletedGroupAlgebra

section GroupAntipode

variable (R : Type*) [CommRing R] (Γ : Type*) [CommGroup Γ] [TopologicalSpace Γ] [ContinuousInv Γ]

/-- The `R`-algebra involution on the completed group algebra `R[[Γ]]` of a commutative
topological group `Γ` with continuous inversion, induced functorially by `γ ↦ γ⁻¹`. -/
noncomputable def completedInvolution :
    TauCeti.completedGroupAlgebra R Γ ≃ₐ[R] TauCeti.completedGroupAlgebra R Γ :=
  TauCeti.completedGroupAlgebra.domCongr R
    { MulEquiv.inv Γ with
      continuous_toFun := continuous_inv
      continuous_invFun := continuous_inv }

/-- Definitional expansion of `Iwasawa.completedInvolution` via
`TauCeti.completedGroupAlgebra.domCongr`. -/
theorem completedInvolution_def :
    completedInvolution R Γ =
      TauCeti.completedGroupAlgebra.domCongr R
        { MulEquiv.inv Γ with
          continuous_toFun := continuous_inv
          continuous_invFun := continuous_inv } :=
  (rfl)

/-- On group basis elements, `completedInvolution R Γ` sends `[γ]` to `[γ⁻¹]`. -/
@[simp, grind =]
theorem completedInvolution_of (γ : Γ) :
    completedInvolution R Γ (TauCeti.completedGroupAlgebra.of R Γ γ) =
      TauCeti.completedGroupAlgebra.of R Γ γ⁻¹ :=
  TauCeti.completedGroupAlgebra.domCongr_of R _ γ

/-- `Iwasawa.completedInvolution R Γ` is self-inverse as an `R`-algebra equivalence. -/
@[simp, grind =]
theorem completedInvolution_symm : (completedInvolution R Γ).symm = completedInvolution R Γ := by
  rw [completedInvolution_def, TauCeti.completedGroupAlgebra.domCongr_symm]
  rfl

/-- Applying `Iwasawa.completedInvolution R Γ` twice is the identity on `R[[Γ]]`. -/
@[simp, grind =]
theorem completedInvolution_completedInvolution (x : TauCeti.completedGroupAlgebra R Γ) :
    completedInvolution R Γ (completedInvolution R Γ x) = x :=
  calc completedInvolution R Γ (completedInvolution R Γ x)
      = (completedInvolution R Γ).symm (completedInvolution R Γ x) := by
        rw [completedInvolution_symm]
    _ = x := (completedInvolution R Γ).symm_apply_apply x

end GroupAntipode

section CompletedCoordinate

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsLocalRing O]
  (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

/-- **Completed group-algebra antipode compatibility (composition form).** Under
`TauCeti.Iwasawa.completedCoordinate`, `Iwasawa.involution O` intertwines with group inversion on
`O[[ℤ_p]]`. -/
theorem completedCoordinate_comp_involution :
    (TauCeti.Iwasawa.completedCoordinate hp).comp (involution O).toAlgHom =
      (completedInvolution O (Multiplicative ℤ_[p])).toAlgHom.comp
        (TauCeti.Iwasawa.completedCoordinate hp) := by
  let c := TauCeti.Iwasawa.completedCoordinate hp
  let inv := completedInvolution O (Multiplicative ℤ_[p])
  let g1 : Multiplicative ℤ_[p] := Multiplicative.ofAdd 1
  have hg1 : TauCeti.completedGroupAlgebra.of O (Multiplicative ℤ_[p]) g1 *
      TauCeti.completedGroupAlgebra.of O (Multiplicative ℤ_[p]) g1⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hu : IsUnit (TauCeti.completedGroupAlgebra.of O (Multiplicative ℤ_[p]) g1) :=
    isUnit_iff_exists_inv.mpr ⟨_, hg1⟩
  have hc_inv : c (1 + involutionParam O) =
      TauCeti.completedGroupAlgebra.of O (Multiplicative ℤ_[p]) g1⁻¹ := by
    refine hu.mul_left_cancel ?_
    rw [hg1, ← TauCeti.Iwasawa.completedCoordinate_one_add_X hp, ← map_mul,
      one_add_X_mul_one_add_involutionParam, map_one]
  have huniq : (inv.toAlgHom.comp c).comp (involution O).toAlgHom = c := by
    refine TauCeti.Iwasawa.completedCoordinate_unique hp ?_
    change inv (c (involution O PowerSeries.X)) =
      TauCeti.completedGroupAlgebra.of O (Multiplicative ℤ_[p]) g1 - 1
    have hcX : c (involutionParam O) =
        TauCeti.completedGroupAlgebra.of O (Multiplicative ℤ_[p]) g1⁻¹ - 1 := by
      have h1 : 1 + c (involutionParam O) =
          TauCeti.completedGroupAlgebra.of O (Multiplicative ℤ_[p]) g1⁻¹ := by
        rw [← hc_inv, map_add, map_one]
      linear_combination h1
    rw [involution_X, hcX, map_sub, map_one, completedInvolution_of, inv_inv]
  refine AlgHom.ext fun f ↦ ?_
  have hf := congrArg (fun φ : O⟦X⟧ →ₐ[O] _ ↦ inv (φ f)) huniq
  change inv (inv (c (involution O f))) = inv (c f) at hf
  rwa [completedInvolution_completedInvolution] at hf

/-- **Completed group-algebra antipode compatibility (pointwise form).** -/
@[simp, grind =]
theorem completedCoordinate_involution (f : O⟦X⟧) :
    TauCeti.Iwasawa.completedCoordinate hp (involution O f) =
      completedInvolution O (Multiplicative ℤ_[p])
        (TauCeti.Iwasawa.completedCoordinate hp f) :=
  AlgHom.congr_fun (completedCoordinate_comp_involution hp) f

end CompletedCoordinate

end CompletedGroupAlgebra

end Iwasawa
