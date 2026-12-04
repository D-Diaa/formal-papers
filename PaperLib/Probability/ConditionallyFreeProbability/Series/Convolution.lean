module

public import PaperLib.Algebra.Star.SelfAdjointFree
public import PaperLib.Probability.ConditionallyFreeProbability.Series.Functional

/-!
# Moment-Series Duality, Point-Mass Characters, and Boolean/Free Convolutions

This module equips the linear dual `StarAlgebra.SelfAdjointFreeAlgebra R ι →ₗ[R] R` with its
canonical multivariate moment-series isomorphism `WordSeries ι R`, characterizes point-mass
characters `deltaFunctional`, constructs the inverse moment-series map `momentSeriesOfRSeries`
from Voiculescu's left-shift inverse, and defines multivariate Boolean and free additive
convolutions and convolution powers.

## Main declarations

* `ProbabilityTheory.functionalEquivWordSeries`: canonical `R`-linear isomorphism
  `(StarAlgebra.SelfAdjointFreeAlgebra R ι →ₗ[R] R) ≃ₗ[R] TauCeti.WordSeries ι R` taking `φ` to
  `jointMomentSeries φ SelfAdjointFreeAlgebra.X`.
* `ProbabilityTheory.deltaFunctional`: point-mass character `δ_a` on `SelfAdjointFreeAlgebra R ι`,
  with explicit formulas for its moment, Boolean cumulant, and free cumulant series.
* `ProbabilityTheory.momentSeriesOfRSeries`: unique normalized moment series with prescribed free
  cumulant series `r` (`WordSeries.invLeft (WordSeries.invUnit (1 + r))`).
* `ProbabilityTheory.boolConv`, `ProbabilityTheory.boolConvPow`: multivariate Boolean convolution
  and convolution powers, with cumulant additivity, uniqueness, commutativity, associativity, and
  unit `deltaFunctional 0`.
* `ProbabilityTheory.freeConv`, `ProbabilityTheory.freeConvPow`: multivariate free convolution and
  convolution powers, with cumulant additivity, uniqueness, commutativity, associativity, and unit
  `deltaFunctional 0`.
-/

@[expose] public section

noncomputable section

open Finset TauCeti StarAlgebra

namespace ProbabilityTheory

private lemma wordSeries_C_comm {R ι : Type*} [CommSemiring R] (r : R) (f : WordSeries ι R) :
    WordSeries.C r * f = f * WordSeries.C r := by
  ext w; rw [WordSeries.coeff_C_mul, WordSeries.coeff_mul_C, mul_comm]

private lemma wordSeries_coeff_sub {R ι : Type*} [Ring R] (w : FreeMonoid ι)
    (f g : WordSeries ι R) :
    WordSeries.coeff w (f - g) = WordSeries.coeff w f - WordSeries.coeff w g := by
  rw [sub_eq_add_neg, WordSeries.coeff_add, WordSeries.coeff_neg, sub_eq_add_neg]

private lemma wordSeries_coeff_sum {R ι α : Type*} [AddCommMonoid R] (w : FreeMonoid ι)
    (s : Finset α) (f : α → WordSeries ι R) :
    WordSeries.coeff w (∑ a ∈ s, f a) = ∑ a ∈ s, WordSeries.coeff w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, WordSeries.coeff_add, ih]

/-! ### Moment-Series Isomorphism on `SelfAdjointFreeAlgebra` -/

section FunctionalEquiv

variable {R ι : Type*} [CommRing R]

/-- Canonical `R`-linear isomorphism identifying linear functionals on
`StarAlgebra.SelfAdjointFreeAlgebra R ι` with formal power series in `TauCeti.WordSeries ι R` via
their joint moment series on the canonical generators `SelfAdjointFreeAlgebra.X`. -/
def functionalEquivWordSeries :
    (SelfAdjointFreeAlgebra R ι →ₗ[R] R) ≃ₗ[R] WordSeries ι R where
  toFun φ := jointMomentSeries φ SelfAdjointFreeAlgebra.X
  map_add' φ ψ := by ext w; simp [coeff_jointMomentSeries]
  map_smul' r φ := by ext w; simp [coeff_jointMomentSeries]
  invFun M :=
    { toFun := fun p ↦ (SelfAdjointFreeAlgebra.toMonoidAlgebra R ι p).coeff.sum
        fun w c ↦ c * WordSeries.coeff w M
      map_add' := fun p q ↦ by
        rw [map_add, MonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
      map_smul' := fun r p ↦ by
        rw [map_smul, MonoidAlgebra.coeff_smul, RingHom.id_apply, smul_eq_mul,
          Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
        exact sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul, mul_assoc] }
  left_inv φ := by
    refine LinearMap.ext_on_range SelfAdjointFreeAlgebra.span_range_monomial fun l ↦ ?_
    change (SelfAdjointFreeAlgebra.toMonoidAlgebra R ι
        (SelfAdjointFreeAlgebra.monomial l)).coeff.sum
      (fun w c ↦ c * WordSeries.coeff w (jointMomentSeries φ SelfAdjointFreeAlgebra.X)) =
      φ (SelfAdjointFreeAlgebra.monomial l)
    rw [SelfAdjointFreeAlgebra.toMonoidAlgebra_monomial, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (zero_mul _), one_mul, coeff_jointMomentSeries,
      FreeMonoid.toList_ofList, SelfAdjointFreeAlgebra.monomial_def]
  right_inv M := by
    ext w
    rw [coeff_jointMomentSeries, ← SelfAdjointFreeAlgebra.monomial_def]
    change (SelfAdjointFreeAlgebra.toMonoidAlgebra R ι
        (SelfAdjointFreeAlgebra.monomial w.toList)).coeff.sum
      (fun v c ↦ c * WordSeries.coeff v M) = WordSeries.coeff w M
    rw [SelfAdjointFreeAlgebra.toMonoidAlgebra_monomial, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (zero_mul _), one_mul, FreeMonoid.ofList_toList]

@[simp]
lemma functionalEquivWordSeries_apply (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    functionalEquivWordSeries φ = jointMomentSeries φ SelfAdjointFreeAlgebra.X :=
  rfl

@[simp]
lemma jointMomentSeries_functionalEquivWordSeries_symm (M : WordSeries ι R) :
    jointMomentSeries (functionalEquivWordSeries.symm M) SelfAdjointFreeAlgebra.X = M :=
  functionalEquivWordSeries.apply_symm_apply M

@[simp]
lemma functionalEquivWordSeries_symm_apply_monomial (M : WordSeries ι R) (l : List ι) :
    functionalEquivWordSeries.symm M (SelfAdjointFreeAlgebra.monomial l) =
      WordSeries.coeff (FreeMonoid.ofList l) M := by
  have h := congrArg (WordSeries.coeff (FreeMonoid.ofList l))
    (jointMomentSeries_functionalEquivWordSeries_symm M)
  rwa [coeff_jointMomentSeries, FreeMonoid.toList_ofList,
    ← SelfAdjointFreeAlgebra.monomial_def] at h

@[simp]
lemma functionalEquivWordSeries_symm_apply_one (M : WordSeries ι R) :
    functionalEquivWordSeries.symm M 1 = WordSeries.constantCoeff M := by
  simpa only [SelfAdjointFreeAlgebra.monomial_nil, FreeMonoid.ofList_nil,
    WordSeries.constantCoeff_apply] using functionalEquivWordSeries_symm_apply_monomial M []

/-- Two `R`-linear functionals on `SelfAdjointFreeAlgebra R ι` are equal when their joint moment
series on `SelfAdjointFreeAlgebra.X` coincide. -/
theorem functional_ext_jointMomentSeries {φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R}
    (h : jointMomentSeries φ SelfAdjointFreeAlgebra.X =
      jointMomentSeries ψ SelfAdjointFreeAlgebra.X) : φ = ψ :=
  functionalEquivWordSeries.injective h

/-- Point-mass (Dirac) character `δ_a` on `SelfAdjointFreeAlgebra R ι` evaluating `X i ↦ a i`. -/
def deltaFunctional (a : ι → R) : SelfAdjointFreeAlgebra R ι →ₗ[R] R :=
  ((FreeAlgebra.lift R a).comp (SelfAdjointFreeAlgebra.toFreeAlgebra R ι).toAlgHom).toLinearMap

@[simp]
lemma deltaFunctional_one (a : ι → R) : deltaFunctional a 1 = 1 := by
  simp [deltaFunctional]

@[simp]
lemma deltaFunctional_X (a : ι → R) (i : ι) :
    deltaFunctional a (SelfAdjointFreeAlgebra.X i) = a i := by
  simp [deltaFunctional, SelfAdjointFreeAlgebra.toFreeAlgebra_X]

@[simp]
lemma deltaFunctional_mul (a : ι → R) (p q : SelfAdjointFreeAlgebra R ι) :
    deltaFunctional a (p * q) = deltaFunctional a p * deltaFunctional a q := by
  simp [deltaFunctional]

@[simp]
lemma deltaFunctional_monomial (a : ι → R) (l : List ι) :
    deltaFunctional a (SelfAdjointFreeAlgebra.monomial l) = (l.map a).prod := by
  induction l with
  | nil => simp
  | cons i u ih => simp [ih]

/-- The joint moment series of `deltaFunctional 0` is `1`. -/
@[simp]
theorem jointMomentSeries_deltaZero :
    jointMomentSeries (deltaFunctional (0 : ι → R)) SelfAdjointFreeAlgebra.X = 1 := by
  ext w
  rw [coeff_jointMomentSeries, ← SelfAdjointFreeAlgebra.monomial_def, deltaFunctional_monomial]
  cases hw : w.toList with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.ext hw
    subst hw1; simp
  | cons i u =>
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
    rw [WordSeries.coeff_one, ite_eq_right hw1]; simp

/-- The multivariate Boolean cumulant series of `deltaFunctional 0` is `0`. -/
@[simp]
theorem jointBooleanCumulantSeries_deltaZero :
    jointBooleanCumulantSeries (deltaFunctional (0 : ι → R)) SelfAdjointFreeAlgebra.X = 0 := by
  rw [jointBooleanCumulantSeries_eq_one_sub_invUnit _ (deltaFunctional_one 0),
    jointMomentSeries_deltaZero]
  have h1 : WordSeries.invUnit (1 : WordSeries ι R) = 1 := by
    have h := WordSeries.mul_invUnit (ι := ι) (R := R) (f := 1) (by simp)
    simpa using h
  rw [h1, sub_self]

/-- The multivariate free cumulant series of `deltaFunctional 0` is `0`. -/
@[simp]
theorem jointRSeries_deltaZero [Finite ι] :
    jointRSeries (deltaFunctional (0 : ι → R)) SelfAdjointFreeAlgebra.X = 0 := by
  let _ := Fintype.ofFinite ι
  refine (WordSeries.existsUnique_eq_one_add_substLeft (M := 1) (by simp)).unique
    ⟨constantCoeff_jointRSeries _ _, ?_⟩ ⟨by simp, by simp⟩
  have h := jointMomentSeries_eq_one_add_substLeft_jointRSeries (deltaFunctional (0 : ι → R))
    (deltaFunctional_one 0) SelfAdjointFreeAlgebra.X
  rwa [jointMomentSeries_deltaZero] at h

/-- Relative to `deltaFunctional 0`, the c-free cumulant series equals the Boolean cumulant
series. -/
theorem jointCFreeCumulantSeries_deltaZero_right [Finite ι]
    (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    jointCFreeCumulantSeries φ (deltaFunctional (0 : ι → R)) SelfAdjointFreeAlgebra.X =
      jointBooleanCumulantSeries φ SelfAdjointFreeAlgebra.X := by
  let _ := Fintype.ofFinite ι
  have h := jointBooleanCumulantSeries_mul_jointMomentSeries_eq_substRight φ
    (deltaFunctional (0 : ι → R)) (deltaFunctional_one 0) SelfAdjointFreeAlgebra.X
  rw [jointMomentSeries_deltaZero, mul_one, WordSeries.substRight_one_right] at h
  exact h.symm

lemma constantCoeff_sum_C_mul_X [Fintype ι] (a : ι → R) :
    WordSeries.constantCoeff (∑ i : ι, WordSeries.C (a i) * WordSeries.X i) = 0 := by
  rw [WordSeries.constantCoeff_apply, wordSeries_coeff_sum]
  exact sum_eq_zero fun i _ ↦ by rw [← WordSeries.constantCoeff_apply]; simp

private lemma coeff_linearWordSeries_mul [Fintype ι] (a : ι → R) (M : WordSeries ι R)
    (w : FreeMonoid ι) :
    WordSeries.coeff w ((∑ i : ι, WordSeries.C (a i) * WordSeries.X i) * M) =
      match w.toList with
      | [] => 0
      | i :: u => a i * WordSeries.coeff (FreeMonoid.ofList u) M := by
  rw [sum_mul, wordSeries_coeff_sum]
  cases hw : w.toList with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.ext hw
    subst hw1
    exact sum_eq_zero fun i _ ↦ by rw [← WordSeries.constantCoeff_apply]; simp
  | cons i u =>
    have hweq : w = FreeMonoid.of i * FreeMonoid.ofList u := FreeMonoid.ext (by simp [hw])
    rw [hweq]
    classical
    have hterm : ∀ j : ι,
        WordSeries.coeff (FreeMonoid.of i * FreeMonoid.ofList u)
          (WordSeries.C (a j) * WordSeries.X j * M) =
          if j = i then a i * WordSeries.coeff (FreeMonoid.ofList u) M else 0 := fun j ↦ by
      rw [mul_assoc, WordSeries.coeff_C_mul,
        show (WordSeries.X j : WordSeries ι R) = WordSeries.monomial (FreeMonoid.of j) 1 by
          ext v; simp]
      by_cases hji : j = i
      · subst hji; simp
      · rw [ite_eq_right hji, WordSeries.coeff_mul]
        have hzero : ∑ p ∈ Finset.mulAntidiagonal (FreeMonoid.of i * FreeMonoid.ofList u),
            WordSeries.coeff p.1 (WordSeries.monomial (FreeMonoid.of j) (1 : R)) *
              WordSeries.coeff p.2 M = 0 := sum_eq_zero fun p hp ↦ by
          have hne : p.1 ≠ FreeMonoid.of j := fun hp1 ↦ by
            have hl := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.1 hp)
            rw [hp1] at hl
            simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at hl
            exact hji (List.cons.inj hl).1
          simp [hne]
        rw [hzero, mul_zero]
    simp_rw [hterm]; simp

lemma substLeft_sum_C_mul_X [Fintype ι] (a : ι → R) (s : WordSeries ι R) :
    WordSeries.substLeft (∑ i : ι, WordSeries.C (a i) * WordSeries.X i) s =
      s * ∑ i : ι, WordSeries.C (a i) * WordSeries.X i := by
  rw [← WordSeries.substLeftAlgHom_apply, map_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [WordSeries.substLeftAlgHom_apply, WordSeries.substLeft_mul, WordSeries.substLeft_C,
    WordSeries.substLeft_X, ← mul_assoc, wordSeries_C_comm, mul_assoc]

/-- The joint moment series of the point-mass functional `deltaFunctional a` is
`(1 - ∑ i, C (a i) * X i)⁻¹`. -/
theorem jointMomentSeries_deltaFunctional [Fintype ι] (a : ι → R) :
    jointMomentSeries (deltaFunctional a) SelfAdjointFreeAlgebra.X =
      WordSeries.invOneSub (∑ i : ι, WordSeries.C (a i) * WordSeries.X i) := by
  set L := ∑ i : ι, WordSeries.C (a i) * WordSeries.X i
  have hone : (1 - L) * jointMomentSeries (deltaFunctional a) SelfAdjointFreeAlgebra.X = 1 := by
    ext w
    rw [sub_mul, one_mul, wordSeries_coeff_sub, coeff_linearWordSeries_mul,
      coeff_jointMomentSeries, ← SelfAdjointFreeAlgebra.monomial_def, deltaFunctional_monomial]
    cases hw : w.toList with
    | nil =>
      have hw1 : w = 1 := FreeMonoid.ext hw
      subst hw1; simp
    | cons i u =>
      have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
      dsimp only
      rw [WordSeries.coeff_one, ite_eq_right hw1, coeff_jointMomentSeries,
        FreeMonoid.toList_ofList, ← SelfAdjointFreeAlgebra.monomial_def, deltaFunctional_monomial]
      simp
  have h := congrArg (WordSeries.invOneSub L * ·) hone
  rw [← mul_assoc, WordSeries.invOneSub_mul_one_sub (constantCoeff_sum_C_mul_X a),
    one_mul, mul_one] at h
  exact h

/-- Any functional whose joint moment series equals `invOneSub η` (with `constantCoeff η = 0`) has
Boolean cumulant series equal to `η`. -/
theorem jointBooleanCumulantSeries_of_jointMomentSeries_eq_invOneSub
    (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) {η : WordSeries ι R}
    (hη : WordSeries.constantCoeff η = 0)
    (hM : jointMomentSeries φ SelfAdjointFreeAlgebra.X = WordSeries.invOneSub η) :
    jointBooleanCumulantSeries φ SelfAdjointFreeAlgebra.X = η := by
  have hφ : φ 1 = 1 := by
    have h := congrArg WordSeries.constantCoeff hM
    rwa [constantCoeff_jointMomentSeries, WordSeries.constantCoeff_invOneSub] at h
  have hM1 : WordSeries.constantCoeff (jointMomentSeries φ SelfAdjointFreeAlgebra.X) = 1 := by
    simp [hφ]
  have hinv : WordSeries.invUnit (jointMomentSeries φ SelfAdjointFreeAlgebra.X) = 1 - η := by
    have hmul : (1 - η) * jointMomentSeries φ SelfAdjointFreeAlgebra.X = 1 := by
      rw [hM]; exact WordSeries.one_sub_mul_invOneSub hη
    calc WordSeries.invUnit (jointMomentSeries φ SelfAdjointFreeAlgebra.X)
        = (1 - η) * jointMomentSeries φ SelfAdjointFreeAlgebra.X *
            WordSeries.invUnit (jointMomentSeries φ SelfAdjointFreeAlgebra.X) := by
          rw [hmul, one_mul]
      _ = 1 - η := by rw [mul_assoc, WordSeries.mul_invUnit hM1, mul_one]
  rw [jointBooleanCumulantSeries_eq_one_sub_invUnit φ hφ, hinv, sub_sub_cancel]

/-- The multivariate Boolean cumulant series of `deltaFunctional a` is `∑ i, C (a i) * X i`. -/
theorem jointBooleanCumulantSeries_deltaFunctional [Fintype ι] (a : ι → R) :
    jointBooleanCumulantSeries (deltaFunctional a) SelfAdjointFreeAlgebra.X =
      ∑ i : ι, WordSeries.C (a i) * WordSeries.X i :=
  jointBooleanCumulantSeries_of_jointMomentSeries_eq_invOneSub (deltaFunctional a)
    (constantCoeff_sum_C_mul_X a) (jointMomentSeries_deltaFunctional a)

/-- The multivariate free cumulant series of `deltaFunctional a` is `∑ i, C (a i) * X i`. -/
theorem jointRSeries_deltaFunctional [Fintype ι] (a : ι → R) :
    jointRSeries (deltaFunctional a) SelfAdjointFreeAlgebra.X =
      ∑ i : ι, WordSeries.C (a i) * WordSeries.X i := by
  have hM1 : WordSeries.constantCoeff
      (jointMomentSeries (deltaFunctional a) SelfAdjointFreeAlgebra.X) = 1 := by simp
  refine (WordSeries.existsUnique_eq_one_add_substLeft hM1).unique
    ⟨constantCoeff_jointRSeries _ _,
      jointMomentSeries_eq_one_add_substLeft_jointRSeries _ (deltaFunctional_one a) _⟩
    ⟨constantCoeff_sum_C_mul_X a, ?_⟩
  rw [substLeft_sum_C_mul_X, jointMomentSeries_deltaFunctional]
  exact (WordSeries.one_add_invOneSub_mul (constantCoeff_sum_C_mul_X a)).symm

end FunctionalEquiv

/-! ### Boolean Convolution and Powers -/

section BooleanConv

variable {R ι : Type*} [CommRing R]

/-- *Multivariate Boolean additive convolution* `φ ⊎ ψ` on `SelfAdjointFreeAlgebra R ι`, defined
as the unique normalized functional whose Boolean cumulant series equals `η^φ + η^ψ`. -/
def boolConv (φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    SelfAdjointFreeAlgebra R ι →ₗ[R] R :=
  functionalEquivWordSeries.symm
    (WordSeries.invOneSub
      (jointBooleanCumulantSeries φ SelfAdjointFreeAlgebra.X +
        jointBooleanCumulantSeries ψ SelfAdjointFreeAlgebra.X))

@[simp]
lemma boolConv_one (φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    boolConv φ ψ 1 = 1 := by
  simp [boolConv]

lemma jointMomentSeries_boolConv (φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    jointMomentSeries (boolConv φ ψ) SelfAdjointFreeAlgebra.X =
      WordSeries.invOneSub
        (jointBooleanCumulantSeries φ SelfAdjointFreeAlgebra.X +
          jointBooleanCumulantSeries ψ SelfAdjointFreeAlgebra.X) :=
  jointMomentSeries_functionalEquivWordSeries_symm _

/-- *Boolean cumulant additivity*: `η^{φ ⊎ ψ} = η^φ + η^ψ`. -/
@[simp]
theorem jointBooleanCumulantSeries_boolConv (φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    jointBooleanCumulantSeries (boolConv φ ψ) SelfAdjointFreeAlgebra.X =
      jointBooleanCumulantSeries φ SelfAdjointFreeAlgebra.X +
        jointBooleanCumulantSeries ψ SelfAdjointFreeAlgebra.X :=
  jointBooleanCumulantSeries_of_jointMomentSeries_eq_invOneSub (boolConv φ ψ)
    (by simp) (jointMomentSeries_boolConv φ ψ)

/-- Uniqueness of Boolean convolution. -/
theorem boolConv_unique {φ ψ χ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hχ : χ 1 = 1)
    (hη : jointBooleanCumulantSeries χ SelfAdjointFreeAlgebra.X =
      jointBooleanCumulantSeries φ SelfAdjointFreeAlgebra.X +
        jointBooleanCumulantSeries ψ SelfAdjointFreeAlgebra.X) :
    χ = boolConv φ ψ := by
  apply functional_ext_jointMomentSeries
  rw [jointMomentSeries_boolConv, ← hη,
    ← jointMomentSeries_eq_invOneSub_jointBooleanCumulantSeries χ hχ]

theorem boolConv_comm (φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    boolConv φ ψ = boolConv ψ φ := by
  simp [boolConv, add_comm]

theorem boolConv_assoc (φ ψ χ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    boolConv (boolConv φ ψ) χ = boolConv φ (boolConv ψ χ) := by
  apply functional_ext_jointMomentSeries
  simp [jointMomentSeries_boolConv, add_assoc]

@[simp]
theorem boolConv_deltaZero_left {φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hφ : φ 1 = 1) :
    boolConv (deltaFunctional 0) φ = φ := by
  apply functional_ext_jointMomentSeries
  rw [jointMomentSeries_boolConv, jointBooleanCumulantSeries_deltaZero, zero_add,
    ← jointMomentSeries_eq_invOneSub_jointBooleanCumulantSeries φ hφ]

@[simp]
theorem boolConv_deltaZero_right {φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hφ : φ 1 = 1) :
    boolConv φ (deltaFunctional 0) = φ := by
  rw [boolConv_comm, boolConv_deltaZero_left hφ]

/-- *Boolean convolution power* `φ^{⊎ t}` for a scalar `t : R`, with Boolean cumulant series
`t • η^φ`. -/
def boolConvPow (t : R) (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    SelfAdjointFreeAlgebra R ι →ₗ[R] R :=
  functionalEquivWordSeries.symm
    (WordSeries.invOneSub (t • jointBooleanCumulantSeries φ SelfAdjointFreeAlgebra.X))

@[simp]
lemma boolConvPow_one_apply (t : R) (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    boolConvPow t φ 1 = 1 := by
  simp [boolConvPow]

@[simp]
theorem jointBooleanCumulantSeries_boolConvPow (t : R)
    (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    jointBooleanCumulantSeries (boolConvPow t φ) SelfAdjointFreeAlgebra.X =
      t • jointBooleanCumulantSeries φ SelfAdjointFreeAlgebra.X :=
  jointBooleanCumulantSeries_of_jointMomentSeries_eq_invOneSub (boolConvPow t φ)
    (by rw [WordSeries.constantCoeff_apply, WordSeries.coeff_smul, ← WordSeries.constantCoeff_apply,
      constantCoeff_jointBooleanCumulantSeries, smul_zero])
    (jointMomentSeries_functionalEquivWordSeries_symm _)

@[simp]
theorem boolConvPow_zero (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    boolConvPow (0 : R) φ = deltaFunctional 0 := by
  apply functional_ext_jointMomentSeries
  have h := WordSeries.one_sub_mul_invOneSub (ι := ι) (R := R) (f := 0) (by simp)
  simpa [boolConvPow] using h

@[simp]
theorem boolConvPow_one {φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hφ : φ 1 = 1) :
    boolConvPow (1 : R) φ = φ := by
  apply functional_ext_jointMomentSeries
  rw [boolConvPow, one_smul, jointMomentSeries_functionalEquivWordSeries_symm,
    ← jointMomentSeries_eq_invOneSub_jointBooleanCumulantSeries φ hφ]

theorem boolConvPow_add (s t : R) (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    boolConvPow (s + t) φ = boolConv (boolConvPow s φ) (boolConvPow t φ) := by
  refine boolConv_unique (boolConvPow_one_apply (s + t) φ) ?_
  rw [jointBooleanCumulantSeries_boolConvPow, jointBooleanCumulantSeries_boolConvPow,
    jointBooleanCumulantSeries_boolConvPow, add_smul]

theorem boolConvPow_mul (s t : R) (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    boolConvPow (s * t) φ = boolConvPow s (boolConvPow t φ) := by
  apply functional_ext_jointMomentSeries
  rw [boolConvPow, jointMomentSeries_functionalEquivWordSeries_symm,
    boolConvPow, jointMomentSeries_functionalEquivWordSeries_symm,
    jointBooleanCumulantSeries_boolConvPow, smul_smul]

end BooleanConv

/-! ### Moment Series from Free Cumulant Series and Free Convolution -/

section FreeConv

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The unique normalized joint moment series `M` satisfying Voiculescu's functional equation
`M = 1 + substLeft r M` for a prescribed free cumulant series `r` with zero constant term,
constructed directly via `WordSeries.invLeft (WordSeries.invUnit (1 + r))`. -/
def momentSeriesOfRSeries (r : WordSeries ι R) : WordSeries ι R :=
  WordSeries.invLeft (WordSeries.invUnit (1 + r))

@[simp]
lemma constantCoeff_momentSeriesOfRSeries (r : WordSeries ι R) :
    WordSeries.constantCoeff (momentSeriesOfRSeries r) = 1 :=
  WordSeries.constantCoeff_invLeft _

/-- `momentSeriesOfRSeries r` solves Voiculescu's left-shifted functional equation
`M = 1 + substLeft r M` whenever `constantCoeff r = 0`. -/
theorem momentSeriesOfRSeries_eq_one_add_substLeft {r : WordSeries ι R}
    (hr : WordSeries.constantCoeff r = 0) :
    momentSeriesOfRSeries r = 1 + WordSeries.substLeft r (momentSeriesOfRSeries r) := by
  rw [momentSeriesOfRSeries]
  set v := WordSeries.invUnit (1 + r)
  set M := WordSeries.invLeft v
  have h1r : WordSeries.constantCoeff (1 + r) = 1 := by simp [hr]
  have hv : WordSeries.constantCoeff v = 1 := WordSeries.constantCoeff_invUnit _
  have hM : WordSeries.constantCoeff M = 1 := WordSeries.constantCoeff_invLeft v
  have hMv : WordSeries.substLeft M v * v = 1 := by
    have h := WordSeries.substLeft_mul_invLeft hM
    rwa [WordSeries.invLeft_invLeft hv] at h
  have hsub : WordSeries.substLeft M v = 1 + r :=
    calc WordSeries.substLeft M v
        = WordSeries.substLeft M v * (v * (1 + r)) := by
          rw [WordSeries.invUnit_mul h1r, mul_one]
      _ = (WordSeries.substLeft M v * v) * (1 + r) := (mul_assoc _ _ _).symm
      _ = 1 + r := by rw [hMv, one_mul]
  have hcancel : WordSeries.substLeft (WordSeries.substLeft M v) M = M := by
    have h := WordSeries.substLeft_invLeft_substLeft M hM
    rwa [WordSeries.invLeft_invLeft hv] at h
  calc M = WordSeries.substLeft (WordSeries.substLeft M v) M := hcancel.symm
    _ = WordSeries.substLeft (1 + r) M := by rw [hsub]
    _ = 1 + WordSeries.substLeft r M := by rw [WordSeries.substLeft_add, WordSeries.substLeft_one]

/-- `momentSeriesOfRSeries 0 = 1`. -/
@[simp]
theorem momentSeriesOfRSeries_zero : momentSeriesOfRSeries (0 : WordSeries ι R) = 1 := by
  have h1 : WordSeries.invUnit (1 : WordSeries ι R) = 1 := by
    have h := WordSeries.mul_invUnit (ι := ι) (R := R) (f := 1) (by simp)
    simpa using h
  rw [momentSeriesOfRSeries, add_zero, h1]
  exact (WordSeries.existsUnique_invLeft (ι := ι) (R := R) (u := 1) (by simp)).unique
    ⟨WordSeries.constantCoeff_invLeft 1, WordSeries.substLeft_mul_invLeft (by simp)⟩
    ⟨by simp, by simp⟩

/-- `momentSeriesOfRSeries` recovers the joint moment series from the free cumulant series. -/
theorem momentSeriesOfRSeries_jointRSeries {A : Type*} [Monoid A] (ψ : A → R) (hψ : ψ 1 = 1)
    (a : ι → A) :
    momentSeriesOfRSeries (jointRSeries ψ a) = jointMomentSeries ψ a := by
  set M := jointMomentSeries ψ a
  set r := jointRSeries ψ a
  have hM : WordSeries.constantCoeff M = 1 := by simp [M, hψ]
  have hr : WordSeries.constantCoeff r = 0 := constantCoeff_jointRSeries ψ a
  have h1r : WordSeries.constantCoeff (1 + r) = 1 := by simp [hr]
  have hsub : WordSeries.substLeft M (WordSeries.invLeft M) = 1 + r := by
    have h := congrArg (fun f ↦ WordSeries.substLeft f (WordSeries.invLeft M))
      (jointMomentSeries_eq_one_add_substLeft_jointRSeries ψ hψ a)
    rwa [WordSeries.substLeft_add, WordSeries.substLeft_one,
      WordSeries.substLeft_substLeft_invLeft r hM] at h
  have hmul : (1 + r) * WordSeries.invLeft M = 1 := by
    rw [← hsub]; exact WordSeries.substLeft_mul_invLeft hM
  have hinv_eq : WordSeries.invLeft M = WordSeries.invUnit (1 + r) := by
    have h := congrArg (WordSeries.invUnit (1 + r) * ·) hmul
    rwa [← mul_assoc, WordSeries.invUnit_mul h1r, one_mul, mul_one] at h
  rw [momentSeriesOfRSeries, ← hinv_eq, WordSeries.invLeft_invLeft hM]

/-- Any functional whose joint moment series equals `momentSeriesOfRSeries r` (with
`constantCoeff r = 0`) has free cumulant series equal to `r`. -/
theorem jointRSeries_of_jointMomentSeries_eq_momentSeriesOfRSeries
    (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) {r : WordSeries ι R}
    (hr : WordSeries.constantCoeff r = 0)
    (hM : jointMomentSeries φ SelfAdjointFreeAlgebra.X = momentSeriesOfRSeries r) :
    jointRSeries φ SelfAdjointFreeAlgebra.X = r := by
  have hφ : φ 1 = 1 := by
    have h := congrArg WordSeries.constantCoeff hM
    rwa [constantCoeff_jointMomentSeries, constantCoeff_momentSeriesOfRSeries] at h
  have hM1 : WordSeries.constantCoeff (jointMomentSeries φ SelfAdjointFreeAlgebra.X) = 1 := by
    simp [hφ]
  refine (WordSeries.existsUnique_eq_one_add_substLeft hM1).unique
    ⟨constantCoeff_jointRSeries φ SelfAdjointFreeAlgebra.X,
      jointMomentSeries_eq_one_add_substLeft_jointRSeries φ hφ SelfAdjointFreeAlgebra.X⟩
    ⟨hr, ?_⟩
  rw [hM]; exact momentSeriesOfRSeries_eq_one_add_substLeft hr

/-- *Multivariate free additive convolution* `φ ⊞ ψ` on `SelfAdjointFreeAlgebra R ι`, defined as
the unique normalized functional whose free cumulant series equals `R^φ + R^ψ`. -/
def freeConv (φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    SelfAdjointFreeAlgebra R ι →ₗ[R] R :=
  functionalEquivWordSeries.symm
    (momentSeriesOfRSeries
      (jointRSeries φ SelfAdjointFreeAlgebra.X + jointRSeries ψ SelfAdjointFreeAlgebra.X))

@[simp]
lemma freeConv_one (φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    freeConv φ ψ 1 = 1 := by
  simp [freeConv]

lemma jointMomentSeries_freeConv (φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    jointMomentSeries (freeConv φ ψ) SelfAdjointFreeAlgebra.X =
      momentSeriesOfRSeries
        (jointRSeries φ SelfAdjointFreeAlgebra.X + jointRSeries ψ SelfAdjointFreeAlgebra.X) :=
  jointMomentSeries_functionalEquivWordSeries_symm _

/-- *Free cumulant additivity*: `R^{φ ⊞ ψ} = R^φ + R^ψ`. -/
@[simp]
theorem jointRSeries_freeConv (φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    jointRSeries (freeConv φ ψ) SelfAdjointFreeAlgebra.X =
      jointRSeries φ SelfAdjointFreeAlgebra.X + jointRSeries ψ SelfAdjointFreeAlgebra.X :=
  jointRSeries_of_jointMomentSeries_eq_momentSeriesOfRSeries (freeConv φ ψ)
    (by simp) (jointMomentSeries_freeConv φ ψ)

/-- Uniqueness of free convolution: any normalized functional whose free cumulant series equals
`R^φ + R^ψ` is `freeConv φ ψ`. -/
theorem freeConv_unique {φ ψ χ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hχ : χ 1 = 1)
    (hR : jointRSeries χ SelfAdjointFreeAlgebra.X =
      jointRSeries φ SelfAdjointFreeAlgebra.X + jointRSeries ψ SelfAdjointFreeAlgebra.X) :
    χ = freeConv φ ψ := by
  apply functional_ext_jointMomentSeries
  rw [jointMomentSeries_freeConv, ← hR, momentSeriesOfRSeries_jointRSeries χ hχ]

theorem freeConv_comm (φ ψ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    freeConv φ ψ = freeConv ψ φ := by
  simp [freeConv, add_comm]

theorem freeConv_assoc (φ ψ χ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    freeConv (freeConv φ ψ) χ = freeConv φ (freeConv ψ χ) := by
  apply functional_ext_jointMomentSeries
  simp [jointMomentSeries_freeConv, add_assoc]

@[simp]
theorem freeConv_deltaZero_left {φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hφ : φ 1 = 1) :
    freeConv (deltaFunctional 0) φ = φ := by
  apply functional_ext_jointMomentSeries
  rw [jointMomentSeries_freeConv, jointRSeries_deltaZero, zero_add,
    momentSeriesOfRSeries_jointRSeries φ hφ]

@[simp]
theorem freeConv_deltaZero_right {φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hφ : φ 1 = 1) :
    freeConv φ (deltaFunctional 0) = φ := by
  rw [freeConv_comm, freeConv_deltaZero_left hφ]

/-- *Free convolution power* `φ^{⊞ t}` for a scalar `t : R`, with free cumulant series `t • R^φ`. -/
def freeConvPow (t : R) (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    SelfAdjointFreeAlgebra R ι →ₗ[R] R :=
  functionalEquivWordSeries.symm
    (momentSeriesOfRSeries (t • jointRSeries φ SelfAdjointFreeAlgebra.X))

@[simp]
lemma freeConvPow_one_apply (t : R) (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    freeConvPow t φ 1 = 1 := by
  simp [freeConvPow]

@[simp]
theorem jointRSeries_freeConvPow (t : R) (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    jointRSeries (freeConvPow t φ) SelfAdjointFreeAlgebra.X =
      t • jointRSeries φ SelfAdjointFreeAlgebra.X :=
  jointRSeries_of_jointMomentSeries_eq_momentSeriesOfRSeries (freeConvPow t φ)
    (by rw [WordSeries.constantCoeff_apply, WordSeries.coeff_smul, ← WordSeries.constantCoeff_apply,
      constantCoeff_jointRSeries, smul_zero])
    (jointMomentSeries_functionalEquivWordSeries_symm _)

@[simp]
theorem freeConvPow_zero (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    freeConvPow (0 : R) φ = deltaFunctional 0 := by
  apply functional_ext_jointMomentSeries
  simp [freeConvPow]

@[simp]
theorem freeConvPow_one {φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R} (hφ : φ 1 = 1) :
    freeConvPow (1 : R) φ = φ := by
  apply functional_ext_jointMomentSeries
  simp [freeConvPow, momentSeriesOfRSeries_jointRSeries φ hφ]

theorem freeConvPow_add (s t : R) (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    freeConvPow (s + t) φ = freeConv (freeConvPow s φ) (freeConvPow t φ) := by
  refine freeConv_unique (freeConvPow_one_apply (s + t) φ) ?_
  rw [jointRSeries_freeConvPow, jointRSeries_freeConvPow, jointRSeries_freeConvPow, add_smul]

theorem freeConvPow_mul (s t : R) (φ : SelfAdjointFreeAlgebra R ι →ₗ[R] R) :
    freeConvPow (s * t) φ = freeConvPow s (freeConvPow t φ) := by
  apply functional_ext_jointMomentSeries
  rw [freeConvPow, jointMomentSeries_functionalEquivWordSeries_symm,
    freeConvPow, jointMomentSeries_functionalEquivWordSeries_symm,
    jointRSeries_freeConvPow, smul_smul]

end FreeConv

end ProbabilityTheory
