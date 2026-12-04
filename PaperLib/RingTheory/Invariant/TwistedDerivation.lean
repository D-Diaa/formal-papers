module

public import PaperLib.Algebra.NonAssociative.LeftAlia.Basic
public import PaperLib.RingTheory.Invariant.ChevalleyShephardTodd
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Divided-Difference Twisted Derivations and Pseudo-Reflection Operators

Let `R` be a commutative integral domain and let `σ` be an `R`-algebra endomorphism of `MvPolynomial
ι R`. Whenever a nonzero polynomial `l : MvPolynomial ι R` divides `X i - σ (X i)` for every
variable index `i : ι`, `l` divides `f - σ f` for every polynomial `f`, and exact division `(f - σ
f) / l` defines the unique `R`-linear `σ`-twisted derivation `D` satisfying `σ f = f - D f * l` and
`D (f * g) = D f * g + σ f * D g`. Over a field `K`, every pseudo-reflection `A ∈ GL_n(K)` (`rk(A -
I_n) = 1`) admits a nonzero homogeneous linear form `l_A : MvPolynomial (Fin n) K` and a unique
`A`-twisted derivation `D_A` satisfying `A • f = f - D_A f * l_A`, endowing the polynomial algebra
with a left-Alia bracket `[f, g] = f * D_A g - (A • g) * D_A f` whose self-bracket `[f, f] = (D_A
f)^2 * l_A` detects `σ`-non-invariance.

All results in this module are proved under standard Lean axioms:
1. **General `σ`-twisted derivation identities (`namespace
   PaperLib.LeftAlia.IsTwistedDerivation`)**: `map_one`, `map_algebraMap`, `map_pow`,
   `map_pow_of_algHom`, and `kerSubalgebra`.
2. **Divided-difference operators on `MvPolynomial` (`namespace MvPolynomial`)**:
   `dvd_sub_algHom_of_dvd_X`, `twistedDerivOfAlgHom`, `isTwistedDerivation_twistedDerivOfAlgHom`,
   `existsUnique_isTwistedDerivation_sub_eq_mul`, `twistedDerivOfAlgHom_X_pow`,
   `isHomogeneous_twistedDerivOfAlgHom`, `twistedDerivBracketOfAlgHom`, and
   `isLeftAlia_twistedDerivBracketOfAlgHom`.
3. **Coordinate-free dual pseudo-reflection covectors (`namespace LinearEquiv`)**: `id_sub_dualMap`,
   `finrank_range_id_sub_dualMap`, `exists_covector_id_sub_dualMap`, and
   `exists_bidual_id_sub_dualMap`.
4. **Pseudo-reflection twisted derivations (`namespace Matrix.GeneralLinearGroup`)**:
   `IsPseudoReflection.exists_linearForm_and_twistedDeriv`, `swapGL2`, `isPseudoReflection_swapGL2`,
   `swapTwistedDeriv`, `swapLeftAliaBracket`, and `exists_swapGL2Rat_twistedDeriv_nonLie`.

## Source correspondence

- D. J. Benson, *Polynomial Invariants of Finite Groups*, London Math. Soc. Lecture Note Series
  **190**, Cambridge University Press (1993), §7.1–7.2 (Lemma 7.1.1 & Theorem 7.2.1).
- N. Bourbaki, *Groupes et algèbres de Lie*, Ch. V, §5.
-/

public section

/-! ### 1. General Power Formula and Kernel Subalgebra for Twisted Derivations -/

namespace PaperLib.LeftAlia.IsTwistedDerivation

section CommAlgebra
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- On a unital commutative `R`-algebra `A`, any `σ`-twisted derivation `D` with `σ 1 = 1` maps `1`
to `0`. -/
theorem map_one {σ D : A →ₗ[R] A} (hD : IsTwistedDerivation σ D) (hσ1 : σ 1 = 1) : D 1 = 0 := by
  have h1 : D (1 * 1) = D 1 * 1 + σ 1 * D 1 := isTwistedDerivation_iff σ D |>.mp hD 1 1
  rw [mul_one, mul_one, hσ1, one_mul] at h1
  exact left_eq_add.mp h1

/-- Geometric sum power formula `D (x ^ n) = D x * ∑ k ∈ range n, x ^ (n - 1 - k) * (σ x) ^ k`
for a `σ`-twisted derivation `D` with multiplicative unital `σ` on a commutative `R`-algebra `A`.
-/
theorem map_pow {σ D : A →ₗ[R] A} (hD : IsTwistedDerivation σ D)
    (hσ : ∀ a b : A, σ (a * b) = σ a * σ b) (hσ1 : σ 1 = 1) (x : A) (n : ℕ) :
    D (x ^ n) = D x * ∑ k ∈ Finset.range n, x ^ (n - 1 - k) * (σ x) ^ k := by
  have hσ_pow : ∀ m : ℕ, σ (x ^ m) = (σ x) ^ m := fun m ↦ by
    induction m with
    | zero => simpa using hσ1
    | succ m ihm => rw [pow_succ, hσ, ihm, pow_succ]
  induction n with
  | zero => simp [hD.map_one hσ1]
  | succ n ihn =>
    rw [pow_succ, (isTwistedDerivation_iff σ D).mp hD (x ^ n) x, ihn, hσ_pow n,
      Finset.sum_range_succ]
    have hsum : (∑ k ∈ Finset.range n, x ^ (n - 1 - k) * (σ x) ^ k) * x =
        ∑ k ∈ Finset.range n, x ^ (n - k) * (σ x) ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hexp : n - 1 - k + 1 = n - k := by have := Finset.mem_range.mp hk; omega
      calc
        x ^ (n - 1 - k) * (σ x) ^ k * x = (x ^ (n - 1 - k) * x) * (σ x) ^ k := by ring
        _ = x ^ (n - k) * (σ x) ^ k := by rw [← pow_succ, hexp]
    calc
      D x * (∑ k ∈ Finset.range n, x ^ (n - 1 - k) * (σ x) ^ k) * x + (σ x) ^ n * D x
        = D x * ((∑ k ∈ Finset.range n, x ^ (n - 1 - k) * (σ x) ^ k) * x) +
            D x * (x ^ (n - n) * (σ x) ^ n) := by rw [Nat.sub_self, pow_zero]; ring
      _ = D x * ((∑ k ∈ Finset.range n, x ^ (n - k) * (σ x) ^ k) +
            x ^ (n - n) * (σ x) ^ n) := by rw [hsum, mul_add]

/-- Any `σ`-twisted derivation `D` with `σ 1 = 1` vanishes on `algebraMap R A r`. -/
theorem map_algebraMap {σ D : A →ₗ[R] A} (hD : IsTwistedDerivation σ D) (hσ1 : σ 1 = 1)
    (r : R) : D (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hD.map_one hσ1, smul_zero]

/-- Specialization of `IsTwistedDerivation.map_pow` to an `R`-algebra endomorphism `σ`. -/
theorem map_pow_of_algHom {σ : A →ₐ[R] A} {D : A →ₗ[R] A}
    (hD : IsTwistedDerivation σ.toLinearMap D) (x : A) (n : ℕ) :
    D (x ^ n) = D x * ∑ k ∈ Finset.range n, x ^ (n - 1 - k) * (σ x) ^ k :=
  hD.map_pow (map_mul σ) (_root_.map_one σ) x n

/-- Kernel `R`-subalgebra `{x : A | D x = 0}` of a `σ`-twisted derivation `D` with `σ 1 = 1`. -/
def kerSubalgebra {σ D : A →ₗ[R] A} (hD : IsTwistedDerivation σ D) (hσ1 : σ 1 = 1) :
    Subalgebra R A where
  carrier := {x : A | D x = 0}
  mul_mem' {x y} hx hy := by
    change D (x * y) = 0
    rw [(isTwistedDerivation_iff σ D).mp hD x y, hx, hy, zero_mul, mul_zero, add_zero]
  one_mem' := hD.map_one hσ1
  add_mem' {x y} hx hy := by change D (x + y) = 0; rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero D
  algebraMap_mem' := hD.map_algebraMap hσ1

/-- Underlying submodule of `IsTwistedDerivation.kerSubalgebra` equals `LinearMap.ker D`. -/
theorem kerSubalgebra_def {σ D : A →ₗ[R] A} (hD : IsTwistedDerivation σ D) (hσ1 : σ 1 = 1) :
    (hD.kerSubalgebra hσ1).toSubmodule = LinearMap.ker D := by rfl

/-- Membership in `IsTwistedDerivation.kerSubalgebra` is vanishing under `D`. -/
@[simp, grind =]
theorem mem_kerSubalgebra_iff {σ D : A →ₗ[R] A} (hD : IsTwistedDerivation σ D) (hσ1 : σ 1 = 1)
    {x : A} : x ∈ hD.kerSubalgebra hσ1 ↔ D x = 0 := by rfl

end CommAlgebra
end PaperLib.LeftAlia.IsTwistedDerivation

/-! ### 2. Divided-Difference Twisted Derivations on `MvPolynomial` -/

namespace MvPolynomial

section GlobalDivisibility
variable {ι R : Type*} [CommRing R]

/-- If `l : MvPolynomial ι R` divides `X i - σ (X i)` for all `i : ι`, then `l` divides `f - σ f`
for every polynomial `f : MvPolynomial ι R`. -/
theorem dvd_sub_algHom_of_dvd_X (σ : MvPolynomial ι R →ₐ[R] MvPolynomial ι R)
    (l : MvPolynomial ι R) (hdvd : ∀ i : ι, l ∣ (X i - σ (X i))) (f : MvPolynomial ι R) :
    l ∣ (f - σ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [← algebraMap_eq, AlgHom.commutes, sub_self]; exact dvd_zero l
  | add p q hp hq =>
    exact (show p + q - σ (p + q) = (p - σ p) + (q - σ q) by rw [map_add]; abel) ▸ dvd_add hp hq
  | mul_X p i hp =>
    have hmul : p * X i - σ (p * X i) = (p - σ p) * X i + σ p * (X i - σ (X i)) := by
      rw [map_mul]; ring
    exact hmul ▸ dvd_add (dvd_mul_of_dvd_left hp (X i)) (dvd_mul_of_dvd_right (hdvd i) (σ p))

end GlobalDivisibility

section DividedDifference
variable {ι R : Type*} [CommRing R] [IsDomain R]
variable (σ : MvPolynomial ι R →ₐ[R] MvPolynomial ι R) (l : MvPolynomial ι R)
  (hl : l ≠ 0) (hdvd : ∀ i : ι, l ∣ (X i - σ (X i)))

omit [IsDomain R] in
private noncomputable def quotSubAlgHom (f : MvPolynomial ι R) : MvPolynomial ι R :=
  (dvd_sub_algHom_of_dvd_X σ l hdvd f).choose

omit [IsDomain R] in
private theorem quotSubAlgHom_mul_eq (f : MvPolynomial ι R) :
    quotSubAlgHom σ l hdvd f * l = f - σ f :=
  (mul_comm _ l).trans (dvd_sub_algHom_of_dvd_X σ l hdvd f).choose_spec.symm

/-- Divided-difference `R`-linear operator `D : MvPolynomial ι R →ₗ[R] MvPolynomial ι R`
associated to `σ` and a nonzero divisor `l` of every `X i - σ (X i)`, characterized by
`D f * l = f - σ f`. -/
noncomputable def twistedDerivOfAlgHom : MvPolynomial ι R →ₗ[R] MvPolynomial ι R where
  toFun := quotSubAlgHom σ l hdvd
  map_add' f g := mul_right_cancel₀ hl <| by
    rw [add_mul, quotSubAlgHom_mul_eq, quotSubAlgHom_mul_eq, quotSubAlgHom_mul_eq, map_add]; ring
  map_smul' r f := mul_right_cancel₀ hl <| by
    rw [RingHom.id_apply, smul_mul_assoc, quotSubAlgHom_mul_eq, quotSubAlgHom_mul_eq, map_smul,
      smul_sub]

/-- Defining product identity `D f * l = f - σ f` for `MvPolynomial.twistedDerivOfAlgHom`. -/
@[simp, grind =]
theorem twistedDerivOfAlgHom_mul_eq_sub (f : MvPolynomial ι R) :
    twistedDerivOfAlgHom σ l hl hdvd f * l = f - σ f := quotSubAlgHom_mul_eq σ l hdvd f

/-- Commuted product identity `l * D f = f - σ f` for `MvPolynomial.twistedDerivOfAlgHom`. -/
@[simp, grind =]
theorem mul_twistedDerivOfAlgHom_eq_sub (f : MvPolynomial ι R) :
    l * twistedDerivOfAlgHom σ l hl hdvd f = f - σ f := by
  rw [mul_comm, twistedDerivOfAlgHom_mul_eq_sub]

/-- Reconstruction identity `σ f = f - D f * l` for `MvPolynomial.twistedDerivOfAlgHom`. -/
theorem algHom_eq_sub_twistedDerivOfAlgHom_mul (f : MvPolynomial ι R) :
    σ f = f - twistedDerivOfAlgHom σ l hl hdvd f * l := by
  rw [twistedDerivOfAlgHom_mul_eq_sub]; abel

/-- Unique characterization `q = D f ↔ f - σ f = q * l` of `MvPolynomial.twistedDerivOfAlgHom`. -/
theorem eq_twistedDerivOfAlgHom_iff {f q : MvPolynomial ι R} :
    q = twistedDerivOfAlgHom σ l hl hdvd f ↔ f - σ f = q * l :=
  ⟨fun hq ↦ by rw [hq, twistedDerivOfAlgHom_mul_eq_sub],
    fun hq ↦ mul_right_cancel₀ hl (by rw [← hq, twistedDerivOfAlgHom_mul_eq_sub])⟩

/-- Symmetric characterization `D f = q ↔ f - σ f = q * l` of `twistedDerivOfAlgHom`. -/
theorem twistedDerivOfAlgHom_eq_iff {f q : MvPolynomial ι R} :
    twistedDerivOfAlgHom σ l hl hdvd f = q ↔ f - σ f = q * l := by
  rw [eq_comm, eq_twistedDerivOfAlgHom_iff]

/-- `twistedDerivOfAlgHom` vanishes on `f` if and only if `σ f = f`. -/
theorem twistedDerivOfAlgHom_eq_zero_iff (f : MvPolynomial ι R) :
    twistedDerivOfAlgHom σ l hl hdvd f = 0 ↔ σ f = f := by
  rw [twistedDerivOfAlgHom_eq_iff, zero_mul, sub_eq_zero, eq_comm]

/-- `twistedDerivOfAlgHom` vanishes on `1`. -/
@[simp, grind =]
theorem twistedDerivOfAlgHom_one : twistedDerivOfAlgHom σ l hl hdvd 1 = 0 :=
  (twistedDerivOfAlgHom_eq_zero_iff σ l hl hdvd 1).mpr (map_one σ)

/-- `twistedDerivOfAlgHom` vanishes on scalar constants `C r`. -/
@[simp, grind =]
theorem twistedDerivOfAlgHom_C (r : R) : twistedDerivOfAlgHom σ l hl hdvd (C r) = 0 :=
  (twistedDerivOfAlgHom_eq_zero_iff σ l hl hdvd (C r)).mpr (by rw [← algebraMap_eq, σ.commutes])

/-- Evaluation of `twistedDerivOfAlgHom` on `X i` from an explicit quotient
`X i - σ (X i) = q * l`. -/
theorem twistedDerivOfAlgHom_X_of_eq {i : ι} {q : MvPolynomial ι R}
    (hq : X i - σ (X i) = q * l) : twistedDerivOfAlgHom σ l hl hdvd (X i) = q :=
  (twistedDerivOfAlgHom_eq_iff σ l hl hdvd).mpr hq

/-- `twistedDerivOfAlgHom` satisfies the `σ`-twisted Leibniz rule
`D (f * g) = D f * g + σ f * D g`. -/
theorem isTwistedDerivation_twistedDerivOfAlgHom :
    PaperLib.LeftAlia.IsTwistedDerivation σ.toLinearMap (twistedDerivOfAlgHom σ l hl hdvd) := by
  rw [PaperLib.LeftAlia.isTwistedDerivation_iff σ.toLinearMap (twistedDerivOfAlgHom σ l hl hdvd)]
  intro f g
  apply mul_right_cancel₀ hl
  calc
    twistedDerivOfAlgHom σ l hl hdvd (f * g) * l
      = f * g - σ (f * g) := twistedDerivOfAlgHom_mul_eq_sub σ l hl hdvd (f * g)
    _ = (f - σ f) * g + σ f * (g - σ g) := by rw [map_mul]; ring
    _ = (twistedDerivOfAlgHom σ l hl hdvd f * l) * g +
          σ f * (twistedDerivOfAlgHom σ l hl hdvd g * l) := by
        rw [twistedDerivOfAlgHom_mul_eq_sub, twistedDerivOfAlgHom_mul_eq_sub]
    _ = (twistedDerivOfAlgHom σ l hl hdvd f * g +
          σ.toLinearMap f * twistedDerivOfAlgHom σ l hl hdvd g) * l := by
        simp only [AlgHom.toLinearMap_apply]; ring

/-- Existence and uniqueness of the `R`-linear `σ`-twisted derivation `D` satisfying
`∀ f, σ f = f - D f * l` whenever `l ≠ 0` divides `X i - σ (X i)` for all `i : ι`. -/
theorem existsUnique_isTwistedDerivation_sub_eq_mul (hl : l ≠ 0)
    (hdvd : ∀ i : ι, l ∣ (X i - σ (X i))) :
    ∃! D : MvPolynomial ι R →ₗ[R] MvPolynomial ι R,
      PaperLib.LeftAlia.IsTwistedDerivation σ.toLinearMap D ∧
        ∀ f : MvPolynomial ι R, σ f = f - D f * l := by
  refine ⟨twistedDerivOfAlgHom σ l hl hdvd,
    ⟨isTwistedDerivation_twistedDerivOfAlgHom σ l hl hdvd,
      algHom_eq_sub_twistedDerivOfAlgHom_mul σ l hl hdvd⟩, fun D' ⟨_, hD'⟩ ↦ ?_⟩
  apply LinearMap.ext; intro f
  exact (eq_twistedDerivOfAlgHom_iff σ l hl hdvd).mpr (by rw [hD' f]; abel)

/-- Geometric sum power formula for `twistedDerivOfAlgHom` on `f ^ n`. -/
theorem twistedDerivOfAlgHom_pow (f : MvPolynomial ι R) (n : ℕ) :
    twistedDerivOfAlgHom σ l hl hdvd (f ^ n) =
      twistedDerivOfAlgHom σ l hl hdvd f *
        ∑ k ∈ Finset.range n, f ^ (n - 1 - k) * (σ f) ^ k :=
  (isTwistedDerivation_twistedDerivOfAlgHom σ l hl hdvd).map_pow_of_algHom f n

/-- Geometric sum power formula for `twistedDerivOfAlgHom` on `X i ^ n`. -/
theorem twistedDerivOfAlgHom_X_pow (i : ι) (n : ℕ) :
    twistedDerivOfAlgHom σ l hl hdvd (X i ^ n) =
      twistedDerivOfAlgHom σ l hl hdvd (X i) *
        ∑ k ∈ Finset.range n, X i ^ (n - 1 - k) * (σ (X i)) ^ k :=
  twistedDerivOfAlgHom_pow σ l hl hdvd (X i) n

omit [IsDomain R] in
private theorem isHomogeneous_algHom_of_X {d : ℕ}
    (hσ : ∀ i : ι, (σ (X i)).IsHomogeneous 1) {f : MvPolynomial ι R} (hf : f.IsHomogeneous d) :
    (σ f).IsHomogeneous d := by
  have hσ_eq : σ = aeval (fun i : ι ↦ σ (X i)) := by apply algHom_ext; intro i; simp
  rw [hσ_eq, f.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ d fun m hm ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have hw := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum] at hw; simpa using hw
  have hprod : (m.prod fun i k ↦ σ (X i) ^ k).IsHomogeneous d := by
    rw [Finsupp.prod]
    have hsum_deg :
        (∏ i ∈ m.support, σ (X i) ^ m i).IsHomogeneous (∑ i ∈ m.support, m i) := by
      classical
      induction m.support using Finset.induction_on with
      | empty => simpa using isHomogeneous_one (σ := ι) (R := R)
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (by simpa using (hσ a).pow (m a) : (σ (X a) ^ m a).IsHomogeneous (m a)).mul ih
    rwa [hdeg] at hsum_deg
  simpa using (isHomogeneous_C (σ := ι) (f.coeff m)).mul hprod

/-- Degree-lowering homogeneity of `twistedDerivOfAlgHom`: if `l` is homogeneous of degree `1`
and every `σ (X i)` is homogeneous of degree `1`, then `D` maps degree `d + 1` to degree `d`. -/
theorem isHomogeneous_twistedDerivOfAlgHom (hl_hom : l.IsHomogeneous 1)
    (hσ_hom : ∀ i : ι, (σ (X i)).IsHomogeneous 1) {d : ℕ} {f : MvPolynomial ι R}
    (hf : f.IsHomogeneous (d + 1)) :
    (twistedDerivOfAlgHom σ l hl hdvd f).IsHomogeneous d := by
  have hsub_hom : (f - σ f).IsHomogeneous (d + 1) := by
    rw [sub_eq_add_neg]; exact hf.add (isHomogeneous_algHom_of_X σ hσ_hom hf).neg
  have hprod_hom : (twistedDerivOfAlgHom σ l hl hdvd f * l).IsHomogeneous (d + 1) := by
    rwa [twistedDerivOfAlgHom_mul_eq_sub]
  have hcomp := hl_hom.homogeneousComponent_mul_right (twistedDerivOfAlgHom σ l hl hdvd f) (d + 1)
  have hite :
      (if 1 ≤ d + 1 then homogeneousComponent (d + 1 - 1)
        (twistedDerivOfAlgHom σ l hl hdvd f) * l else 0) =
      homogeneousComponent d (twistedDerivOfAlgHom σ l hl hdvd f) * l := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left 1 d) h, Nat.add_sub_cancel]
  rw [hite, homogeneousComponent_eq_self hprod_hom] at hcomp
  rw [← mul_right_cancel₀ hl hcomp.symm]
  exact homogeneousComponent_isHomogeneous d _

/-- Left-Alia bracket `[f, g] = f * D g - σ g * D f` induced on `MvPolynomial ι R` by
`twistedDerivOfAlgHom`. -/
@[expose] noncomputable def twistedDerivBracketOfAlgHom :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  PaperLib.LeftAlia.twistedBracket σ.toLinearMap (twistedDerivOfAlgHom σ l hl hdvd)

/-- Definitional formula for `MvPolynomial.twistedDerivBracketOfAlgHom`. -/
theorem twistedDerivBracketOfAlgHom_def :
    twistedDerivBracketOfAlgHom σ l hl hdvd =
      PaperLib.LeftAlia.twistedBracket σ.toLinearMap (twistedDerivOfAlgHom σ l hl hdvd) := rfl

/-- Explicit bracket formula `[f, g] = f * D g - σ g * D f` for
`MvPolynomial.twistedDerivBracketOfAlgHom`. -/
@[simp, grind =]
theorem twistedDerivBracketOfAlgHom_apply (f g : MvPolynomial ι R) :
    twistedDerivBracketOfAlgHom σ l hl hdvd f g =
      f * twistedDerivOfAlgHom σ l hl hdvd g -
        σ g * twistedDerivOfAlgHom σ l hl hdvd f := rfl

/-- Self-bracket identity `[f, f] = (D f) ^ 2 * l` for
`MvPolynomial.twistedDerivBracketOfAlgHom`. -/
theorem twistedDerivBracketOfAlgHom_self (f : MvPolynomial ι R) :
    twistedDerivBracketOfAlgHom σ l hl hdvd f f =
      twistedDerivOfAlgHom σ l hl hdvd f ^ 2 * l := by
  rw [twistedDerivBracketOfAlgHom_apply]
  calc
    f * twistedDerivOfAlgHom σ l hl hdvd f - σ f * twistedDerivOfAlgHom σ l hl hdvd f
      = (f - σ f) * twistedDerivOfAlgHom σ l hl hdvd f := by ring
    _ = (twistedDerivOfAlgHom σ l hl hdvd f * l) * twistedDerivOfAlgHom σ l hl hdvd f := by
        rw [← twistedDerivOfAlgHom_mul_eq_sub σ l hl hdvd f]
    _ = twistedDerivOfAlgHom σ l hl hdvd f ^ 2 * l := by ring

/-- `twistedDerivBracketOfAlgHom` defines a left-Alia algebra on `MvPolynomial ι R`. -/
theorem isLeftAlia_twistedDerivBracketOfAlgHom :
    PaperLib.LeftAlia.IsLeftAlia (twistedDerivBracketOfAlgHom σ l hl hdvd) :=
  (isTwistedDerivation_twistedDerivOfAlgHom σ l hl hdvd).isLeftAlia_twistedBracket

end DividedDifference
end MvPolynomial

/-! ### 3. Coordinate-Free Dual Pseudo-Reflection Covectors -/

namespace LinearEquiv

section DualPseudoReflection
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Compatibility `(id - R).dualMap = id - R.dualMap` for a `K`-linear automorphism `R` of `V`. -/
theorem id_sub_dualMap (R : V ≃ₗ[K] V) :
    (LinearMap.id - R.toLinearMap).dualMap = LinearMap.id - R.dualMap.toLinearMap := by
  ext φ v; simp

/-- Over a field `K`, the `K`-rank of `id - R.dualMap` on `Module.Dual K V` equals that of
`id - R` on `V`. -/
theorem finrank_range_id_sub_dualMap (R : V ≃ₗ[K] V) :
    Module.finrank K (LinearMap.range (LinearMap.id - R.dualMap.toLinearMap)) =
      Module.finrank K (LinearMap.range (LinearMap.id - R.toLinearMap)) := by
  rw [← R.id_sub_dualMap, LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- Coordinate-free dual pseudo-reflection covector theorem: if `finrank K (range (id - R)) = 1`,
then for every nonzero `l_R ∈ range (id - R.dualMap)` there is a unique `v_R : V` such that
`(id - R.dualMap) x = (x v_R) • l_R` for all `x : Module.Dual K V`. -/
theorem exists_covector_id_sub_dualMap (R : V ≃ₗ[K] V)
    (hrank : Module.finrank K (LinearMap.range (LinearMap.id - R.toLinearMap)) = 1)
    {l_R : Module.Dual K V}
    (hl_mem : l_R ∈ LinearMap.range (LinearMap.id - R.dualMap.toLinearMap)) (hl_ne : l_R ≠ 0) :
    ∃! v_R : V, ∀ x : Module.Dual K V,
      (LinearMap.id (R := K) (M := Module.Dual K V) - R.dualMap.toLinearMap) x =
        (x v_R) • l_R := by
  set f : V →ₗ[K] V := LinearMap.id - R.toLinearMap
  obtain ⟨w₀, _, hw₀_span⟩ := (finrank_eq_one_iff' (K := K)).mp hrank
  let w : V := w₀.1
  rw [← R.id_sub_dualMap] at hl_mem
  obtain ⟨y₀, hy₀⟩ := hl_mem
  have hy₀w_ne : y₀ w ≠ 0 := fun hzero ↦ hl_ne <| by
    rw [← hy₀]; ext u
    obtain ⟨c, hc⟩ := hw₀_span ⟨f u, LinearMap.mem_range_self f u⟩
    have hfu : f u = c • w := congrArg Subtype.val hc.symm
    change y₀ (f u) = 0; rw [hfu, LinearMap.map_smul, hzero, smul_zero]
  let v_R : V := (y₀ w)⁻¹ • w
  have hv_R : ∀ x : Module.Dual K V,
      (LinearMap.id (R := K) (M := Module.Dual K V) - R.dualMap.toLinearMap) x =
        (x v_R) • l_R := fun x ↦ by
    ext u
    obtain ⟨c, hc⟩ := hw₀_span ⟨f u, LinearMap.mem_range_self f u⟩
    have hfu : f u = c • w := congrArg Subtype.val hc.symm
    have hl_apply : l_R u = c * y₀ w := by
      rw [← hy₀, LinearMap.dualMap_apply, hfu, LinearMap.map_smul, smul_eq_mul]
    have hxv : x v_R = (y₀ w)⁻¹ * x w := by
      change x ((y₀ w)⁻¹ • w) = (y₀ w)⁻¹ * x w; rw [LinearMap.map_smul, smul_eq_mul]
    have hlhs :
        ((LinearMap.id (R := K) (M := Module.Dual K V) - R.dualMap.toLinearMap) x) u =
          c * x w := by
      rw [← R.id_sub_dualMap, LinearMap.dualMap_apply, hfu, LinearMap.map_smul, smul_eq_mul]
    rw [hlhs, LinearMap.smul_apply, smul_eq_mul, hxv, hl_apply]
    calc
      c * x w = x w * ((y₀ w)⁻¹ * y₀ w) * c := by rw [inv_mul_cancel₀ hy₀w_ne, mul_one]; ring
      _ = (y₀ w)⁻¹ * x w * (c * y₀ w) := by ring
  refine ⟨v_R, hv_R, fun v' hv' ↦ ?_⟩
  have hdiff : ∀ x : Module.Dual K V, x (v' - v_R) = 0 := fun x ↦ by
    rw [map_sub, smul_left_injective K hl_ne ((hv' x).symm.trans (hv_R x)), sub_self]
  exact sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp hdiff)

/-- Bidual formulation of `exists_covector_id_sub_dualMap`: if `finrank K (range (id - R)) = 1`,
then for every nonzero `l_R ∈ range (id - R.dualMap)` there is a unique
`Δ_R : Module.Dual K (Module.Dual K V)` with `(id - R.dualMap) x = (Δ_R x) • l_R`. -/
theorem exists_bidual_id_sub_dualMap (R : V ≃ₗ[K] V)
    (hrank : Module.finrank K (LinearMap.range (LinearMap.id - R.toLinearMap)) = 1)
    {l_R : Module.Dual K V}
    (hl_mem : l_R ∈ LinearMap.range (LinearMap.id - R.dualMap.toLinearMap)) (hl_ne : l_R ≠ 0) :
    ∃! Δ_R : Module.Dual K (Module.Dual K V), ∀ x : Module.Dual K V,
      (LinearMap.id (R := K) (M := Module.Dual K V) - R.dualMap.toLinearMap) x =
        (Δ_R x) • l_R := by
  obtain ⟨v_R, hv_R, _⟩ := R.exists_covector_id_sub_dualMap hrank hl_mem hl_ne
  refine ⟨Module.Dual.eval K V v_R, fun x ↦ hv_R x, fun Δ' hΔ' ↦ ?_⟩
  ext x; exact smul_left_injective K hl_ne ((hΔ' x).symm.trans (hv_R x))

end DualPseudoReflection
end LinearEquiv

/-! ### 4. Pseudo-Reflection Twisted Derivations and Rational Coordinate-Swap Witness -/

namespace Matrix.GeneralLinearGroup

section PseudoReflectionTwistedDeriv
open MvPolynomial

private noncomputable def linearFormOfVec {K : Type*} [CommRing K] {n : ℕ} :
    (Fin n → K) →ₗ[K] MvPolynomial (Fin n) K where
  toFun v := ∑ k : Fin n, v k • X k
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private theorem eval_single_linearFormOfVec {K : Type*} [CommRing K] {n : ℕ}
    (v : Fin n → K) (k₀ : Fin n) :
    MvPolynomial.eval (Pi.single k₀ 1) (linearFormOfVec v) = v k₀ := by
  change MvPolynomial.eval (Pi.single k₀ 1) (∑ k : Fin n, v k • X k) = v k₀
  simp [map_sum, Pi.single_apply]

private theorem isHomogeneous_linearFormOfVec {K : Type*} [CommRing K] {n : ℕ}
    (v : Fin n → K) : (linearFormOfVec v).IsHomogeneous 1 := by
  change (∑ k : Fin n, v k • (X k : MvPolynomial (Fin n) K)).IsHomogeneous 1
  refine IsHomogeneous.sum _ _ 1 fun k _ ↦ ?_
  rw [smul_eq_C_mul]; exact isHomogeneous_C_mul_X (v k) k

/-- Every pseudo-reflection `A ∈ GL_n(K)` over a field `K` admits a nonzero homogeneous linear
polynomial `l_A` of degree `1` and a unique `K`-linear `A`-twisted derivation `D_A` satisfying
`A • f = f - D_A f * l_A` for all `f : MvPolynomial (Fin n) K`. -/
theorem IsPseudoReflection.exists_linearForm_and_twistedDeriv
    {K : Type*} [Field K] {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) K}
    (hA : A.IsPseudoReflection) :
    ∃ l_A : MvPolynomial (Fin n) K,
      l_A ≠ 0 ∧ l_A.IsHomogeneous 1 ∧
        ∃! D_A : MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K,
          PaperLib.LeftAlia.IsTwistedDerivation
            (MvPolynomial.generalLinearAlgHom A).toLinearMap D_A ∧
            ∀ f : MvPolynomial (Fin n) K, A • f = f - D_A f * l_A := by
  set M : Matrix (Fin n) (Fin n) K := 1 - (A : Matrix (Fin n) (Fin n) K)
  have hfinrank : Module.finrank K (LinearMap.range M.mulVecLin) = 1 := by
    have hmul : M.mulVecLin = -(((A : Matrix (Fin n) (Fin n) K) - 1).mulVecLin) := by
      ext v i; simp [M]
    rw [hmul, LinearMap.range_neg]; exact A.isPseudoReflection_iff.mp hA
  obtain ⟨w₀, hw₀_ne, hw₀_span⟩ := (finrank_eq_one_iff' (K := K)).mp hfinrank
  let w : Fin n → K := w₀.1
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, w k₀ ≠ 0 :=
    Function.ne_iff.mp fun h0 ↦ hw₀_ne (Subtype.ext h0)
  let l_A : MvPolynomial (Fin n) K := linearFormOfVec w
  have hl_ne : l_A ≠ 0 := fun hzero ↦ hk₀ <| by
    have hc : MvPolynomial.eval (Pi.single k₀ 1) l_A = w k₀ := eval_single_linearFormOfVec w k₀
    rwa [hzero, map_zero, eq_comm] at hc
  have hdvd : ∀ j : Fin n, l_A ∣ (X j - MvPolynomial.generalLinearAlgHom A (X j)) := fun j ↦ by
    obtain ⟨c, hc⟩ :=
      hw₀_span ⟨M.mulVecLin (Pi.single j 1), LinearMap.mem_range_self M.mulVecLin (Pi.single j 1)⟩
    have hcol : M.mulVecLin (Pi.single j 1) = c • w := congrArg Subtype.val hc.symm
    have hX : X j - MvPolynomial.generalLinearAlgHom A (X j) = C c * l_A := by
      have h1 : (X j : MvPolynomial (Fin n) K) =
          ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) K) k j • X k := by simp [Matrix.one_apply]
      have hdiff : X j - MvPolynomial.generalLinearAlgHom A (X j) =
          linearFormOfVec (M.mulVecLin (Pi.single j 1)) := by
        rw [MvPolynomial.generalLinearAlgHom_X, h1, ← Finset.sum_sub_distrib]
        change (∑ k : Fin n,
            ((1 : Matrix (Fin n) (Fin n) K) k j • (X k : MvPolynomial (Fin n) K) -
              (A : Matrix (Fin n) (Fin n) K) k j • X k)) =
          ∑ k : Fin n, (M.mulVecLin (Pi.single j 1) k) • X k
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← sub_smul]; congr 1; simp [M, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hdiff, hcol, map_smul, smul_eq_C_mul]
    exact ⟨C c, by rw [hX, mul_comm]⟩
  refine ⟨l_A, hl_ne, isHomogeneous_linearFormOfVec w, ?_⟩
  simpa only [MvPolynomial.generalLinearGroup_smul_def] using
    MvPolynomial.existsUnique_isTwistedDerivation_sub_eq_mul
      (MvPolynomial.generalLinearAlgHom A) l_A hl_ne hdvd

end PseudoReflectionTwistedDeriv

section SwapReflectionWitness
open MvPolynomial

/-- Coordinate-swap matrix `[[0, 1], [1, 0]] ∈ GL_2(R)` over any commutative ring `R`. -/
def swapGL2 (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  inv := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit unfolding of `Matrix.GeneralLinearGroup.swapGL2`. -/
theorem swapGL2_def (R : Type*) [CommRing R] :
    (swapGL2 R : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := by rfl

/-- Matrix entry formula for `Matrix.GeneralLinearGroup.swapGL2`. -/
@[simp, grind =]
theorem coe_swapGL2_apply {R : Type*} [CommRing R] (i j : Fin 2) :
    (swapGL2 R : Matrix (Fin 2) (Fin 2) R) i j = if i = j then 0 else 1 := by rfl

/-- `swapGL2 R` is an involution (`swapGL2 R ^ 2 = 1`). -/
@[simp]
theorem swapGL2_sq (R : Type*) [CommRing R] : swapGL2 R ^ 2 = 1 := by
  ext i j; rw [sq, Matrix.GeneralLinearGroup.coe_mul, Units.val_one]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `swapGL2 R` sends `X 0` to `X 1` under `MvPolynomial.generalLinearAlgHom`. -/
@[grind =]
theorem generalLinearAlgHom_swapGL2_X_zero {R : Type*} [CommRing R] :
    MvPolynomial.generalLinearAlgHom (swapGL2 R) (X 0) = X 1 := by
  rw [MvPolynomial.generalLinearAlgHom_X, Fin.sum_univ_two]; simp

/-- `swapGL2 R` sends `X 1` to `X 0` under `MvPolynomial.generalLinearAlgHom`. -/
@[grind =]
theorem generalLinearAlgHom_swapGL2_X_one {R : Type*} [CommRing R] :
    MvPolynomial.generalLinearAlgHom (swapGL2 R) (X 1) = X 0 := by
  rw [MvPolynomial.generalLinearAlgHom_X, Fin.sum_univ_two]; simp

/-- Over any field `K`, `swapGL2 K ∈ GL_2(K)` is a pseudo-reflection. -/
theorem isPseudoReflection_swapGL2 (K : Type*) [Field K] : IsPseudoReflection (swapGL2 K) := by
  rw [isPseudoReflection_iff]
  set M : Matrix (Fin 2) (Fin 2) K := (swapGL2 K : Matrix (Fin 2) (Fin 2) K) - 1
  let w : Fin 2 → K := fun i ↦ if i = 0 then -1 else 1
  have hw_ne : w ≠ 0 := fun h0 ↦ by have h1 : w 1 = 0 := congrFun h0 1; simp [w] at h1
  have hrange : LinearMap.range M.mulVecLin = Submodule.span K {w} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; rw [Submodule.mem_span_singleton]; refine ⟨v 0 - v 1, ?_⟩
      ext i; fin_cases i <;> simp [M, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [Submodule.span_singleton_le_iff_mem]; refine ⟨Pi.single 0 1, ?_⟩
      ext i; fin_cases i <;> simp [M, w]
  change Module.finrank K (LinearMap.range M.mulVecLin) = 1
  rw [hrange]; exact finrank_span_singleton hw_ne

/-- Rational coordinate-swap reflection `swapGL2 ℚ ∈ GL_2(ℚ)`. -/
abbrev swapGL2Rat : Matrix.GeneralLinearGroup (Fin 2) ℚ := swapGL2 ℚ

private theorem X_zero_sub_X_one_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    (X 0 - X 1 : MvPolynomial (Fin 2) R) ≠ 0 := fun h0 ↦ by
  have hc := congrArg (MvPolynomial.eval (Pi.single (0 : Fin 2) (1 : R))) h0; simp at hc

private theorem dvd_swapGL2_X {R : Type*} [CommRing R] (i : Fin 2) :
    (X 0 - X 1 : MvPolynomial (Fin 2) R) ∣
      (X i - MvPolynomial.generalLinearAlgHom (swapGL2 R) (X i)) := by
  fin_cases i
  · change (X 0 - X 1 : MvPolynomial (Fin 2) R) ∣
      (X 0 - MvPolynomial.generalLinearAlgHom (swapGL2 R) (X 0))
    rw [generalLinearAlgHom_swapGL2_X_zero]
  · change (X 0 - X 1 : MvPolynomial (Fin 2) R) ∣
      (X 1 - MvPolynomial.generalLinearAlgHom (swapGL2 R) (X 1))
    rw [generalLinearAlgHom_swapGL2_X_one]; exact ⟨-1, by ring⟩

/-- Divided-difference twisted derivation `(f - swapGL2 R • f) / (X 0 - X 1)` on
`MvPolynomial (Fin 2) R` over an integral domain `R`. -/
noncomputable def swapTwistedDeriv (R : Type*) [CommRing R] [IsDomain R] :
    MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.twistedDerivOfAlgHom (MvPolynomial.generalLinearAlgHom (swapGL2 R))
    (X 0 - X 1) X_zero_sub_X_one_ne_zero dvd_swapGL2_X

/-- `swapTwistedDeriv R` is a twisted derivation with respect to `swapGL2 R`. -/
theorem isTwistedDerivation_swapTwistedDeriv (R : Type*) [CommRing R] [IsDomain R] :
    PaperLib.LeftAlia.IsTwistedDerivation
      (MvPolynomial.generalLinearAlgHom (swapGL2 R)).toLinearMap (swapTwistedDeriv R) :=
  MvPolynomial.isTwistedDerivation_twistedDerivOfAlgHom
    (MvPolynomial.generalLinearAlgHom (swapGL2 R))
    (X 0 - X 1) X_zero_sub_X_one_ne_zero dvd_swapGL2_X

/-- `swapTwistedDeriv R` maps `X 0` to `1`. -/
@[simp, grind =]
theorem swapTwistedDeriv_X_zero (R : Type*) [CommRing R] [IsDomain R] :
    swapTwistedDeriv R (X 0) = 1 :=
  MvPolynomial.twistedDerivOfAlgHom_X_of_eq _ _ _ _
    (by rw [generalLinearAlgHom_swapGL2_X_zero, one_mul])

/-- `swapTwistedDeriv R` maps `X 1` to `-1`. -/
@[simp, grind =]
theorem swapTwistedDeriv_X_one (R : Type*) [CommRing R] [IsDomain R] :
    swapTwistedDeriv R (X 1) = -1 :=
  MvPolynomial.twistedDerivOfAlgHom_X_of_eq _ _ _ _
    (by rw [generalLinearAlgHom_swapGL2_X_one]; ring)

/-- Left-Alia bracket `[f, g] = f * D_S g - (swapGL2 R • g) * D_S f` on
`MvPolynomial (Fin 2) R`. -/
@[expose] noncomputable def swapLeftAliaBracket (R : Type*) [CommRing R] [IsDomain R] :
    MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R :=
  PaperLib.LeftAlia.twistedBracket (MvPolynomial.generalLinearAlgHom (swapGL2 R)).toLinearMap
    (swapTwistedDeriv R)

/-- Definitional formula for `Matrix.GeneralLinearGroup.swapLeftAliaBracket`. -/
theorem swapLeftAliaBracket_def (R : Type*) [CommRing R] [IsDomain R] :
    swapLeftAliaBracket R =
      PaperLib.LeftAlia.twistedBracket (MvPolynomial.generalLinearAlgHom (swapGL2 R)).toLinearMap
        (swapTwistedDeriv R) := rfl

/-- Evaluation formula for `Matrix.GeneralLinearGroup.swapLeftAliaBracket`. -/
@[simp, grind =]
theorem swapLeftAliaBracket_apply (R : Type*) [CommRing R] [IsDomain R]
    (f g : MvPolynomial (Fin 2) R) :
    swapLeftAliaBracket R f g =
      f * swapTwistedDeriv R g -
        MvPolynomial.generalLinearAlgHom (swapGL2 R) g * swapTwistedDeriv R f := rfl

/-- `swapLeftAliaBracket R` defines a left-Alia algebra on `MvPolynomial (Fin 2) R`. -/
theorem isLeftAlia_swapLeftAliaBracket (R : Type*) [CommRing R] [IsDomain R] :
    PaperLib.LeftAlia.IsLeftAlia (swapLeftAliaBracket R) :=
  (isTwistedDerivation_swapTwistedDeriv R).isLeftAlia_twistedBracket

/-- Self-bracket `[X 0, X 0] = X 0 - X 1` in the left-Alia algebra induced by `swapGL2 R`. -/
theorem swapLeftAliaBracket_X_zero_self (R : Type*) [CommRing R] [IsDomain R] :
    swapLeftAliaBracket R (X 0) (X 0) = X 0 - X 1 := by
  rw [swapLeftAliaBracket_apply, swapTwistedDeriv_X_zero,
    generalLinearAlgHom_swapGL2_X_zero, mul_one, mul_one]

/-- Concrete rational witness on `MvPolynomial (Fin 2) ℚ`: the coordinate-swap pseudo-reflection
`swapGL2Rat` with `l = X 0 - X 1` induces a `ℚ`-linear left-Alia algebra satisfying
`[X 0, X 0] = X 0 - X 1 ≠ 0` and `[X 0, X 0] ≠ -[X 0, X 0]`. -/
theorem exists_swapGL2Rat_twistedDeriv_nonLie :
    IsPseudoReflection swapGL2Rat ∧
      PaperLib.LeftAlia.IsLeftAlia (swapLeftAliaBracket ℚ) ∧
      swapLeftAliaBracket ℚ (X 0) (X 0) = X 0 - X 1 ∧
      swapLeftAliaBracket ℚ (X 0) (X 0) ≠ 0 ∧
      swapLeftAliaBracket ℚ (X 0) (X 0) ≠ -(swapLeftAliaBracket ℚ (X 0) (X 0)) := by
  have hself := swapLeftAliaBracket_X_zero_self ℚ
  refine ⟨isPseudoReflection_swapGL2 ℚ, isLeftAlia_swapLeftAliaBracket ℚ, hself,
    hself ▸ X_zero_sub_X_one_ne_zero, fun hskew ↦ ?_⟩
  rw [hself] at hskew
  have hc := congrArg (MvPolynomial.eval (Pi.single (0 : Fin 2) (1 : ℚ))) hskew
  norm_num at hc

end SwapReflectionWitness
end Matrix.GeneralLinearGroup
