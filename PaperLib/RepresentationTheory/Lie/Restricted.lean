module

public import Mathlib.RingTheory.PolynomialAlgebra
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic

import PaperLib.Algebra.CharP.Derivation
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
import TauCeti.RingTheory.Ideal.Operations

/-!
# Restricted Modular Lie Algebras and Weisfeiler--Kac Reduced Enveloping Algebras

Over a commutative ring `R` of prime characteristic `p`, we develop Jacobson's commutator
polynomials, restricted (`p`-)Lie algebras and morphisms, associative and derivation models, the
central Frobenius `p`-shift into `Z(U(L)) ∩ U⁺(L)`, Weisfeiler--Kac reduced enveloping algebras
`u_χ(L) = U(L) / I_χ` (with cocommutative quotient Hopf structure on `u_0(L)`), and the `p^n`-rank
restricted PBW basis and restricted Ado theorem for finite free `L`.

## Main declarations

* `LieAlgebra.jacobsonAdStep`, `LieAlgebra.jacobsonAdCoeff`, `LieAlgebra.jacobsonPoly`,
  `LieAlgebra.Restricted`, `LieAlgebra.pMap`, `LieHom.IsRestricted`, `LieSubalgebra.IsRestricted`,
  `LieIdeal.IsRestricted`, `LieHom.IsChiReduced`, `LieHom.IsRestrictedRep`.
* `LieAlgebra.add_pow_prime_eq_add_sum_jacobsonPoly`, `LieAlgebra.Restricted.ofAssociativeRing`,
  `TauCeti.derivationLieAlgebra.instRestricted`, `Derivation.instRestricted`,
  `LieAlgebra.Restricted.ofIsLieAbelian`, `LieHom.exists_isRestricted_and_not_isRestricted`.
* `LieAlgebra.pShift`, `LieAlgebra.reducedEnvelopingIdeal`, `ReducedEnvelopingAlgebra`,
  `ReducedEnvelopingAlgebra.liftEquiv`, `LieAlgebra.restrictedHopfIdeal`,
  `ReducedEnvelopingAlgebra.pbwBasis`, `ReducedEnvelopingAlgebra.finrank_eq`,
  `ReducedEnvelopingAlgebra.ι_injective`, `LieAlgebra.exists_faithful_restricted_representation`.
-/

public section
open scoped TensorProduct
open Polynomial (C X)
open UniversalEnvelopingAlgebra (ι antipode antipode_ι antipode_pow hom_ext lift lift_ι_apply)
local notation "UEA" => _root_.UniversalEnvelopingAlgebra
universe u v w

namespace LieAlgebra
section JacobsonPoly
variable {L : Type v} [LieRing L]
/-- Single recursive step computing the polynomial coefficients of `ad(T ⊗ x + 1 ⊗ y)`. -/
def jacobsonAdStep (x y : L) (m : ℕ) (f : ℕ → L) (k : ℕ) : L :=
  (if 0 < k then ⁅x, f (k - 1)⁆ else 0) + (if k ≤ m then ⁅y, f k⁆ else 0)

/-- Explicit definition of `LieAlgebra.jacobsonAdStep`. -/
theorem jacobsonAdStep_def (x y : L) (m : ℕ) (f : ℕ → L) (k : ℕ) : jacobsonAdStep x y m f k =
    (if 0 < k then ⁅x, f (k - 1)⁆ else 0) + (if k ≤ m then ⁅y, f k⁆ else 0) := (rfl)

/-- Coefficient of `T ^ k` in `(ad(T ⊗ x + 1 ⊗ y)) ^ m (1 ⊗ x)`. -/
def jacobsonAdIter (x y : L) : ℕ → ℕ → L
  | 0, 0 => x | 0, _ + 1 => 0 | m + 1, k => jacobsonAdStep x y m (jacobsonAdIter x y m) k

@[simp, grind =] theorem jacobsonAdIter_zero_zero (x y : L) : jacobsonAdIter x y 0 0 = x := (rfl)

@[simp, grind =] theorem jacobsonAdIter_zero_succ (x y : L) (k : ℕ) :
    jacobsonAdIter x y 0 (k + 1) = 0 := (rfl)

/-- Recursive step for `jacobsonAdIter` at `m + 1`. -/
theorem jacobsonAdIter_succ (x y : L) (m k : ℕ) :
    jacobsonAdIter x y (m + 1) k = jacobsonAdStep x y m (jacobsonAdIter x y m) k := (rfl)

private lemma jacobsonAdIter_eq_zero_of_lt {x y : L} :
    ∀ {m k : ℕ}, m < k → jacobsonAdIter x y m k = 0
  | 0, 0, h => absurd h (lt_irrefl 0) | 0, _ + 1, _ => rfl | m + 1, k, h => by
    simp only [jacobsonAdIter_succ, jacobsonAdStep_def, show 0 < k by omega, show ¬ k ≤ m by omega,
      ↓reduceIte, jacobsonAdIter_eq_zero_of_lt (by omega : m < k - 1), lie_zero, add_zero]

/-- The `k`-th iterated-commutator coefficient `c_k^L(x, y)` at prime exponent `p`. -/
def jacobsonAdCoeff (p : ℕ) (x y : L) (k : ℕ) : L := jacobsonAdIter x y (p - 1) k

/-- Explicit definition of `LieAlgebra.jacobsonAdCoeff`. -/
theorem jacobsonAdCoeff_def (p : ℕ) (x y : L) (k : ℕ) :
    jacobsonAdCoeff p x y k = jacobsonAdIter x y (p - 1) k := (rfl)

private lemma jacobsonAdCoeff_eq_zero_of_isLieAbelian (p : ℕ) [Fact p.Prime] [IsLieAbelian L]
    (x y : L) (k : ℕ) : jacobsonAdCoeff p x y k = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = m + 1 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  rw [jacobsonAdCoeff_def, hm, jacobsonAdIter_succ, jacobsonAdStep_def]
  simp [LieModule.IsTrivial.trivial]

private lemma sum_jacobsonAdIter_step {M : Type*} [AddCommGroup M] (x y : L) (m : ℕ)
    (e : ℕ → L →+ M) : ∑ k ∈ Finset.range (m + 1),
      (e (k + 1) ⁅x, jacobsonAdIter x y m k⁆ + e k ⁅y, jacobsonAdIter x y m k⁆) =
    ∑ k ∈ Finset.range (m + 1 + 1), e k (jacobsonAdIter x y (m + 1) k) := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun k ↦ e k (jacobsonAdIter x y (m + 1) k)),
    Finset.sum_range_succ' (fun k ↦ e k ⁅y, jacobsonAdIter x y m k⁆),
    show ∑ k ∈ Finset.range m, e (k + 1) ⁅y, jacobsonAdIter x y m (k + 1)⁆ =
      ∑ k ∈ Finset.range (m + 1), e (k + 1) ⁅y, jacobsonAdIter x y m (k + 1)⁆ by
      rw [Finset.sum_range_succ, jacobsonAdIter_eq_zero_of_lt (Nat.lt_succ_self m), lie_zero,
        map_zero, add_zero]]
  simp only [jacobsonAdIter_succ, jacobsonAdStep_def, lt_self_iff_false, ↓reduceIte, zero_add,
    Nat.zero_le, add_tsub_cancel_right]; rw [← add_assoc, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  by_cases hkm : k = m; · subst hkm; simp [jacobsonAdIter_eq_zero_of_lt (Nat.lt_succ_self k)]
  · simp [(by omega : k + 1 ≤ m), map_add]
end JacobsonPoly
section JacobsonAlgebra
variable (p : ℕ) (R : Type u) [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
/-- Extraction of `jacobsonAdCoeff p x y k` as the `X ^ k`-coefficient of `(ad_{R[X]}(X ⊗ x + 1 ⊗
y))^(p - 1)(1 ⊗ x)` in `R[X] ⊗[R] L`. -/
theorem lid_rTensor_lcoeff_ad_pow_pred (x y : L) (k : ℕ) :
    TensorProduct.lid R L ((Polynomial.lcoeff R k).rTensor L (((ad (Polynomial R)
      (Polynomial R ⊗[R] L) ((X : Polynomial R) ⊗ₜ[R] x + 1 ⊗ₜ[R] y)) ^ (p - 1)) (1 ⊗ₜ[R] x))) =
      jacobsonAdCoeff p x y k := by
  have had : ∀ m : ℕ, ((ad (Polynomial R) (Polynomial R ⊗[R] L)
      ((X : Polynomial R) ⊗ₜ[R] x + 1 ⊗ₜ[R] y)) ^ m) (1 ⊗ₜ[R] x) =
      ∑ j ∈ Finset.range (m + 1), ((X : Polynomial R) ^ j) ⊗ₜ[R] jacobsonAdIter x y m j := by
    let e (j : ℕ) := (TensorProduct.mk R (Polynomial R) L ((X : Polynomial R) ^ j)).toAddMonoidHom
    intro m; induction m with | zero => simp | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_jacobsonAdIter_step x y m e)
      simp only [e, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, ad_apply, add_lie,
        ExtendScalars.bracket_tmul, one_mul]; rw [mul_comm (X : Polynomial R), pow_succ]
  rw [had (p - 1), map_sum, map_sum, jacobsonAdCoeff_def]; by_cases hk : k < p - 1 + 1
  · rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Polynomial.coeff_X_pow, hj.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]; simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      simp only [LinearMap.rTensor_tmul, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
        show ¬ k = j by rw [Finset.mem_range] at hj; omega, ↓reduceIte, TensorProduct.zero_tmul,
        map_zero], jacobsonAdIter_eq_zero_of_lt (by omega)]

/-- The `i`-th Jacobson Lie polynomial `s_i(x, y) = (i : R)⁻¹ • c_{i - 1}(x, y)` for `1 ≤ i < p`. -/
def jacobsonPoly (x y : L) (i : ℕ) : L :=
  if 1 ≤ i ∧ i ≤ p - 1 then (((i : ZMod p)⁻¹.val : R)) • jacobsonAdCoeff p x y (i - 1) else 0

/-- Explicit definition of `LieAlgebra.jacobsonPoly`. -/
theorem jacobsonPoly_def (x y : L) (i : ℕ) : jacobsonPoly p R x y i = if 1 ≤ i ∧ i ≤ p - 1 then
    (((i : ZMod p)⁻¹.val : R)) • jacobsonAdCoeff p x y (i - 1) else 0 := (rfl)

@[simp] theorem jacobsonPoly_zero_index (x y : L) : jacobsonPoly p R x y 0 = 0 := by
  simp [jacobsonPoly_def]

/-- Naturality of Jacobson's Lie polynomials along any Lie algebra homomorphism. -/
theorem map_jacobsonPoly {L' : Type w} [LieRing L'] [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L')
    (x y : L) (i : ℕ) : f (jacobsonPoly p R x y i) = jacobsonPoly p R (f x) (f y) i := by
  have hiter : ∀ m k : ℕ, f (jacobsonAdIter x y m k) = jacobsonAdIter (f x) (f y) m k := fun m ↦ by
    induction m with | zero => rintro (_ | _) <;> simp | succ m ih =>
      intro k; simp only [jacobsonAdIter_succ, jacobsonAdStep_def, map_add]
      congr 1 <;> split_ifs <;> simp [f.map_lie, ih]
  simp only [jacobsonPoly_def, jacobsonAdCoeff_def]; split_ifs; · rw [map_smul, hiter]
  · exact map_zero f

private lemma natCast_mul_zmod_inv_val [Fact p.Prime] [CharP R p] {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) : (i : R) * (((i : ZMod p)⁻¹.val : ℕ) : R) = 1 := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have hcop : i.Coprime p := (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    have := Nat.le_of_dvd (by omega : 0 < i) hdvd; omega).symm
  have hφ := congrArg (ZMod.castHom (dvd_refl p) R) (show ((i * (i : ZMod p)⁻¹.val : ℕ) : ZMod p) =
      1 by rw [Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime i p).mpr hcop)])
  rw [Nat.cast_mul, map_mul, map_natCast, map_natCast, map_one] at hφ; exact hφ

/-- Defining relation `i • s_i(x, y) = c_{i - 1}(x, y)` for `1 ≤ i ≤ p - 1`. -/
theorem nsmul_jacobsonPoly_eq_jacobsonAdCoeff [Fact p.Prime] [CharP R p] (x y : L) {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) :
    (i : R) • jacobsonPoly p R x y i = jacobsonAdCoeff p x y (i - 1) := by
  simp only [jacobsonPoly_def, hi1, hip, and_self, ↓reduceIte, smul_smul,
    natCast_mul_zmod_inv_val p R hi1 hip, one_smul]

private lemma jacobsonPoly_self_neg_self [Fact p.Prime] (x : L) (i : ℕ) :
    jacobsonPoly p R x (-x) i = 0 := by
  have hiter : ∀ m k : ℕ, 1 ≤ m → jacobsonAdIter x (-x) m k = 0 := fun m ↦ by
    induction m with | zero => intro _ h; omega | succ m ih =>
      intro k _; rw [jacobsonAdIter_succ, jacobsonAdStep_def]; cases m with
      | zero => rcases k with _ | _ | k <;> simp | succ m => simp [ih _ (Nat.succ_pos m)]
  simp [jacobsonPoly_def, jacobsonAdCoeff_def,
    hiter (p - 1) (i - 1) (by have := (Fact.out : p.Prime).two_le; omega)]
end JacobsonAlgebra
section AssocPoly
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Polynomial.algebra
variable (p : ℕ) (R : Type u) [CommRing R] {A : Type v} [Ring A] [Algebra R A]
/-- Identification of `jacobsonAdCoeff p x y k` with the `X ^ k`-coefficient of `(ad_{A[X]}(C x * X
+ C y))^(p - 1)(C x)` in any associative `R`-algebra `A`. -/
theorem coeff_ad_pow_poly_assoc (x y : A) (k : ℕ) :
    (((ad (Polynomial R) (Polynomial A) (C x * X + C y)) ^ (p - 1)) (C x)).coeff k =
      jacobsonAdCoeff p x y k := by
  have had : ∀ m : ℕ, ((ad (Polynomial R) (Polynomial A) (C x * X + C y)) ^ m) (C x) =
      ∑ j ∈ Finset.range (m + 1), C (jacobsonAdIter x y m j) * X ^ j := by
    let e : ℕ → A →+ Polynomial A := fun j ↦
      ⟨⟨fun a ↦ C a * X ^ j, by simp⟩, fun a b ↦ by dsimp only; rw [map_add, add_mul]⟩
    intro m; induction m with | zero => simp | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_jacobsonAdIter_step x y m e)
      simp only [e, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ad_apply]
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_eq_monomial]
      simp only [Ring.lie_def, add_mul, mul_add, Polynomial.monomial_mul_monomial,
        Polynomial.C_mul_monomial, Polynomial.monomial_mul_C, Nat.add_comm 1 j, map_sub]; abel
  rw [had (p - 1), Polynomial.finsetSum_coeff, jacobsonAdCoeff_def]; by_cases hk : k < p - 1 + 1
  · rw [Finset.sum_eq_single k (fun j _ hj ↦ by
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hj.symm])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]; simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      show ¬ k = j by rw [Finset.mem_range] at hj; omega, ↓reduceIte, mul_zero],
      jacobsonAdIter_eq_zero_of_lt (by omega)]
end AssocPoly
section RestrictedClass
/-- A **restricted Lie algebra** (`p`-Lie algebra) over `R` of prime characteristic `p`. -/
class Restricted (p : ℕ) (R : Type u) (L : Type v) [Fact p.Prime] [CommRing R] [CharP R p]
    [LieRing L] [LieAlgebra R L] where
  /-- The restricted `p`-mapping `x ↦ x^[p]`. -/
  pMap : L → L
  /-- Axiom (R1): `p`-semilinearity `(c • x)^[p] = c^p • x^[p]`. -/
  pMap_smul : ∀ (c : R) (x : L), pMap (c • x) = (c ^ p) • pMap x
  /-- Axiom (R2): restricted adjoint identity `ad(x^[p]) = (ad x)^p`. -/
  ad_pMap : ∀ x : L, ad R L (pMap x) = (ad R L x) ^ p
  /-- Axiom (R3): Jacobson's sum identity `(x + y)^[p] = x^[p] + y^[p] + ∑ s_i(x, y)`. -/
  pMap_add : ∀ x y : L,
    pMap (x + y) = pMap x + pMap y + ∑ i ∈ Finset.Icc 1 (p - 1), jacobsonPoly p R x y i
variable (p : ℕ) (R : Type u) {L : Type v} [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [Restricted p R L]
/-- The unary `p`-operation `x^[p]` on a restricted Lie algebra `L` over `R`. -/
def pMap (x : L) : L := Restricted.pMap p R x

/-- Explicit definition of `LieAlgebra.pMap`. -/
theorem pMap_def (x : L) : pMap p R x = Restricted.pMap p R x := (rfl)

@[simp] theorem pMap_smul (c : R) (x : L) : pMap p R (c • x) = (c ^ p) • pMap p R x :=
  Restricted.pMap_smul c x

/-- Restricted adjoint identity `ad(x^[p]) = (ad x)^p`. -/
theorem ad_pMap (x : L) : ad R L (pMap p R x) = (ad R L x) ^ p := Restricted.ad_pMap x

@[simp] theorem ad_pMap_apply (x y : L) : ⁅pMap p R x, y⁆ = ((ad R L x) ^ p) y := by
  rw [← ad_apply R, ad_pMap]

/-- Jacobson's sum identity `(x + y)^[p] = x^[p] + y^[p] + ∑ s_i(x, y)`. -/
theorem pMap_add (x y : L) : pMap p R (x + y) =
    pMap p R x + pMap p R y + ∑ i ∈ Finset.Icc 1 (p - 1), jacobsonPoly p R x y i :=
  Restricted.pMap_add x y

@[simp, grind =] theorem pMap_zero : pMap p R (0 : L) = 0 := by
  simpa [zero_pow (Fact.out : p.Prime).ne_zero] using pMap_smul p R (0 : R) (0 : L)

@[simp, grind =] theorem pMap_neg (x : L) : pMap p R (-x) = -pMap p R x := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · have hsum := pMap_add 2 R x (-x)
    simp only [add_neg_cancel, pMap_zero, jacobsonPoly_self_neg_self, Finset.sum_const_zero,
      add_zero] at hsum; exact eq_neg_of_add_eq_zero_right hsum.symm
  · rw [← neg_one_smul R x, pMap_smul, Odd.neg_one_pow hodd, neg_one_smul]
end RestrictedClass
end LieAlgebra
namespace LieHom
section Morphisms
variable (p : ℕ) {R : Type u} {L : Type v} {L' : Type w} {L'' : Type*} [Fact p.Prime] [CommRing R]
  [CharP R p] [LieRing L] [LieAlgebra R L] [LieAlgebra.Restricted p R L]
  [LieRing L'] [LieAlgebra R L'] [LieAlgebra.Restricted p R L']
  [LieRing L''] [LieAlgebra R L''] [LieAlgebra.Restricted p R L'']
/-- A Lie homomorphism `f : L →ₗ⁅R⁆ L'` is **restricted** if `f(x^[p]) = f(x)^[p]`. -/
def IsRestricted (f : L →ₗ⁅R⁆ L') : Prop :=
  ∀ x : L, f (LieAlgebra.pMap p R x) = LieAlgebra.pMap p R (f x)

@[simp, grind =] theorem isRestricted_iff {f : L →ₗ⁅R⁆ L'} :
    f.IsRestricted p ↔ ∀ x : L, f (LieAlgebra.pMap p R x) = LieAlgebra.pMap p R (f x) := Iff.rfl

/-- A restricted Lie homomorphism commutes with `LieAlgebra.pMap`. -/
theorem IsRestricted.map_pMap {f : L →ₗ⁅R⁆ L'} (hf : f.IsRestricted p) (x : L) :
    f (LieAlgebra.pMap p R x) = LieAlgebra.pMap p R (f x) := hf x

/-- The identity Lie homomorphism is restricted. -/
theorem isRestricted_id : (LieHom.id : L →ₗ⁅R⁆ L).IsRestricted p := fun _ ↦ rfl

/-- The composition of two restricted Lie homomorphisms is restricted. -/
theorem IsRestricted.comp {g : L' →ₗ⁅R⁆ L''} {f : L →ₗ⁅R⁆ L'}
    (hg : g.IsRestricted p) (hf : f.IsRestricted p) : (g.comp f).IsRestricted p :=
  fun x ↦ by rw [LieHom.comp_apply, hf x, hg (f x), LieHom.comp_apply]
end Morphisms
section ChiReduced
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : ℕ) {R : Type u} {L : Type v} {A : Type w} [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [LieAlgebra.Restricted p R L] [Ring A] [Algebra R A]
/-- A Lie homomorphism `ρ : L →ₗ⁅R⁆ A` is **`χ`-reduced** if `ρ(x)^p - ρ(x^[p]) = χ(x)^p • 1`. -/
def IsChiReduced (χ : Module.Dual R L) (ρ : L →ₗ⁅R⁆ A) : Prop :=
  ∀ x : L, ρ x ^ p - ρ (LieAlgebra.pMap p R x) = (χ x ^ p) • (1 : A)

@[simp, grind =] theorem isChiReduced_iff {χ : Module.Dual R L} {ρ : L →ₗ⁅R⁆ A} :
    ρ.IsChiReduced p χ ↔ ∀ x, ρ x ^ p - ρ (LieAlgebra.pMap p R x) = (χ x ^ p) • (1 : A) := Iff.rfl

/-- A Lie homomorphism `ρ : L →ₗ⁅R⁆ A` is a **restricted representation** if `ρ(x)^p = ρ(x^[p])`. -/
def IsRestrictedRep (ρ : L →ₗ⁅R⁆ A) : Prop := ∀ x : L, ρ x ^ p = ρ (LieAlgebra.pMap p R x)

@[simp, grind =] theorem isRestrictedRep_iff {ρ : L →ₗ⁅R⁆ A} :
    ρ.IsRestrictedRep p ↔ ∀ x : L, ρ x ^ p = ρ (LieAlgebra.pMap p R x) := Iff.rfl

/-- A Lie map is `0`-reduced if and only if it is a restricted representation. -/
theorem isChiReduced_zero_iff {ρ : L →ₗ⁅R⁆ A} : ρ.IsChiReduced p 0 ↔ ρ.IsRestrictedRep p := by
  simp [isChiReduced_iff, isRestrictedRep_iff, zero_pow (Fact.out : p.Prime).ne_zero, sub_eq_zero]

/-- Postcomposing a `χ`-reduced Lie map with an `R`-algebra map preserves `IsChiReduced`. -/
theorem IsChiReduced.comp_algHom {B : Type*} [Ring B] [Algebra R B] {χ : Module.Dual R L}
    {ρ : L →ₗ⁅R⁆ A} (hρ : ρ.IsChiReduced p χ) (φ : A →ₐ[R] B) :
    ((φ : A →ₗ⁅R⁆ B).comp ρ).IsChiReduced p χ := fun x ↦ by
  simpa only [LieHom.comp_apply, AlgHom.coe_toLieHom, map_sub, map_pow, map_smul, map_one] using
    congrArg φ (hρ x)

/-- Postcomposing a restricted representation with an algebra map preserves `IsRestrictedRep`. -/
theorem IsRestrictedRep.comp_algHom {B : Type*} [Ring B] [Algebra R B] {ρ : L →ₗ⁅R⁆ A}
    (hρ : ρ.IsRestrictedRep p) (φ : A →ₐ[R] B) : ((φ : A →ₗ⁅R⁆ B).comp ρ).IsRestrictedRep p := by
  rw [← isChiReduced_zero_iff] at hρ ⊢; exact hρ.comp_algHom p φ
end ChiReduced
end LieHom
namespace LieSubalgebra
variable (p : ℕ) {R : Type u} {L : Type v}
  [Fact p.Prime] [CommRing R] [CharP R p] [LieRing L] [LieAlgebra R L] [LieAlgebra.Restricted p R L]
/-- A Lie subalgebra `S ≤ L` is **restricted** (`p`-subalgebra) if `x^[p] ∈ S` for all `x ∈ S`. -/
def IsRestricted (S : LieSubalgebra R L) : Prop := ∀ ⦃x : L⦄, x ∈ S → LieAlgebra.pMap p R x ∈ S

@[simp, grind =] theorem isRestricted_iff {S : LieSubalgebra R L} :
    S.IsRestricted p ↔ ∀ ⦃x : L⦄, x ∈ S → LieAlgebra.pMap p R x ∈ S := Iff.rfl

/-- The top Lie subalgebra `⊤` is restricted. -/
theorem isRestricted_top : (⊤ : LieSubalgebra R L).IsRestricted p := fun _ _ ↦ trivial

/-- The bottom Lie subalgebra `⊥` is restricted. -/
theorem isRestricted_bot : (⊥ : LieSubalgebra R L).IsRestricted p := fun x hx ↦ by
  rw [LieSubalgebra.mem_bot] at hx ⊢; rw [hx, LieAlgebra.pMap_zero]

/-- Canonical restricted Lie algebra structure on a restricted Lie subalgebra `S ≤ L`. -/
@[instance_reducible] def IsRestricted.instRestricted {S : LieSubalgebra R L}
    (hS : S.IsRestricted p) : LieAlgebra.Restricted p R S where
  pMap x := ⟨LieAlgebra.pMap p R x.1, hS x.2⟩
  pMap_smul c x := Subtype.ext (LieAlgebra.pMap_smul p R c x.1)
  ad_pMap x := by
    ext y; have hpow : ∀ m : ℕ, (((LieAlgebra.ad R S x) ^ m) y).1 = ((LieAlgebra.ad R L x.1) ^ m)
        y.1 := fun m ↦ by induction m with | zero => rfl | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact congrArg (⁅x.1, ·⁆) ih
    exact (LinearMap.congr_fun (LieAlgebra.ad_pMap p R x.1) y.1).trans (hpow p).symm
  pMap_add x y := Subtype.ext <| by
    have hsum : (∑ i ∈ Finset.Icc 1 (p - 1), LieAlgebra.jacobsonPoly p R x y i : S).1 =
        ∑ i ∈ Finset.Icc 1 (p - 1), LieAlgebra.jacobsonPoly p R x.1 y.1 i := by
      change S.incl (∑ i ∈ Finset.Icc 1 (p - 1), LieAlgebra.jacobsonPoly p R x y i) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ LieAlgebra.map_jacobsonPoly p R S.incl x y i
    simp only [AddMemClass.coe_add, LieAlgebra.pMap_add, hsum]

/-- The canonical inclusion of a restricted Lie subalgebra is a restricted Lie homomorphism. -/
theorem IsRestricted.isRestricted_incl {S : LieSubalgebra R L} (hS : S.IsRestricted p) :
    let _ := hS.instRestricted p; S.incl.IsRestricted p := fun _ ↦ (rfl)
end LieSubalgebra
namespace LieIdeal
variable (p : ℕ) {R : Type u} {L : Type v}
  [Fact p.Prime] [CommRing R] [CharP R p] [LieRing L] [LieAlgebra R L] [LieAlgebra.Restricted p R L]
/-- A Lie ideal `I ◁ L` is **restricted** (`p`-ideal) if `x^[p] ∈ I` for all `x ∈ I`. -/
def IsRestricted (I : LieIdeal R L) : Prop := ∀ ⦃x : L⦄, x ∈ I → LieAlgebra.pMap p R x ∈ I

@[simp, grind =] theorem isRestricted_iff {I : LieIdeal R L} :
    I.IsRestricted p ↔ ∀ ⦃x : L⦄, x ∈ I → LieAlgebra.pMap p R x ∈ I := Iff.rfl

/-- A Lie ideal is restricted iff its underlying Lie subalgebra is restricted. -/
theorem isRestricted_toLieSubalgebra_iff {I : LieIdeal R L} :
    I.toLieSubalgebra.IsRestricted p ↔ I.IsRestricted p := Iff.rfl

/-- The top Lie ideal `⊤` is restricted. -/
theorem isRestricted_top : (⊤ : LieIdeal R L).IsRestricted p := fun _ _ ↦ trivial

/-- The bottom Lie ideal `⊥` is restricted. -/
theorem isRestricted_bot : (⊥ : LieIdeal R L).IsRestricted p := fun x hx ↦ by
  rw [LieSubmodule.mem_bot] at hx ⊢; rw [hx, LieAlgebra.pMap_zero]
end LieIdeal
private lemma choose_prime_nsmul_eq_zero {p : ℕ} [Fact p.Prime] (R : Type*) [CommRing R]
    [CharP R p] {M : Type*} [AddCommGroup M] [Module R M] {k : ℕ} (hk0 : k ≠ 0) (hkp : k ≠ p)
    (hle : k ≤ p) (m : M) : (p.choose k) • m = 0 := by
  rw [← Nat.cast_smul_eq_nsmul R, (CharP.cast_eq_zero_iff R p _).mpr
    (Nat.Prime.dvd_choose_self Fact.out hk0 (by omega)), zero_smul]

private lemma neg_pow_prime_assoc (p : ℕ) (R : Type*) [Fact p.Prime] [CommRing R] [CharP R p]
    {A : Type*} [Ring A] [Algebra R A] (a : A) : (-a) ^ p = -(a ^ p) := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · symm; rw [← neg_one_smul R (a ^ 2), CharTwo.neg_eq, one_smul, neg_sq]
  · exact Odd.neg_pow hodd a

private lemma choose_pred_prime_cast_zmod {p : ℕ} [Fact p.Prime] :
    ∀ {j : ℕ}, j ≤ p - 1 → (((p - 1).choose j : ℕ) : ZMod p) = (-1 : ZMod p) ^ j
  | 0, _ => by simp | j + 1, hj => by
    have hcop : p.Coprime (j + 1) := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd (Nat.succ_pos j) hdvd; omega
    apply ((ZMod.isUnit_iff_coprime (j + 1) p).mpr hcop.symm).mul_left_inj.mp
    have hrec := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq (p - 1) j)
    have h0 := congrArg (Nat.cast : ℕ → ZMod p) (by omega : (p - 1 - j) + (j + 1) = p)
    rw [ZMod.natCast_self, Nat.cast_add] at h0; rw [Nat.cast_mul, Nat.cast_mul] at hrec
    rw [hrec, choose_pred_prime_cast_zmod (by omega), eq_neg_of_add_eq_zero_left h0, pow_succ]; ring

private lemma derivative_pow_linear {A : Type*} [Ring A] (x y : A) :
    ∀ n : ℕ, Polynomial.derivative ((C x * X + C y) ^ n) =
      ∑ j ∈ Finset.range n, (C x * X + C y) ^ j * C x * (C x * X + C y) ^ (n - 1 - j)
  | 0 => by simp | n + 1 => by
    rw [pow_succ, Polynomial.derivative_mul, derivative_pow_linear x y n,
      (by simp : Polynomial.derivative (C x * X + C y) = C x), Finset.sum_mul,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [show n - j = n - 1 - j + 1 by omega, pow_succ, mul_assoc,
        mul_assoc])
namespace LieAlgebra
section AssociativeModel
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Polynomial.algebra
variable (p : ℕ) (R : Type u) [Fact p.Prime] [CommRing R] [CharP R p] {A : Type v} [Ring A]
  [Algebra R A]
private lemma ad_pow_prime (a : A) : ad R A (a ^ p) = (ad R A a) ^ p := by
  have hp : p.Prime := Fact.out
  have hsub : ({0, p} : Finset ℕ) ⊆ Finset.range (p + 1) := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> simp
  rw [TauCeti.LieAlgebra.ad_pow_eq_sum, ← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hp.ne_zero.symm]; ext b
    simp [Nat.choose_self, neg_pow_prime_assoc p R a, ad_apply, Ring.lie_def, sub_eq_add_neg,
      add_comm]
  · intro m hm hnot; rw [Finset.mem_range] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact choose_prime_nsmul_eq_zero R (p := p) hnot.1 hnot.2 (by omega) _

/-- **Jacobson's associative `p`-th power identity**: `(x + y)^p = x^p + y^p + ∑ s_i(x, y)`. -/
theorem add_pow_prime_eq_add_sum_jacobsonPoly (x y : A) :
    (x + y) ^ p = x ^ p + y ^ p + ∑ i ∈ Finset.Icc 1 (p - 1), jacobsonPoly p R x y i := by
  have hp : p.Prime := Fact.out; set P : Polynomial A := (C x * X + C y) ^ p
  have hneg1 : (-1 : R) ^ (p - 1) = 1 := hp.eq_two_or_odd'.elim
    (fun h2 ↦ by subst h2; exact (pow_one (-1 : R)).trans (CharTwo.neg_eq (1 : R)))
    fun hodd ↦ Even.neg_one_pow (Nat.Odd.sub_odd hodd odd_one)
  have had_eq_deriv : ((ad (Polynomial R) (Polynomial A) (C x * X + C y)) ^ (p - 1)) (C x) =
      Polynomial.derivative P := by
    set u : Polynomial A := C x * X + C y
    rw [TauCeti.LieAlgebra.ad_pow_apply, derivative_pow_linear x y p,
      Nat.sub_add_cancel hp.one_lt.le]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    have hchoose : (((p - 1).choose j : ℕ) : R) = (-1 : R) ^ j := by
      simpa using congrArg (ZMod.castHom (dvd_refl p) R) (choose_pred_prime_cast_zmod (by omega))
    have hneg : (-u) ^ (p - 1 - j) = ((-1 : R) ^ (p - 1 - j)) • u ^ (p - 1 - j) := by
      rw [neg_eq_neg_one_mul, Commute.mul_pow (Commute.neg_one_left u), ← Int.cast_one,
        ← Int.cast_neg, ← Int.cast_pow, ← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul R]; simp
    rw [← Nat.cast_smul_eq_nsmul R, hchoose, hneg, mul_smul_comm, smul_smul, ← pow_add,
      Nat.add_sub_of_le (by omega : j ≤ p - 1), hneg1, one_smul]
  have heval1 : P.eval 1 = (x + y) ^ p := by
    let ev1 := Polynomial.eval₂RingHom' (RingHom.id A) 1 fun _ ↦ Commute.one_right _
    change ev1 ((C x * X + C y) ^ p) = (x + y) ^ p; rw [map_pow, map_add, map_mul]; simp [ev1]
  have hlead : ∀ n : ℕ, (((C x * X + C y) ^ n).coeff n = x ^ n) ∧
      (((C x * X + C y) ^ n).coeff 0 = y ^ n) ∧ (∀ k > n, ((C x * X + C y) ^ n).coeff k = 0) :=
    fun n ↦ by induction n with
    | zero => refine ⟨by simp, by simp, fun k hk ↦ ?_⟩; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
        ⟨k - 1, by omega⟩; simp [Polynomial.coeff_one]
    | succ n ih =>
      have hmul (k : ℕ) : ((C x * X + C y) ^ (n + 1)).coeff (k + 1) =
          ((C x * X + C y) ^ n).coeff k * x + ((C x * X + C y) ^ n).coeff (k + 1) * y := by
        rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
      refine ⟨by rw [hmul n, ih.1, ih.2.2 _ (Nat.lt_succ_self n), zero_mul, add_zero, pow_succ],
        by rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X_zero,
            zero_add, Polynomial.coeff_mul_C, ih.2.1, pow_succ], fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hmul m, ih.2.2 m (by omega), ih.2.2 (m + 1) (by omega), zero_mul, zero_mul, add_zero]
  have hcoeff_mid {i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p - 1) : P.coeff i = jacobsonPoly p R x y i := by
    have hc : jacobsonAdCoeff p x y (i - 1) = (i : R) • P.coeff i := by
      rw [← coeff_ad_pow_poly_assoc p R x y (i - 1), had_eq_deriv, Polynomial.coeff_derivative]
      have hcast : ((i - 1 : ℕ) : A) + 1 = algebraMap R A (i : R) := by
        rw [← Nat.cast_succ, show (i - 1).succ = i by omega, map_natCast]
      rw [Nat.sub_add_cancel hi1, hcast, ← Algebra.commutes, ← Algebra.smul_def]
    have hmul_R : (((i : ZMod p)⁻¹.val : ℕ) : R) * (i : R) = 1 := by
      rw [mul_comm]; exact natCast_mul_zmod_inv_val p R hi1 hip
    simp only [jacobsonPoly_def, hi1, hip, and_self, ↓reduceIte, hc, smul_smul, hmul_R, one_smul]
  have hrange_p : ∑ i ∈ Finset.range p, P.coeff i =
      (∑ k ∈ Finset.range (p - 1), P.coeff (k + 1)) + P.coeff 0 := by
    conv_lhs => rw [(Nat.sub_add_cancel hp.one_lt.le).symm]
    exact Finset.sum_range_succ' P.coeff (p - 1)
  have hsum_Icc : ∑ i ∈ Finset.Icc 1 (p - 1), jacobsonPoly p R x y i =
      ∑ k ∈ Finset.range (p - 1), jacobsonPoly p R x y (k + 1) := by
    rw [show Finset.Icc 1 (p - 1) = Finset.Ico 1 p by ext; simp; omega, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]
  rw [← heval1, Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_iff.mpr (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (hlead p).2.2))]
  simp only [one_pow, mul_one]; rw [Finset.sum_range_succ, (hlead p).1, hrange_p, (hlead p).2.1,
    hsum_Icc, Finset.sum_congr rfl fun k hk ↦ hcoeff_mid (by omega)
      (by rw [Finset.mem_range] at hk; omega)]; abel

variable (A) in
/-- Restricted Lie algebra structure on an associative `R`-algebra `A` via `x^[p] = x^p`. -/
@[instance_reducible] def Restricted.ofAssociativeRing : Restricted p R A where
  pMap x := x ^ p; pMap_smul c x := smul_pow c x p
  ad_pMap := ad_pow_prime p R; pMap_add := add_pow_prime_eq_add_sum_jacobsonPoly p R

/-- On an associative `R`-algebra, `LieAlgebra.pMap` evaluates to `x ^ p`. -/
theorem pMap_ofAssociativeRing_apply (x : A) :
    let _ := Restricted.ofAssociativeRing p R A; pMap p R x = x ^ p := (rfl)
end AssociativeModel
section AbelianModel
/-- Trivial restricted Lie structure `x^[p] = 0` on an abelian Lie algebra `L` over `R`. -/
@[instance_reducible] def Restricted.ofIsLieAbelian (p : ℕ) (R : Type u) (L : Type v)
    [Fact p.Prime] [CommRing R] [CharP R p] [LieRing L] [LieAlgebra R L] [IsLieAbelian L] :
    Restricted p R L where
  pMap := 0; pMap_smul _ _ := (smul_zero _).symm
  ad_pMap x := by
    have had0 : ad R L x = 0 := by ext y; exact LieModule.IsTrivial.trivial x y
    rw [Pi.zero_apply, map_zero, had0, zero_pow (Fact.out : p.Prime).ne_zero]
  pMap_add _ _ := by simp [jacobsonPoly_def, jacobsonAdCoeff_eq_zero_of_isLieAbelian]

/-- On an abelian Lie algebra with trivial `Restricted` structure, `pMap` vanishes. -/
theorem pMap_ofIsLieAbelian_apply (p : ℕ) (R : Type u) {L : Type v} [Fact p.Prime] [CommRing R]
    [CharP R p] [LieRing L] [LieAlgebra R L] [IsLieAbelian L] (x : L) :
    let _ := Restricted.ofIsLieAbelian p R L; pMap p R x = 0 := (rfl)
end AbelianModel
end LieAlgebra
namespace TauCeti
section DerivationModel
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.Restricted.ofAssociativeRing
variable (p : ℕ) (R : Type u) (B : Type v) [Fact p.Prime] [CommRing R] [CharP R p]
  [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]
/-- `TauCeti.derivationLieAlgebra R B` is a restricted Lie subalgebra of `Module.End R B`. -/
theorem derivationLieAlgebra.isRestricted : (derivationLieAlgebra R B).IsRestricted p :=
  fun _ hD ↦ pow_expChar_mem_derivationLieAlgebra p hD

/-- Canonical restricted Lie algebra structure on `TauCeti.derivationLieAlgebra R B`. -/
instance derivationLieAlgebra.instRestricted :
    LieAlgebra.Restricted p R (derivationLieAlgebra R B) :=
  (derivationLieAlgebra.isRestricted p R B).instRestricted p

@[simp] theorem derivationLieAlgebra.coe_pMap (D : derivationLieAlgebra R B) :
    (LieAlgebra.pMap p R D : Module.End R B) = (D : Module.End R B) ^ p := (rfl)
end DerivationModel
end TauCeti
namespace Derivation
section CommDerivation
variable (p : ℕ) (R : Type u) (B : Type v) [Fact p.Prime] [CommRing R] [CharP R p]
  [CommRing B] [Algebra R B]
/-- Canonical restricted Lie algebra structure on `Derivation R B B` for commutative `B`. -/
instance instRestricted : LieAlgebra.Restricted p R (Derivation R B B) where
  pMap D := TauCeti.derivationEquivDerivationLieAlgebra.symm
    (LieAlgebra.pMap p R (TauCeti.derivationEquivDerivationLieAlgebra D))
  pMap_smul c D := by
    let e := TauCeti.derivationEquivDerivationLieAlgebra (R := R) (A := B)
    change e.symm (LieAlgebra.pMap p R (e (c • D))) = c ^ p • e.symm (LieAlgebra.pMap p R (e D))
    rw [show e (c • D) = c • e D from e.map_smul c D, LieAlgebra.pMap_smul,
      show e.symm (c ^ p • LieAlgebra.pMap p R (e D)) = _ from e.symm.map_smul _ _]; rfl
  ad_pMap D := by
    let e := TauCeti.derivationEquivDerivationLieAlgebra (R := R) (A := B); ext E x
    have hpow : ∀ m : ℕ, e (((LieAlgebra.ad R (Derivation R B B) D) ^ m) E) =
        ((LieAlgebra.ad R (TauCeti.derivationLieAlgebra R B) (e D)) ^ m) (e E) := fun m ↦ by
      induction m with | zero => rfl | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; exact e.map_lie D _
    have heq : e (⁅e.symm (LieAlgebra.pMap p R (e D)), E⁆) =
        ((LieAlgebra.ad R (TauCeti.derivationLieAlgebra R B) (e D)) ^ p) (e E) := by
      rw [e.map_lie, e.apply_symm_apply]; exact LinearMap.congr_fun (LieAlgebra.ad_pMap p R (e D)) _
    exact DFunLike.congr_fun (e.injective (heq.trans (hpow p).symm)) x
  pMap_add D₁ D₂ := by
    let e := TauCeti.derivationEquivDerivationLieAlgebra (R := R) (A := B); apply e.injective
    change e (e.symm (LieAlgebra.pMap p R (e (D₁ + D₂)))) =
      e (e.symm (LieAlgebra.pMap p R (e D₁)) + e.symm (LieAlgebra.pMap p R (e D₂)) +
        ∑ i ∈ Finset.Icc 1 (p - 1), LieAlgebra.jacobsonPoly p R D₁ D₂ i)
    rw [e.apply_symm_apply, map_add, LieAlgebra.pMap_add, map_add, map_add, e.apply_symm_apply,
      e.apply_symm_apply, map_sum]; exact congrArg _
        (Finset.sum_congr rfl fun i _ ↦ (LieAlgebra.map_jacobsonPoly p R e.toLieHom D₁ D₂ i).symm)

@[simp] theorem pMap_apply (D : Derivation R B B) (b : B) :
    LieAlgebra.pMap p R D b = (((D : Module.End R B) ^ p) b) := by
  let e := TauCeti.derivationEquivDerivationLieAlgebra (R := R) (A := B)
  have hdef : LieAlgebra.pMap p R D = e.symm (LieAlgebra.pMap p R (e D)) := (rfl)
  have hend : (e D : Module.End R B) = (D : Module.End R B) :=
    LinearMap.ext fun x ↦ TauCeti.derivationEquivDerivationLieAlgebra_apply D x
  rw [hdef, TauCeti.derivationEquivDerivationLieAlgebra_symm_apply]; exact LinearMap.congr_fun
    ((TauCeti.derivationLieAlgebra.coe_pMap p R B (e D)).trans (congrArg (· ^ p) hend)) b
end CommDerivation
end Derivation
section SeparationWitnesses
attribute [local instance 100] LieRing.ofAssociativeRing
/-- **Separation witness**: on a nontrivial commutative ring `R` of prime characteristic `p`, `0 :
(R, 0) →ₗ⁅R⁆ (R, ·^p)` is restricted whereas `id : (R, 0) →ₗ⁅R⁆ (R, ·^p)` is a Lie automorphism that
is not restricted. -/
theorem LieHom.exists_isRestricted_and_not_isRestricted (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] [Nontrivial R] :
    have _ : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
    let rZero := LieAlgebra.Restricted.ofIsLieAbelian p R R
    let rPow := LieAlgebra.Restricted.ofAssociativeRing p R R
    (∃ f : R →ₗ⁅R⁆ R, @LieHom.IsRestricted p R R R _ _ _ _ _ rZero _ _ rPow f) ∧
      (∃ f : R →ₗ⁅R⁆ R, Function.Bijective f ∧
        ¬ @LieHom.IsRestricted p R R R _ _ _ _ _ rZero _ _ rPow f) := by
  have : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
  refine ⟨⟨0, fun _ ↦ (zero_pow (Fact.out : p.Prime).ne_zero).symm⟩,
    ⟨LieHom.id, Function.bijective_id, fun hid ↦ zero_ne_one ((hid 1).trans (one_pow p))⟩⟩

/-- Non-vacuity witness for `LieHom.IsRestrictedRep` on a nontrivial ring `R` of char `p`. -/
theorem LieHom.exists_isRestrictedRep_and_not_isRestrictedRep (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] [Nontrivial R] :
    have _ : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
    let _ := LieAlgebra.Restricted.ofIsLieAbelian p R R
    (∃ ρ : R →ₗ⁅R⁆ R, ρ.IsRestrictedRep p) ∧ (∃ ρ : R →ₗ⁅R⁆ R, ¬ ρ.IsRestrictedRep p) := by
  have : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
  let _ := LieAlgebra.Restricted.ofIsLieAbelian p R R
  refine ⟨⟨0, fun _ ↦ zero_pow (Fact.out : p.Prime).ne_zero⟩,
    ⟨LieHom.id, fun hid ↦ one_ne_zero ((one_pow p).symm.trans (hid 1))⟩⟩

/-- Non-vacuity witness for `LieHom.IsChiReduced` at `χ = id` on a nontrivial ring `R`. -/
theorem LieHom.exists_isChiReduced_and_not_isChiReduced (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] [Nontrivial R] :
    have _ : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
    let _ := LieAlgebra.Restricted.ofIsLieAbelian p R R
    (∃ ρ : R →ₗ⁅R⁆ R, ρ.IsChiReduced p LinearMap.id) ∧
      (∃ ρ : R →ₗ⁅R⁆ R, ¬ ρ.IsChiReduced p LinearMap.id) := by
  have : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
  let _ := LieAlgebra.Restricted.ofIsLieAbelian p R R
  refine ⟨⟨LieHom.id, fun x ↦ by change x ^ p - 0 = (x ^ p) * 1; ring⟩, ⟨0, fun h0 ↦ ?_⟩⟩
  have h1 := h0 1; simp [zero_pow (Fact.out : p.Prime).ne_zero] at h1

/-- Non-vacuity witness for `LieIdeal.IsRestricted` on `Polynomial R` over nontrivial `R`. -/
theorem LieIdeal.exists_isRestricted_and_not_isRestricted (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] [Nontrivial R] :
    let _ := LieAlgebra.Restricted.ofAssociativeRing p R (Polynomial R)
    (∃ I : LieIdeal R (Polynomial R), I.IsRestricted p) ∧
      (∃ I : LieIdeal R (Polynomial R), ¬ I.IsRestricted p) := by
  let _ := LieAlgebra.Restricted.ofAssociativeRing p R (Polynomial R)
  refine ⟨⟨⊤, isRestricted_top p⟩, ⟨{
    carrier := {f | f.coeff p = 0}, zero_mem' := by simp
    add_mem' := fun {f g} hf hg ↦ by simp only [Set.mem_ofPred_eq] at hf hg ⊢; simp [hf, hg]
    smul_mem' := fun c {f} hf ↦ by simp only [Set.mem_ofPred_eq] at hf ⊢; simp [hf]
    lie_mem := fun {g f} _ ↦ by simp [Ring.lie_def, mul_comm] }, fun hI ↦ ?_⟩⟩
  have hX : (X : Polynomial R).coeff p = 0 := by
    simp [Polynomial.coeff_X, (Fact.out : p.Prime).ne_one.symm]
  exact one_ne_zero ((Polynomial.coeff_X_pow_self (R := R) p).symm.trans (hI hX))

/-- Non-vacuity witness for `LieSubalgebra.IsRestricted` on `Polynomial R` over nontrivial `R`. -/
theorem LieSubalgebra.exists_isRestricted_and_not_isRestricted (p : ℕ) (R : Type u) [Fact p.Prime]
    [CommRing R] [CharP R p] [Nontrivial R] :
    let _ := LieAlgebra.Restricted.ofAssociativeRing p R (Polynomial R)
    (∃ S : LieSubalgebra R (Polynomial R), S.IsRestricted p) ∧
      (∃ S : LieSubalgebra R (Polynomial R), ¬ S.IsRestricted p) := by
  let _ := LieAlgebra.Restricted.ofAssociativeRing p R (Polynomial R)
  obtain ⟨⟨I₁, h₁⟩, ⟨I₂, h₂⟩⟩ := LieIdeal.exists_isRestricted_and_not_isRestricted p R
  exact ⟨⟨I₁.toLieSubalgebra, h₁⟩, ⟨I₂.toLieSubalgebra, h₂⟩⟩
end SeparationWitnesses
namespace LieAlgebra
section PShift
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : ℕ) (R : Type u) {L : Type v} [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [Restricted p R L]
/-- The **central Frobenius `p`-shift** `ζ_L(x) = ι(x)^p - ι(x^[p]) ∈ U(L)`. -/
noncomputable def pShift (x : L) : UEA R L := ι R x ^ p - ι R (pMap p R x)

/-- Explicit definition of `LieAlgebra.pShift`. -/
theorem pShift_def (x : L) : pShift p R x = ι R x ^ p - ι R (pMap p R x) := (rfl)

@[simp] theorem pShift_zero : pShift p R (0 : L) = 0 := by
  simp [pShift_def, zero_pow (Fact.out : p.Prime).ne_zero]

/-- Every Frobenius `p`-shift `ζ_L(x)` lies in the center `Z(U(L))`. -/
theorem pShift_mem_center (x : L) : pShift p R x ∈ Subalgebra.center R (UEA R L) := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι R L]; intro y
  change ad R (UEA R L) (pShift p R x) (ι R y) = 0
  rw [pShift_def, map_sub, LinearMap.sub_apply, ad_pow_prime p R,
    TauCeti.UniversalEnvelopingAlgebra.ad_ι_pow_apply_ι, ← ad_pMap p R, ad_apply, ad_apply,
    LieHom.map_lie, sub_self]

/-- Every Frobenius `p`-shift `ζ_L(x)` lies in the augmentation ideal `U⁺(L) = ker ε`. -/
theorem pShift_mem_augmentation (x : L) :
    pShift p R x ∈ TauCeti.HopfIdeal.augmentation R (UEA R L) := by
  rw [← TauCeti.HopfIdeal.mem_toIdeal, pShift_def]
  exact Ideal.sub_mem _ (TauCeti.UniversalEnvelopingAlgebra.pow_ι_mem_augmentation_toIdeal R L x
    (Fact.out : p.Prime).ne_zero) (TauCeti.HopfIdeal.mem_toIdeal.mpr
      (TauCeti.UniversalEnvelopingAlgebra.ι_mem_augmentation R L (pMap p R x)))

/-- Comultiplication of `ζ_L(x)` is primitive: `Δ(ζ_L(x)) = ζ_L(x) ⊗ 1 + 1 ⊗ ζ_L(x)`. -/
@[simp] theorem comul_pShift (x : L) :
    Coalgebra.comul (R := R) (pShift p R x) = pShift p R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] pShift p R x := by
  have : CharP (UEA R L ⊗[R] UEA R L) p :=
    charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := R) _) p
  have hpow : Coalgebra.comul (R := R) (ι R x ^ p) = (ι R x ^ p) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (ι R x ^ p) := by
    rw [← Bialgebra.comulAlgHom_apply (R := R), map_pow, Bialgebra.comulAlgHom_apply,
      TauCeti.UniversalEnvelopingAlgebra.comul_ι,
      add_pow_char_of_commute _ ((Commute.one_right _).tmul (Commute.one_left _))]
    simp [Algebra.TensorProduct.tmul_pow]
  rw [pShift_def, map_sub, hpow, TauCeti.UniversalEnvelopingAlgebra.comul_ι,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel

/-- Counit of `ζ_L(x)` vanishes: `ε(ζ_L(x)) = 0`. -/
@[simp] theorem counit_pShift (x : L) : Coalgebra.counit (R := R) (pShift p R x) = 0 :=
  (TauCeti.HopfIdeal.mem_augmentation R _).mp (pShift_mem_augmentation p R x)

/-- Antipode negates `ζ_L(x)`: `S(ζ_L(x)) = -ζ_L(x)`. -/
@[simp] theorem antipode_pShift (x : L) :
    HopfAlgebra.antipode R (pShift p R x) = -pShift p R x := by
  change antipode R (pShift p R x) = -pShift p R x
  rw [pShift_def, map_sub, antipode_pow, antipode_ι, neg_pow_prime_assoc p R, antipode_ι]; abel

/-- `p`-semilinearity of the Frobenius `p`-shift: `ζ_L(c • x) = c^p • ζ_L(x)`. -/
@[simp] theorem pShift_smul (c : R) (x : L) : pShift p R (c • x) = (c ^ p) • pShift p R x := by
  rw [pShift_def, map_smul, smul_pow, pMap_smul, map_smul, ← smul_sub, ← pShift_def]

/-- Additivity of the Frobenius `p`-shift: `ζ_L(x + y) = ζ_L(x) + ζ_L(y)`. -/
@[simp] theorem pShift_add (x y : L) : pShift p R (x + y) = pShift p R x + pShift p R y := by
  rw [pShift_def, map_add, add_pow_prime_eq_add_sum_jacobsonPoly p R, pMap_add, map_add, map_add,
    map_sum, Finset.sum_congr rfl fun i _ ↦ map_jacobsonPoly p R (ι R) x y i, pShift_def,
    pShift_def]; abel

@[simp] theorem pShift_neg (x : L) : pShift p R (-x) = -pShift p R x := by
  apply eq_neg_of_add_eq_zero_left; rw [← pShift_add, neg_add_cancel, pShift_zero]

/-- Two-sided ideal `I_χ ◁ U(L)` generated by `{ζ_L(x) - χ(x)^p • 1 | x ∈ L}`. -/
noncomputable def reducedEnvelopingIdeal (χ : Module.Dual R L) : Ideal (UEA R L) :=
  Ideal.span (Set.range fun x ↦ pShift p R x - algebraMap R (UEA R L) (χ x ^ p))

/-- Explicit definition of `LieAlgebra.reducedEnvelopingIdeal`. -/
theorem reducedEnvelopingIdeal_def (χ : Module.Dual R L) : reducedEnvelopingIdeal p R χ =
    Ideal.span (Set.range fun x ↦ pShift p R x - algebraMap R (UEA R L) (χ x ^ p)) := (rfl)

private lemma pShift_sub_algebraMap_mem_center (χ : Module.Dual R L) (x : L) :
    pShift p R x - algebraMap R (UEA R L) (χ x ^ p) ∈ Subalgebra.center R (UEA R L) :=
  (Subalgebra.center R _).sub_mem (pShift_mem_center p R x) (Subalgebra.algebraMap_mem _ _)

/-- `reducedEnvelopingIdeal p R χ` is a two-sided ideal since its generators are central. -/
instance instIsTwoSidedReducedEnvelopingIdeal (χ : Module.Dual R L) :
    (reducedEnvelopingIdeal p R χ).IsTwoSided :=
  Ideal.isTwoSided_span_of_subset_center fun _ ⟨x, hx⟩ ↦ hx ▸ Semigroup.mem_center_iff.mpr
    (Subalgebra.mem_center_iff.mp (pShift_sub_algebraMap_mem_center p R χ x))

private lemma pShift_sub_algebraMap_mem_reducedEnvelopingIdeal (χ : Module.Dual R L) (x : L) :
    pShift p R x - algebraMap R (UEA R L) (χ x ^ p) ∈ reducedEnvelopingIdeal p R χ :=
  Ideal.subset_span ⟨x, rfl⟩

@[simp] theorem reducedEnvelopingIdeal_zero :
    reducedEnvelopingIdeal p R (0 : Module.Dual R L) = Ideal.span (Set.range (pShift p R)) := by
  simp [reducedEnvelopingIdeal_def, zero_pow (Fact.out : p.Prime).ne_zero]

variable (L) in
/-- At `χ = 0`, `I_0` forms a bundled Hopf ideal `restrictedHopfIdeal p R L` of `U(L)`. -/
noncomputable def restrictedHopfIdeal : TauCeti.HopfIdeal R (UEA R L) :=
  let S : Set (UEA R L) := Set.range (pShift p R)
  have : (Ideal.span S).IsTwoSided := by rw [← reducedEnvelopingIdeal_zero p R]; infer_instance
  TauCeti.HopfIdeal.ofSpan S (fun _ ⟨x, hx⟩ ↦ by
      subst hx; rw [comul_pShift p R x]
      exact add_mem (Ideal.mem_sup_left
        (Ideal.includeLeft_mem_leftTensorIdeal R _ (Ideal.subset_span ⟨x, rfl⟩)))
        (Ideal.mem_sup_right
          (Ideal.includeRight_mem_rightTensorIdeal R _ (Ideal.subset_span ⟨x, rfl⟩))))
    (fun _ ⟨x, hx⟩ ↦ hx ▸ counit_pShift p R x)
    (fun _ ⟨x, hx⟩ ↦ hx ▸ (antipode_pShift p R x).symm ▸ neg_mem (Ideal.subset_span ⟨x, rfl⟩))

@[simp] theorem restrictedHopfIdeal_toIdeal :
    (restrictedHopfIdeal p R L).toIdeal = reducedEnvelopingIdeal p R (0 : Module.Dual R L) := by
  rw [restrictedHopfIdeal, TauCeti.HopfIdeal.ofSpan_toIdeal, reducedEnvelopingIdeal_zero]

/-- `I_0` is a Hopf ideal of `U(L)`. -/
instance instIsHopfIdealReducedEnvelopingIdealZero :
    (reducedEnvelopingIdeal p R (0 : Module.Dual R L)).IsHopfIdeal R := by
  rw [← restrictedHopfIdeal_toIdeal p R]; infer_instance
end PShift
end LieAlgebra
/-- The **Weisfeiler--Kac reduced enveloping algebra** `u_χ(L) = U(L) / I_χ`. -/
abbrev ReducedEnvelopingAlgebra (p : ℕ) (R : Type u) (L : Type v) [Fact p.Prime] [CommRing R]
    [CharP R p] [LieRing L] [LieAlgebra R L] [LieAlgebra.Restricted p R L]
    (χ : Module.Dual R L) : Type (max u v) := UEA R L ⧸ LieAlgebra.reducedEnvelopingIdeal p R χ
namespace ReducedEnvelopingAlgebra
section UniversalProperty
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : ℕ) (R : Type u) (L : Type v) [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [LieAlgebra.Restricted p R L] (χ : Module.Dual R L)
/-- The canonical quotient `R`-algebra homomorphism `U(L) →ₐ[R] u_χ(L)`. -/
noncomputable def mkAlgHom : UEA R L →ₐ[R] ReducedEnvelopingAlgebra p R L χ :=
  Ideal.Quotient.mkₐ R (LieAlgebra.reducedEnvelopingIdeal p R χ)

@[simp] theorem mkAlgHom_apply (u : UEA R L) :
    mkAlgHom p R L χ u = Ideal.Quotient.mk (LieAlgebra.reducedEnvelopingIdeal p R χ) u := (rfl)

/-- Canonical Lie algebra homomorphism `j_χ : L →ₗ⁅R⁆ u_χ(L)`. -/
noncomputable def ι : L →ₗ⁅R⁆ ReducedEnvelopingAlgebra p R L χ :=
  (mkAlgHom p R L χ : UEA R L →ₗ⁅R⁆ _).comp (UniversalEnvelopingAlgebra.ι R)

/-- Explicit quotient-class formula for `ReducedEnvelopingAlgebra.ι`. -/
theorem ι_def (x : L) : ι p R L χ x = Ideal.Quotient.mk
    (LieAlgebra.reducedEnvelopingIdeal p R χ) (UniversalEnvelopingAlgebra.ι R x) := (rfl)

/-- The canonical generator map `j_χ : L →ₗ⁅R⁆ u_χ(L)` is `χ`-reduced. -/
theorem isChiReduced_ι : (ι p R L χ).IsChiReduced p χ := fun x ↦ by
  rw [Algebra.smul_def, mul_one, ← sub_eq_zero]; exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (LieAlgebra.pShift_sub_algebraMap_mem_reducedEnvelopingIdeal p R χ x)

/-- Defining `p`-power relation `j_χ(x)^p - j_χ(x^[p]) = χ(x)^p • 1` in `u_χ(L)`. -/
theorem ι_pow_sub_ι_pMap (x : L) :
    (ι p R L χ x) ^ p - ι p R L χ (LieAlgebra.pMap p R x) = (χ x ^ p) • 1 :=
  isChiReduced_ι p R L χ x

/-- At `χ = 0`, `j_0 : L →ₗ⁅R⁆ u_0(L)` is a restricted representation. -/
theorem isRestrictedRep_ι_zero : (ι p R L 0).IsRestrictedRep p :=
  (LieHom.isChiReduced_zero_iff p).mp (isChiReduced_ι p R L 0)

@[simp] theorem ι_zero_pow (x : L) : (ι p R L 0 x) ^ p = ι p R L 0 (LieAlgebra.pMap p R x) :=
  isRestrictedRep_ι_zero p R L x
variable {p R L χ}
/-- Algebra homomorphisms out of `u_χ(L)` are determined by their values on `ι`. -/
@[ext] theorem algHom_ext {A : Type w} [Ring A] [Algebra R A]
    {F G : ReducedEnvelopingAlgebra p R L χ →ₐ[R] A}
    (h : ∀ x : L, F (ι p R L χ x) = G (ι p R L χ x)) : F = G := by
  have hcomp : F.comp (mkAlgHom p R L χ) = G.comp (mkAlgHom p R L χ) := hom_ext R (LieHom.ext h)
  ext u; obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u; exact AlgHom.congr_fun hcomp v

/-- Universal lift of a `χ`-reduced Lie homomorphism `f : L →ₗ⁅R⁆ A` to `u_χ(L) →ₐ[R] A`. -/
noncomputable def lift {A : Type w} [Ring A] [Algebra R A] (f : L →ₗ⁅R⁆ A)
    (hf : f.IsChiReduced p χ) : ReducedEnvelopingAlgebra p R L χ →ₐ[R] A :=
  Ideal.Quotient.liftₐ (LieAlgebra.reducedEnvelopingIdeal p R χ)
    (UniversalEnvelopingAlgebra.lift R f) fun u hu ↦ RingHom.mem_ker.mp <|
      (show LieAlgebra.reducedEnvelopingIdeal p R χ ≤
          RingHom.ker (UniversalEnvelopingAlgebra.lift R f).toRingHom by
        rw [LieAlgebra.reducedEnvelopingIdeal_def, Ideal.span_le]; rintro _ ⟨x, rfl⟩; dsimp only
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          LieAlgebra.pShift_def, map_sub, map_sub, map_pow, lift_ι_apply, lift_ι_apply,
          AlgHom.commutes, hf x, Algebra.smul_def, mul_one, sub_self]) hu

@[simp] theorem lift_mk {A : Type w} [Ring A] [Algebra R A] (f : L →ₗ⁅R⁆ A)
    (hf : f.IsChiReduced p χ) (u : UEA R L) :
    lift f hf (Ideal.Quotient.mk (LieAlgebra.reducedEnvelopingIdeal p R χ) u) =
      UniversalEnvelopingAlgebra.lift R f u := (rfl)

@[simp] theorem lift_ι {A : Type w} [Ring A] [Algebra R A] (f : L →ₗ⁅R⁆ A)
    (hf : f.IsChiReduced p χ) (x : L) : lift f hf (ι p R L χ x) = f x := lift_ι_apply R f x

variable (p R L χ) in
/-- **Universal property of `u_χ(L)`**: `R`-algebra homomorphisms `u_χ(L) →ₐ[R] A` correspond
bijectively via precomposition with `j_χ` to `χ`-reduced Lie maps `L →ₗ⁅R⁆ A`. -/
noncomputable def liftEquiv (A : Type w) [Ring A] [Algebra R A] :
    (ReducedEnvelopingAlgebra p R L χ →ₐ[R] A) ≃ {f : L →ₗ⁅R⁆ A // f.IsChiReduced p χ} where
  toFun g := ⟨(g : ReducedEnvelopingAlgebra p R L χ →ₗ⁅R⁆ A).comp (ι p R L χ),
    (isChiReduced_ι p R L χ).comp_algHom p g⟩
  invFun f := lift f.1 f.2; left_inv _ := algHom_ext fun x ↦ lift_ι _ _ x
  right_inv f := Subtype.ext (LieHom.ext fun x ↦ lift_ι f.1 f.2 x)

@[simp] theorem liftEquiv_apply {A : Type w} [Ring A] [Algebra R A]
    (g : ReducedEnvelopingAlgebra p R L χ →ₐ[R] A) (x : L) :
    (liftEquiv p R L χ A g).1 x = g (ι p R L χ x) := (rfl)

@[simp] theorem liftEquiv_symm_apply {A : Type w} [Ring A] [Algebra R A]
    (f : {f : L →ₗ⁅R⁆ A // f.IsChiReduced p χ}) :
    (liftEquiv p R L χ A).symm f = lift f.1 f.2 := (rfl)
end UniversalProperty
section RestrictedHopf
variable (p : ℕ) (R : Type u) (L : Type v) [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [LieAlgebra.Restricted p R L]
/-- Quotient `R`-Hopf algebra structure on `u_0(L) = U(L) / I_0`. -/
noncomputable instance instHopfAlgebraZero :
    HopfAlgebra R (ReducedEnvelopingAlgebra p R L 0) := inferInstance

/-- The restricted enveloping algebra `u_0(L)` is cocommutative over `R`. -/
noncomputable instance instIsCocommZero :
    Coalgebra.IsCocomm R (ReducedEnvelopingAlgebra p R L 0) :=
  TauCeti.Coalgebra.IsCocomm.of_surjective
    (Bialgebra.Quotient.mkBialgHom (LieAlgebra.reducedEnvelopingIdeal p R 0))
    fun u ↦ Ideal.Quotient.mk_surjective u

@[simp] theorem comul_ι_zero (x : L) :
    Coalgebra.comul (R := R) (ι p R L 0 x) = ι p R L 0 x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι p R L 0 x := by
  let q : UEA R L →ₐc[R] ReducedEnvelopingAlgebra p R L 0 :=
    Bialgebra.Quotient.mkBialgHom (LieAlgebra.reducedEnvelopingIdeal p R 0)
  have hq := CoalgHomClass.map_comp_comul_apply q (UniversalEnvelopingAlgebra.ι R x)
  rw [TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add, TensorProduct.map_tmul,
    TensorProduct.map_tmul] at hq; exact hq.symm

@[simp] theorem counit_ι_zero (x : L) : Coalgebra.counit (R := R) (ι p R L 0 x) = 0 := by
  let q : UEA R L →ₐc[R] ReducedEnvelopingAlgebra p R L 0 :=
    Bialgebra.Quotient.mkBialgHom (LieAlgebra.reducedEnvelopingIdeal p R 0)
  change Coalgebra.counit (R := R) (q (UniversalEnvelopingAlgebra.ι R x)) = 0
  rw [CoalgHomClass.counit_comp_apply, TauCeti.UniversalEnvelopingAlgebra.counit_ι]

@[simp] theorem antipode_ι_zero (x : L) : HopfAlgebra.antipode R (ι p R L 0 x) = -ι p R L 0 x := by
  rw [ι_def, HopfAlgebra.Quotient.antipode_mk]
  change Ideal.Quotient.mk _ (antipode R (UniversalEnvelopingAlgebra.ι R x)) = _
  rw [antipode_ι, map_neg, ← ι_def]
end RestrictedHopf
section PBW
open TauCeti.UniversalEnvelopingAlgebra
private noncomputable def basisOfSubSupportDegLt {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : Module.Basis ι R M) (v : ι → M) (deg : ι → ℕ)
    (hsub : ∀ i, ∀ j ∈ (B.repr (v i - B i)).support, deg j < deg i) : Module.Basis ι R M := by
  classical
  have hspan : ∀ (d : ℕ) (i : ι), deg i < d → B i ∈ Submodule.span R (Set.range v) := fun d ↦ by
    induction d with | zero => intro _ hi; omega | succ d ih =>
      intro i hi; have hdiff : v i - B i ∈ Submodule.span R (Set.range v) := by
        rw [← B.linearCombination_repr (v i - B i), Finsupp.linearCombination_apply, Finsupp.sum]
        exact Submodule.sum_mem _ fun j hj ↦
          Submodule.smul_mem _ _ (ih j (lt_of_lt_of_le (hsub i j hj) (Nat.lt_succ_iff.mp hi)))
      simpa using (Submodule.span R (Set.range v)).sub_mem (Submodule.subset_span ⟨i, rfl⟩) hdiff
  refine Module.Basis.mk (v := v) (linearIndependent_iff.mpr fun c hc ↦ ?_) ?_
  · by_contra hc0; obtain ⟨i, hi_mem, hi_max⟩ := c.support.exists_max_image deg
      (Finsupp.support_nonempty_iff.mpr hc0)
    have h0 : B.repr (Finsupp.linearCombination R v c) i = 0 := by rw [hc, map_zero]; rfl
    rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum,
      Finset.sum_congr rfl (g := fun j ↦ if j = i then c i else 0) fun j hj ↦ by
        have hrepr0 : B.repr (v j - B j) i = 0 := by
          by_contra hnz
          exact not_lt_of_ge (hi_max j hj) (hsub j i (Finsupp.mem_support_iff.mpr hnz))
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, show v j = (v j - B j) + B j by abel,
          map_add, Finsupp.add_apply, hrepr0, zero_add, Module.Basis.repr_self,
          Finsupp.single_apply]; split_ifs with hji <;> simp [hji],
      Finset.sum_ite_eq' c.support i] at h0
    simp only [hi_mem, ↓reduceIte] at h0; exact (Finsupp.mem_support_iff.mp hi_mem) h0
  · rw [← B.span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact hspan (deg i + 1) i (Nat.lt_succ_self _)

@[simp] private lemma basisOfSubSupportDegLt_apply {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : Module.Basis ι R M) (v : ι → M) (deg : ι → ℕ)
    (hsub : ∀ i, ∀ j ∈ (B.repr (v i - B i)).support, deg j < deg i) (i : ι) :
    basisOfSubSupportDegLt B v deg hsub i = v i := by
  delta basisOfSubSupportDegLt; exact Module.Basis.mk_apply (R := R) (M := M) _ _ i

private noncomputable def restrictExpEquiv (p n : ℕ) [Fact p.Prime] :
    ((Fin n → ℕ) × (Fin n → Fin p)) ≃ (Fin n →₀ ℕ) where
  toFun qc := Finsupp.equivFunOnFinite.symm fun k ↦ p * qc.1 k + (qc.2 k : ℕ)
  invFun d := (fun k ↦ d k / p, fun k ↦ ⟨d k % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩)
  left_inv := fun ⟨q, c⟩ ↦ by
    ext k <;> simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    · rw [Nat.mul_add_div (Fact.out : p.Prime).pos, Nat.div_eq_of_lt (c k).isLt, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (c k).isLt]
  right_inv d := by
    ext k; simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; exact Nat.div_add_mod (d k) p

private noncomputable def modifiedMonomial {p n : ℕ} {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] (b : Module.Basis (Fin n) R L) (z : Fin n → UEA R L)
    (qc : (Fin n → ℕ) × (Fin n → Fin p)) : UEA R L :=
  ((List.finRange n).map fun k ↦ z k ^ qc.1 k).prod *
    ((List.finRange n).map fun k ↦ UniversalEnvelopingAlgebra.ι R (b k) ^ (qc.2 k : ℕ)).prod

private noncomputable def modifiedPBWBasis {p n : ℕ} [Fact p.Prime] {R : Type u} {L : Type v}
    [CommRing R] [LieRing L] [LieAlgebra R L] (b : Module.Basis (Fin n) R L) (z : Fin n → UEA R L)
    (hz_center : ∀ k, z k ∈ Subalgebra.center R (UEA R L))
    (hz_lead : ∀ k, z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p ∈ pbwFiltration R L 1) :
    Module.Basis ((Fin n → ℕ) × (Fin n → Fin p)) R (UEA R L) :=
  basisOfSubSupportDegLt (b.pbwBasis.reindex (restrictExpEquiv p n).symm)
    (modifiedMonomial b z) (fun qc ↦ (restrictExpEquiv p n qc).degree) fun qc _ hmem ↦ by
      have hp : p.Prime := Fact.out
      have hcomm : ∀ l : List (Fin n), (l.map fun k ↦ z k ^ qc.1 k).prod *
          (l.map fun k ↦ UniversalEnvelopingAlgebra.ι R (b k) ^ (qc.2 k : ℕ)).prod = (l.map fun k ↦
            z k ^ qc.1 k * UniversalEnvelopingAlgebra.ι R (b k) ^ (qc.2 k : ℕ)).prod := fun l ↦ by
        induction l with | nil => simp | cons k l ih =>
          simp only [List.map_cons, List.prod_cons]
          have hzc : (l.map fun j ↦ z j ^ qc.1 j).prod ∈ Subalgebra.center R (UEA R L) :=
            list_prod_mem fun _ hu ↦ by
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact pow_mem (hz_center j) _
          rw [mul_assoc, ← mul_assoc ((l.map _).prod),
            (Subalgebra.mem_center_iff.mp hzc _).symm, mul_assoc, ih, ← mul_assoc]
      have hz_mem (k : Fin n) : z k ∈ pbwFiltration R L p := by
        simpa using Submodule.add_mem _ (pbwFiltration_mono R L hp.one_lt.le (hz_lead k))
          (ι_pow_mem_pbwFiltration R L (b k) p)
      have hdiff : modifiedMonomial b z qc - b.pbwBasis (restrictExpEquiv p n qc) ∈
          pbwFiltrationPrevious R L (restrictExpEquiv p n qc).degree := by
        simp only [restrictExpEquiv, Equiv.coe_fn_mk]
        rw [modifiedMonomial, hcomm (List.finRange n), b.pbwBasis_eq_prod_pow_fin,
          Finsupp.degree_eq_sum]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply,
          Fin.sum_univ_def]
        refine prod_map_sub_prod_map_mem_pbwFiltrationPrevious R L (List.finRange n) (fun k _ ↦
          mul_mem_pbwFiltration R L
            (by simpa [Nat.mul_comm] using pow_mem_pbwFiltration R L (hz_mem k) (qc.1 k))
            (ι_pow_mem_pbwFiltration R L (b k) (qc.2 k : ℕ))) fun k _ ↦ ?_
        rw [pow_add, ← sub_mul]
        have h2 : z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p ∈ pbwFiltrationPrevious R L p := by
          have hprev : pbwFiltrationPrevious R L p = pbwFiltration R L (p - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hp.one_lt.le, pbwFiltrationPrevious_succ]
          rw [hprev]; exact pbwFiltration_mono R L (by have := hp.two_le; omega) (hz_lead k)
        exact mul_mem_pbwFiltrationPrevious_left R L (by
          simpa [pow_mul, Nat.mul_comm] using prod_map_sub_prod_map_mem_pbwFiltrationPrevious R L
            (List.replicate (qc.1 k) ()) (f := fun _ ↦ z k)
            (g := fun _ ↦ UniversalEnvelopingAlgebra.ι R (b k) ^ p)
            (n := fun _ ↦ p) (fun _ _ ↦ hz_mem k) (fun _ _ ↦ h2))
          (ι_pow_mem_pbwFiltration R L (b k) (qc.2 k : ℕ))
      cases hdeg : (restrictExpEquiv p n qc).degree with
      | zero =>
        rw [hdeg, pbwFiltrationPrevious_zero, Submodule.mem_bot] at hdiff; simp [hdiff] at hmem
      | succ m =>
        rw [hdeg, pbwFiltrationPrevious_succ, b.mem_pbwFiltration_iff_pbwBasis_repr] at hdiff
        exact Nat.lt_succ_of_le (hdiff _ (by simpa using hmem))

@[simp] private lemma modifiedPBWBasis_apply {p n : ℕ} [Fact p.Prime] {R : Type u} {L : Type v}
    [CommRing R] [LieRing L] [LieAlgebra R L] (b : Module.Basis (Fin n) R L) (z : Fin n → UEA R L)
    (hz_center : ∀ k, z k ∈ Subalgebra.center R (UEA R L))
    (hz_lead : ∀ k, z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p ∈ pbwFiltration R L 1)
    (qc : (Fin n → ℕ) × (Fin n → Fin p)) :
    modifiedPBWBasis b z hz_center hz_lead qc = modifiedMonomial b z qc :=
  basisOfSubSupportDegLt_apply _ _ _ _ qc

private lemma z_mul_modifiedMonomial {p n : ℕ} {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] (b : Module.Basis (Fin n) R L) (z : Fin n → UEA R L)
    (hz_center : ∀ k, z k ∈ Subalgebra.center R (UEA R L))
    (k : Fin n) (q : Fin n → ℕ) (c : Fin n → Fin p) : z k * modifiedMonomial b z (q, c) =
      modifiedMonomial b z (q + (Pi.single k 1 : Fin n → ℕ), c) := by
  simp only [modifiedMonomial, ← mul_assoc]; congr 1
  have haux : ∀ l : List (Fin n), k ∈ l → l.Nodup → z k * (l.map fun j ↦ z j ^ q j).prod =
      (l.map fun j ↦ z j ^ (q j + (Pi.single k 1 : Fin n → ℕ) j)).prod := fun l hkl hnd ↦ by
    induction l with | nil => cases hkl | cons j l ih =>
      rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp hkl with hjk_eq | hkl'
      · subst hjk_eq
        have hrest : (l.map fun i ↦ z i ^ (q i + (Pi.single k 1 : Fin n → ℕ) i)).prod =
            (l.map fun i ↦ z i ^ q i).prod := congrArg List.prod (List.map_congr_left fun i hi ↦ by
          simp [Pi.single_eq_of_ne fun h : i = k ↦ hnd.1 (h ▸ hi)])
        rw [hrest, Pi.single_eq_same, pow_succ', ← mul_assoc]
      · rw [← mul_assoc, Subalgebra.mem_center_iff.mp (pow_mem (hz_center j) (q j)) (z k),
          mul_assoc, ih hkl' hnd.2, Pi.single_eq_of_ne fun h : j = k ↦ hnd.1 (h ▸ hkl'), add_zero]
  exact haux (List.finRange n) (List.mem_finRange k) (List.nodup_finRange n)

private lemma span_range_z_eq_span_modifiedPBWBasis_ne_zero {p n : ℕ} [Fact p.Prime] {R : Type u}
    {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L] (b : Module.Basis (Fin n) R L)
    (z : Fin n → UEA R L) (hz_center : ∀ k, z k ∈ Subalgebra.center R (UEA R L))
    (hz_lead : ∀ k, z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p ∈ pbwFiltration R L 1) :
    (Ideal.span (Set.range z)).restrictScalars R =
      Submodule.span R (modifiedPBWBasis (p := p) b z hz_center hz_lead '' {qc | qc.1 ≠ 0}) := by
  let M := modifiedPBWBasis (p := p) b z hz_center hz_lead
  let S : Submodule R (UEA R L) := Submodule.span R (M '' {qc | qc.1 ≠ 0})
  have mul_z_mem (u : UEA R L) (k : Fin n) : u * z k ∈ S := by
    have hu : u ∈ Submodule.span R (Set.range M) := M.span_eq.symm ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨⟨q, c⟩, rfl⟩ := hx; rw [Subalgebra.mem_center_iff.mp (hz_center k) (M (q, c)),
        modifiedPBWBasis_apply, z_mul_modifiedMonomial b z hz_center k q c,
        ← modifiedPBWBasis_apply b z hz_center hz_lead]
      exact Submodule.subset_span
        ⟨(q + Pi.single k 1, c), fun h0 ↦ by have := congrFun h0 k; simp at this, rfl⟩
    | zero => simp | add _ _ _ _ hx hy => rw [add_mul]; exact S.add_mem hx hy
    | smul c _ _ hx => rw [smul_mul_assoc]; exact S.smul_mem c hx
  refine le_antisymm (fun u hu ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [Submodule.restrictScalars_mem, Ideal.mem_span_range_iff_exists_fun] at hu
    obtain ⟨f, rfl⟩ := hu; exact S.sum_mem fun k _ ↦ mul_z_mem (f k) k
  · rintro _ ⟨⟨q, c⟩, hq, rfl⟩
    have hex : ∃ k : Fin n, 0 < q k := by
      by_contra h; push Not at h; exact hq (funext fun k ↦ Nat.eq_zero_of_le_zero (h k))
    obtain ⟨k, hk⟩ := hex; let q' : Fin n → ℕ := Function.update q k (q k - 1)
    have hq' : q' + Pi.single k 1 = q := funext fun j ↦ by
      by_cases hjk : j = k; · subst hjk; simp [q']; omega
      · simp [q', hjk]
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, modifiedPBWBasis_apply, ← hq',
      ← z_mul_modifiedMonomial b z hz_center k q' c, ← Subalgebra.mem_center_iff.mp (hz_center k)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
variable (p : ℕ) {R : Type u} {L : Type v} [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [LieAlgebra.Restricted p R L]
/-- For a finite `R`-basis `b`, `I_χ` is generated by the `n` shifts `ζ_L(b_k) - χ(b_k)^p • 1`. -/
theorem _root_.LieAlgebra.reducedEnvelopingIdeal_eq_span_basis {n : ℕ}
    (b : Module.Basis (Fin n) R L) (χ : Module.Dual R L) :
    LieAlgebra.reducedEnvelopingIdeal p R χ = Ideal.span (Set.range fun k : Fin n ↦
      LieAlgebra.pShift p R (b k) - algebraMap R (UEA R L) (χ (b k) ^ p)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ ⟨k, hk⟩ ↦
    hk ▸ LieAlgebra.pShift_sub_algebraMap_mem_reducedEnvelopingIdeal p R χ (b k))
  rw [LieAlgebra.reducedEnvelopingIdeal_def, Ideal.span_le]; rintro _ ⟨x, rfl⟩
  let φ : L → UEA R L := fun y ↦ LieAlgebra.pShift p R y - algebraMap R (UEA R L) (χ y ^ p)
  have hφ_add (y₁ y₂ : L) : φ (y₁ + y₂) = φ y₁ + φ y₂ := by
    simp only [φ, LieAlgebra.pShift_add, map_add, add_pow_char]; abel
  have hφ_smul (r : R) (y : L) : φ (r • y) = (r ^ p) • φ y := by
    simp only [φ, LieAlgebra.pShift_smul, map_smul, smul_eq_mul, mul_pow, map_mul,
      Algebra.smul_def, mul_sub]
  have hφ_sum : ∀ (s : Finset (Fin n)) (c : Fin n → R),
      φ (∑ k ∈ s, c k • b k) = ∑ k ∈ s, (c k ^ p) • φ (b k) := by
    classical intro s c; induction s using Finset.induction_on with
    | empty => simp [φ, zero_pow (Fact.out : p.Prime).ne_zero]
    | insert k s hks ih => rw [Finset.sum_insert hks, hφ_add, hφ_smul, ih, Finset.sum_insert hks]
  change φ x ∈ _; rw [← b.sum_repr x, hφ_sum]; refine Ideal.sum_mem _ fun k _ ↦ ?_
  rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)

/-- **Restricted Poincaré--Birkhoff--Witt basis**: for an `R`-basis `b` of `L` indexed by `Fin n`,
the `p`-bounded ordered monomials `∏ j_χ(b_k)^{c_k}` (`c : Fin n → Fin p`) form an `R`-basis of
`u_χ(L)`. -/
noncomputable def pbwBasis {n : ℕ} (χ : Module.Dual R L) (b : Module.Basis (Fin n) R L) :
    Module.Basis (Fin n → Fin p) R (ReducedEnvelopingAlgebra p R L χ) := by
  classical
  let z (k : Fin n) := LieAlgebra.pShift p R (b k) - algebraMap R (UEA R L) (χ (b k) ^ p)
  have hz_center (k) := LieAlgebra.pShift_sub_algebraMap_mem_center p R χ (b k)
  have hz_lead (k : Fin n) :
      z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p ∈ pbwFiltration R L 1 := by
    rw [show z k - UniversalEnvelopingAlgebra.ι R (b k) ^ p =
      -(UniversalEnvelopingAlgebra.ι R (LieAlgebra.pMap p R (b k)) +
        algebraMap R _ (χ (b k) ^ p)) by simp only [z, LieAlgebra.pShift_def]; abel]
    exact neg_mem (add_mem (ι_mem_pbwFiltration_one R L _) (algebraMap_mem_pbwFiltration R L _ 1))
  let M := modifiedPBWBasis (p := p) b z hz_center hz_lead
  let qmap := (mkAlgHom p R L χ).toLinearMap
  let emb : (Fin n → Fin p) → (Fin n → ℕ) × (Fin n → Fin p) := fun c ↦ (0, c)
  have hker : LinearMap.ker qmap = Submodule.span R (M '' {qc | qc.1 ≠ 0}) := by
    rw [← span_range_z_eq_span_modifiedPBWBasis_ne_zero b z hz_center hz_lead,
      ← LieAlgebra.reducedEnvelopingIdeal_eq_span_basis p b χ]
    ext u; simp [qmap, Ideal.Quotient.eq_zero_iff_mem]
  have hrange : Set.range (M ∘ emb) = M '' {qc | qc.1 = 0} := by
    ext u; simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_ofPred_eq,
      Prod.exists]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨0, c, rfl, hc⟩, fun ⟨q0, c, hq0, hc⟩ ↦ ⟨c, by subst hq0; exact hc⟩⟩
  have hsurj : Function.Surjective qmap := fun u ↦ Ideal.Quotient.mk_surjective u
  refine Module.Basis.mk ((M.linearIndependent.comp emb fun _ _ h ↦ (Prod.mk.inj h).2).map <| by
    rw [hker, hrange]
    exact M.linearIndependent.disjoint_span_image (Set.disjoint_left.mpr fun _ h0 hne ↦ hne h0)) ?_
  rw [← LinearMap.range_eq_top.mpr hsurj, ← Submodule.map_top, ← M.span_eq,
    Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨⟨q, c⟩, rfl⟩, rfl⟩
  by_cases hq : q = 0; · subst hq; exact Submodule.subset_span ⟨c, rfl⟩
  · rw [LinearMap.mem_ker.mp (hker.symm ▸ Submodule.subset_span ⟨(q, c), hq, rfl⟩)]
    exact zero_mem _
section Apply
attribute [local instance 100] LieRing.ofAssociativeRing
@[simp] theorem pbwBasis_apply {n : ℕ} (χ : Module.Dual R L) (b : Module.Basis (Fin n) R L)
    (c : Fin n → Fin p) : pbwBasis p χ b c =
      ((List.finRange n).map fun k ↦ ι p R L χ (b k) ^ (c k : ℕ)).prod := by
  delta pbwBasis; rw [Module.Basis.mk_apply]
  simp only [Function.comp_apply, modifiedPBWBasis_apply, modifiedMonomial, Pi.zero_apply, pow_zero,
    List.map_const', List.prod_replicate, one_pow, one_mul]
  change mkAlgHom p R L χ
    (((List.finRange n).map fun k ↦ UniversalEnvelopingAlgebra.ι R (b k) ^ (c k : ℕ)).prod) = _
  rw [map_list_prod]; congr 1; simp only [List.map_map, Function.comp_def, map_pow]; rfl

/-- Evaluating `pbwBasis` at the zero exponent tuple gives `1 ∈ u_χ(L)`. -/
theorem pbwBasis_zero {n : ℕ} (χ : Module.Dual R L) (b : Module.Basis (Fin n) R L) :
    pbwBasis p χ b 0 = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; simp [pbwBasis_apply]

/-- When `L` is finitely generated and free over `R`, `u_χ(L)` is a free `R`-module. -/
instance instModuleFree [Module.Free R L] [Module.Finite R L] (χ : Module.Dual R L) :
    Module.Free R (ReducedEnvelopingAlgebra p R L χ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (ReducedEnvelopingAlgebra p R L χ); infer_instance
  · exact Module.Free.of_basis (pbwBasis p χ (Module.finBasis R L))

/-- When `L` is finitely generated and free over `R`, `u_χ(L)` is module-finite over `R`. -/
instance instModuleFinite [Module.Free R L] [Module.Finite R L] (χ : Module.Dual R L) :
    Module.Finite R (ReducedEnvelopingAlgebra p R L χ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (ReducedEnvelopingAlgebra p R L χ); infer_instance
  · exact Module.Finite.of_basis (pbwBasis p χ (Module.finBasis R L))

/-- **Exact rank `p^n` of `u_χ(L)`**: over a nontrivial ring `R` of characteristic `p`, `finrank R
u_χ(L) = p ^ finrank R L` for every finite free restricted Lie algebra `L`. -/
@[simp] theorem finrank_eq [Nontrivial R] [Module.Free R L] [Module.Finite R L]
    (χ : Module.Dual R L) :
    Module.finrank R (ReducedEnvelopingAlgebra p R L χ) = p ^ Module.finrank R L := by
  rw [Module.finrank_eq_card_basis (pbwBasis p χ (Module.finBasis R L)), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- When `L` is finitely generated and free over `R`, `j_χ : L →ₗ⁅R⁆ u_χ(L)` is injective. -/
theorem ι_injective [Module.Free R L] [Module.Finite R L] (χ : Module.Dual R L) :
    Function.Injective (ι p R L χ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton L := Module.subsingleton R L; exact Function.injective_of_subsingleton _
  · classical
    let b := Module.finBasis R L; have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
    let s1 : Fin (Module.finrank R L) → Fin (Module.finrank R L) → Fin p :=
      fun k ↦ Pi.single k ⟨1, hp.one_lt⟩
    have hsingle (k) : pbwBasis p χ b (s1 k) = ι p R L χ (b k) := by
      rw [pbwBasis_apply, List.prod_map_eq_pow_single k _ fun j hj _ ↦ by simp [s1, hj]]
      simp [s1, (List.nodup_finRange _).count, List.mem_finRange]
    have hinj : Function.Injective s1 := fun k₁ k₂ h ↦ by
      by_contra hk; have h1 := congrFun h k₁
      simp only [s1, Pi.single_eq_same, Pi.single_eq_of_ne hk, Fin.ext_iff] at h1
      exact Nat.one_ne_zero h1
    exact LinearMap.injective_of_linearIndependent (f := (ι p R L χ).toLinearMap) b.span_eq <| by
      simpa only [Function.comp_def, LieHom.coe_toLinearMap, hsingle] using
        (pbwBasis p χ b).linearIndependent.comp _ hinj
end Apply
end PBW
end ReducedEnvelopingAlgebra
namespace LieAlgebra
section RestrictedAdo
attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : ℕ) (R : Type u) (L : Type v) [Fact p.Prime] [CommRing R] [CharP R p]
  [LieRing L] [LieAlgebra R L] [Restricted p R L]
/-- **Jacobson's restricted Ado theorem**: every finite free restricted Lie algebra `L` over `R`
admits a faithful restricted representation on a finite free `R`-module of rank `p ^ finrank R L`
(when `R` is nontrivial). -/
theorem exists_faithful_restricted_representation [Module.Free R L] [Module.Finite R L] :
    ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Free R M)
      (_ : Module.Finite R M) (ρ : L →ₗ⁅R⁆ Module.End R M),
      Function.Injective ρ ∧ ρ.IsRestrictedRep p ∧
        (Nontrivial R → Module.finrank R M = p ^ Module.finrank R L) := by
  refine ⟨ReducedEnvelopingAlgebra p R L 0, inferInstance, inferInstance, inferInstance,
    inferInstance, LieHom.leftRegularRep (ReducedEnvelopingAlgebra.ι p R L 0),
    (LieHom.leftRegularRep_injective_iff _).mpr (ReducedEnvelopingAlgebra.ι_injective p 0),
    fun x ↦ LinearMap.ext fun u ↦ ?_, fun _ ↦ ReducedEnvelopingAlgebra.finrank_eq p 0⟩
  have hpow : ∀ m : ℕ, ((LieHom.leftRegularRep (ReducedEnvelopingAlgebra.ι p R L 0) x) ^ m) u =
      (ReducedEnvelopingAlgebra.ι p R L 0 x) ^ m * u := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LieHom.leftRegularRep_apply, pow_succ', mul_assoc]
  rw [hpow p, LieHom.leftRegularRep_apply, ReducedEnvelopingAlgebra.ι_zero_pow]
end RestrictedAdo
end LieAlgebra
end
